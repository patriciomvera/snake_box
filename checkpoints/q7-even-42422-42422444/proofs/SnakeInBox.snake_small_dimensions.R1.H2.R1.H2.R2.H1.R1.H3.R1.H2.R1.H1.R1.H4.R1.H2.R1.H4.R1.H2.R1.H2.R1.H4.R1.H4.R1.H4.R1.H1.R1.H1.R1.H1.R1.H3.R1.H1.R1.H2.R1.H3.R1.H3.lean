import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745089560) (lf 675621309442588680) (lf 57349)) (node (lf 1400875) (lf 864785690750451752) (lf 972870984309342250) (lf 1400875)) (node (lf 9003002018649834406036) (lf 963886874261880884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 8412697194487219961932) (lf 3178761) (lf 3178761))) (node (node (lf 112161729912964) (lf 1116998268757737496) (lf 104460987121672) (lf 112161729912964)) (node (lf 1466419) (lf 136347495497768) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 981884780365283382) (lf 14832853149) (lf 14832853149)) (node (lf 3408183) (lf 1008926170412744794) (lf 3408183) (lf 3408183))) (node (node (lf 48929945329673) (lf 963856087935942684) (lf 747678908312502292) (lf 48929945329673)) (node (lf 69823350956087) (lf 864785690750566444) (lf 69823350956087) (lf 69823350956087)) (node (lf 136355549855972) (lf 112157300195386) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424615) (lf 137998105133068) (lf 3424615) (lf 3424615))) (node (node (lf 53330676293657) (lf 1144000075715264540) (lf 828753601639006240) (lf 53330676293657)) (node (lf 48933166948361) (lf 1144008871808679980) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 9150548936441364922432) (lf 2007269) (lf 2007269)) (node (lf 918828887084204043) (lf 1130507971215212582) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1597603) (lf 1116987273641295896) (lf 101165136265224) (lf 1597603)) (node (lf 24741897609229) (lf 112155286732840) (lf 104465953275966) (lf 24741897609229)) (node (lf 118761685926038) (lf 1144031961552699444) (lf 118761685926038) (lf 118761685926038)) (node (lf 3195157) (lf 8855401042256591503444) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 1117004865827602456) (lf 7231790286609372577804) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1008923970718318632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382577635358) (lf 8855392018564662329398) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3260743) (lf 9150621011627589025888) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897410068490) (lf 8043555121041219354652) (lf 7969687076654419230742) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 7896071249239915102252) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 1080981565829988410) (lf 15906676909) (lf 15906676909)) (node (lf 3457393) (lf 1130491477466808342) (lf 3457393) (lf 3457393))) (node (node (lf 3422904355) (lf 1026906483658915868) (lf 972865486751203360) (lf 3422904355)) (node (lf 14832738501) (lf 1116992771199516724) (lf 14832738501) (lf 14832738501)) (node (lf 16712130743) (lf 112157300195400) (lf 16712130743) (lf 16712130743)) (node (lf 131948911951879) (lf 1103489672657010736) (lf 131948911951879) (lf 131948911951879)))) (node (node (node (lf 13221798021) (lf 139646432870424) (lf 747687700647411720) (lf 13221798021)) (node (lf 1062946280693907596) (lf 1008906378532012072) (lf 12348932190) (lf 1062946280693907596)) (node (lf 53332287332425) (lf 1080989262411497524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 9371972926716181774420) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 1080981565829988376) (lf 7969732107153134878732) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1144039658134208552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 8855464076158700388406) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 137999044263944) (lf 3375445) (lf 3375445))) (node (node (lf 88521223397517) (lf 1008892084880834588) (lf 7969759134248457289750) (lf 88521223397517)) (node (lf 14161584323) (lf 8265060173910305767468) (lf 14161584323) (lf 14161584323)) (node (lf 24696987758) (lf 125351439925306) (lf 24696987758) (lf 24696987758)) (node (lf 3539321) (lf 138001058578458) (lf 3539321) (lf 3539321))) (node (node (lf 55528894341157) (lf 954848890023739420) (lf 7969876235535350530084) (lf 55528894341157)) (node (lf 5704933443) (lf 918839882200645684) (lf 5704933443) (lf 5704933443)) (node (lf 2089211) (lf 1117010363385823304) (lf 2089211) (lf 2089211)) (node (lf 131948912001035) (lf 1103489673596534846) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 79791760605869319544422404) (lf 117653516009496) (lf 972870983906312200) (lf 79791760605869319544422404)) (node (lf 35737416605737) (lf 136347495383080) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159866687700) (lf 954863182198292534) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195179) (lf 8486511197877514797142) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279848181766) (lf 1117018059967332376) (lf 7969669061156398088212) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1035922479140732972) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 1144019866924613690) (lf 15906676901) (lf 15906676901)) (node (lf 3277151) (lf 16844931080) (lf 3277151) (lf 3277151))) (node (node (lf 6375612447) (lf 819740901202378780) (lf 972859990266806294) (lf 6375612447)) (node (lf 117111747289221) (lf 8412697176895033917484) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056437) (lf 1008911876090298432) (lf 2056437) (lf 2056437)) (node (lf 119852807421963) (lf 1130522264463933472) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 88859811120685952419553286) (lf 8486511165991677591580) (lf 101166210727974) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 125351037042740) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204511772862) (lf 1144040757645852744) (lf 140204511772862) (lf 140204511772862)) (node (lf 918820090991050776) (lf 134704670638154) (lf 918820090991050776) (lf 918820090991050776))))) (node (node (node (node (lf 286727) (lf 136347495235608) (lf 747678904554258440) (lf 286727)) (node (lf 90068884478223274941366282) (lf 981879282806915112) (lf 101166881488944) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 1035944469373550644) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 9371927886321861476428) (lf 3326217) (lf 3326217))) (node (node (lf 385041) (lf 117653516124184) (lf 118753161986056) (lf 385041)) (node (lf 12282388643) (lf 1035940071326973992) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 1116992771199664182) (lf 14832804045) (lf 14832804045)) (node (lf 3309885) (lf 9371972930014716657754) (lf 3309885) (lf 3309885))) (node (node (lf 10330573015638421454856) (lf 85769020833820) (lf 855785094202769428) (lf 10330573015638421454856)) (node (lf 96111964126363120197550110) (lf 963864884029112364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16644964582) (lf 981901273039798330) (lf 16644964582) (lf 16644964582)) (node (lf 3391851) (lf 1130485979774369812) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454621) (lf 7896071240443822080028) (lf 855785095008075808) (lf 123708011454621)) (node (lf 1477229061188648968) (lf 100059450884148) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 8121147495) (lf 8486511185782886891584) (lf 8121147495) (lf 8121147495)) (node (lf 100059182432267) (lf 1130522264866586662) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 1409359877) (lf 105557411659800) (lf 972859988789870600) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 123151745187880) (lf 107764488126532) (lf 11068262641749675245580)) (node (lf 135254360342678) (lf 119853881704500) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227927) (lf 8412697198885266473044) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 1008922871206674456) (lf 666609716973174796) (lf 10403094675)) (node (lf 101717107957911) (lf 1117010363385823272) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457315872) (lf 8265105215404137693238) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424585) (lf 1144037459111002208) (lf 3424585) (lf 3424585))) (node (node (lf 119857237680274) (lf 774704904928591900) (lf 7969714098252183502870) (lf 119857237680274)) (node (lf 106115691389089) (lf 8486367059599694495788) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826572574827) (lf 1026940568519524410) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359091) (lf 138001058545686) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 1116978477548503068) (lf 828755800930730020) (lf 15235063971)) (node (lf 15906480269) (lf 112155286782004) (lf 15906480269) (lf 15906480269)) (node (lf 16577781975) (lf 981901273039798344) (lf 16577781975) (lf 16577781975)) (node (lf 139646432870411) (lf 138000521216048) (lf 139646432870411) (lf 139646432870411)))) (node (node (node (lf 319495) (lf 954863182198259736) (lf 882795691481792520) (lf 319495)) (node (lf 3288719399) (lf 1144014369366392872) (lf 972881979425620030) (lf 3288719399)) (node (lf 48933972287513) (lf 1080990361923141684) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162407) (lf 9371981933915436531796) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670533) (lf 1026940568519524376) (lf 7969786150348663422988) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1144046255204073512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 1144014369366818870) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 137999715434504) (lf 3490133) (lf 3490133))) (node (node (lf 88521223348365) (lf 1080949679992504348) (lf 882806692101259286) (lf 88521223348365)) (node (lf 42336097181763) (lf 8412670155297269645356) (lf 42336097181763) (lf 42336097181763)) (node (lf 1974509) (lf 1117019159478976570) (lf 1974509) (lf 1974509)) (node (lf 3359103) (lf 1130522264061280282) (lf 3359103) (lf 3359103))) (node (node (lf 125905692565667) (lf 8043744272225569259548) (lf 972867686848200740) (lf 125905692565667)) (node (lf 14698586323) (lf 1008911876090232884) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 1080983764853276744) (lf 2007277) (lf 2007277)) (node (lf 112157300195339) (lf 138001460871230) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 614411) (lf 126450682773528) (lf 96761721257992) (lf 614411)) (node (lf 62125695672337) (lf 954868679756480552) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 1026920777309962294) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 9371954913417183887446) (lf 3326251) (lf 3326251))) (node (node (lf 14362534034) (lf 131948912394264) (lf 828750302298767380) (lf 14362534034)) (node (lf 483373) (lf 1144008871808237612) (lf 483373) (lf 483373)) (node (lf 1892455) (lf 119852807815226) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 16845094920) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 864776894657544220) (lf 7969732114849716273178) (lf 4228112407)) (node (lf 954875284410613892) (lf 9371927868729675431980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056439) (lf 1144019866924679232) (lf 2056439) (lf 2056439)) (node (lf 864776894657298443) (lf 1130496975964553252) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 15436406946) (lf 9371954881531346681884) (lf 972868784883286054) (lf 15436406946)) (node (lf 1531270608053633044) (lf 136347495497780) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 1144046255204073544) (lf 3195139) (lf 3195139)) (node (lf 1008892084880637976) (lf 138003205570648) (lf 1008892084880637976) (lf 1008892084880637976))))) (node (node (node (node (lf 548883) (lf 864785690750451736) (lf 882786895388639240) (lf 548883)) (node (lf 1409195) (lf 94565113888808) (lf 882802288686039088) (lf 1409195)) (node (lf 52232641470535) (lf 1144030862041055284) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260685) (lf 8855464088253328293964) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 7114129432) (lf 5682263784414951669772) (lf 1140957193)) (node (lf 3557187605) (lf 963886874261880872) (lf 3557187605) (lf 3557187605)) (node (lf 53332690034775) (lf 8043699250522946633782) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 1080983764853407834) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 774704901304713244) (lf 972878684514615316) (lf 32437539397651)) (node (lf 140200686117047) (lf 1035922479140782124) (lf 140200686117047) (lf 140200686117047)) (node (lf 1630363545429098538) (lf 1080980466318344250) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539307) (lf 1130494775867523092) (lf 3539307) (lf 3539307))) (node (node (lf 123158188531868) (lf 864776897476165660) (lf 972878685319921696) (lf 123158188531868)) (node (lf 12175328511995280900106) (lf 954863182198259764) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8523800663) (lf 8855464081656258527296) (lf 8523800663) (lf 8523800663)) (node (lf 4832264203) (lf 138001058709546) (lf 4832264203) (lf 4832264203)))) (node (node (node (lf 2483134469) (lf 117653515960344) (lf 972862187813158920) (lf 2483134469)) (node (lf 95119232770189) (lf 131948911951912) (lf 107764488454212) (lf 95119232770189)) (node (lf 66526426882133) (lf 1026943867054456884) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 9371927890719907987540) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 1080980466318344216) (lf 6493929530858903093260) (lf 12013723795)) (node (lf 101717107859607) (lf 1144034160575987752) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305049) (lf 9150548930943806783542) (lf 15101305049) (lf 15101305049)) (node (lf 3195211) (lf 1117018059967381604) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 819740897712701468) (lf 828752501456273430) (lf 18143888236557)) (node (lf 106115624272032) (lf 9371810775139363586092) (lf 106115624272032) (lf 106115624272032)) (node (lf 69826572574767) (lf 1117012562409111610) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506547) (lf 1130522263792844822) (lf 3506547) (lf 3506547))) (node (node (lf 12013887651) (lf 8486421093999130017820) (lf 7969786163542802956324) (lf 12013887651)) (node (lf 1843405) (lf 123151745237044) (lf 1843405) (lf 1843405)) (node (lf 206716307161176) (lf 1080980466318344264) (lf 206716307161176) (lf 206716307161176)) (node (lf 105557411708939) (lf 138001864130628) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 40134925950981) (lf 1026920777309929496) (lf 101166210138120) (lf 40134925950981)) (node (lf 4228243499) (lf 116553870164008) (lf 972885279034245188) (lf 4228243499)) (node (lf 66526963769369) (lf 136347495776308) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 9372026969911710318676) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 1026943867054456856) (lf 101164465897484) (lf 116558232961156)) (node (lf 136352328261814) (lf 864785690750517292) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848542244) (lf 963875879145439290) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424599) (lf 138000520839176) (lf 3424599) (lf 3424599))) (node (node (lf 720662262378037388) (lf 819740898920677404) (lf 101165136855062) (lf 720662262378037388)) (node (lf 55531042054213) (lf 8265105209906579554348) (lf 55531042054213) (lf 55531042054213)) (node (lf 974947) (lf 139646433312826) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 1130496975696117792) (lf 3473791) (lf 3473791))) (node (node (lf 1026915284114751620) (lf 8855401011470265925660) (lf 792724798580326438) (lf 1026915284114751620)) (node (lf 14430134467) (lf 1080969471201902644) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 1035951066443415624) (lf 2089087) (lf 2089087)) (node (lf 1144039658134208523) (lf 134703328641092) (lf 1144039658134208523) (lf 1144039658134208523)))) (node (node (node (lf 81000833945388945089052676) (lf 139646432919576) (lf 107764488110088) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1035933474257109032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224209946) (lf 1116992771199549494) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 1035945569153761366) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 774704900767809564) (lf 6493992585651732906004) (lf 18143619768341)) (node (lf 532509) (lf 7822239236948668891180) (lf 532509) (lf 532509)) (node (lf 13208400238163494748198) (lf 7114129466) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 1130484879725854732) (lf 3375461) (lf 3375461))) (node (node (lf 53328528793629) (lf 963856087936090140) (lf 101165405093914) (lf 53328528793629)) (node (lf 1026937276964839556) (lf 9371954890327439704108) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056419) (lf 9371864829330008408128) (lf 2056419) (lf 2056419)) (node (lf 94560953106443) (lf 137999715713060) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 26940786663461) (lf 1116978477548781596) (lf 972868786359828518) (lf 26940786663461)) (node (lf 119311307530389) (lf 981896874993221684) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 8265096220299510841420) (lf 3260675) (lf 3260675)) (node (lf 1080949679992307736) (lf 693631310173929480) (lf 1080949679992307736) (lf 1080949679992307736))))) (node (node (node (node (lf 1335429) (lf 981879282806915096) (lf 720658405899026440) (lf 1335429)) (node (lf 26941055131685) (lf 100059182432296) (lf 972874282844225584) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 1035945568885194804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 8043744303011894837332) (lf 3244303) (lf 3244303))) (node (node (lf 3288473609) (lf 954875276826345496) (lf 6272559594774731063308) (lf 3288473609)) (node (lf 34638307581975) (lf 1035944469373550632) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8043735279319965663286) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342661) (lf 8486529217773582450784) (lf 3342661) (lf 3342661))) (node (node (lf 50031738707987) (lf 774704902646890524) (lf 972858889278636052) (lf 50031738707987)) (node (lf 17047216310) (lf 1144008871808286764) (lf 17047216310) (lf 17047216310)) (node (lf 16175177957) (lf 1008923970718318650) (lf 16175177957) (lf 16175177957)) (node (lf 3342703) (lf 1103489670777962516) (lf 3342703) (lf 3342703))) (node (node (lf 6644080675) (lf 918820090991411228) (lf 7969876233336327274528) (lf 6644080675)) (node (lf 182524098199620) (lf 1026920777309929524) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986667575) (lf 1116998268758081600) (lf 7986667575) (lf 7986667575)) (node (lf 119852807651339) (lf 138000118562858) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 11074117765) (lf 126450682724376) (lf 101165807435784) (lf 11074117765)) (node (lf 130304007577741) (lf 864791188308672552) (lf 12348932166) (lf 130304007577741)) (node (lf 53332287348761) (lf 1117015860944044084) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 9150593983432754987092) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 1008923970718318616) (lf 7969687071156861091852) (lf 1220629)) (node (lf 100617327796375) (lf 1035953265466703912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 9371927874227233570870) (lf 1859683) (lf 1859683)) (node (lf 3375437) (lf 137998104625160) (lf 3375437) (lf 3375437))) (node (node (lf 2214830101) (lf 918820090991247388) (lf 828753600967917590) (lf 2214830101)) (node (lf 4765294659) (lf 94565114118188) (lf 4765294659) (lf 4765294659)) (node (lf 13503521126143666995246) (lf 123152416636986) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3424633) (lf 1130493676758532122) (lf 3424633) (lf 3424633))) (node (node (lf 29139809902627) (lf 7896161312436369653788) (lf 972878685588357156) (lf 29139809902627)) (node (lf 16107962572) (lf 131948912001076) (lf 16107962572) (lf 16107962572)) (node (lf 16712130777) (lf 1008923970718318664) (lf 16712130777) (lf 16712130777)) (node (lf 119852807700491) (lf 134704671424600) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 40134926082057) (lf 105557411708952) (lf 972868784883023880) (lf 40134926082057)) (node (lf 7449600047) (lf 125351036928040) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043093) (lf 1144050653250650164) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424553) (lf 981902373625217110) (lf 3424553) (lf 3424553))) (node (node (lf 47830836387863) (lf 1117015860944044056) (lf 6124994653782087483412) (lf 47830836387863)) (node (lf 16644571321) (lf 963864884029063212) (lf 16644571321) (lf 16644571321)) (node (lf 15369789637) (lf 1035933474257109050) (lf 15369789637) (lf 15369789637)) (node (lf 3391835) (lf 134703328296968) (lf 3391835) (lf 3391835))) (node (node (lf 990879889489035404) (lf 8043600157037493141532) (lf 972859988790263830) (lf 990879889489035404)) (node (lf 117111747289283) (lf 8855401020266358947884) (lf 117111747289283) (lf 117111747289283)) (node (lf 811059) (lf 918839882200711232) (lf 811059) (lf 811059)) (node (lf 2684551179) (lf 1103489671583268896) (lf 2684551179) (lf 2684551179))) (node (node (lf 1368103) (lf 8486484144393913319452) (lf 101166210400294) (lf 1368103)) (node (lf 8043744303020015894674) (lf 116553870278708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563509310) (lf 1144037459110920264) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 819740897712504856) (lf 16442441798) (lf 819740897712504856) (lf 819740897712504856)))) (node (node (node (lf 112711552835717) (lf 1026926274868150296) (lf 12348801032) (lf 112711552835717)) (node (lf 12886352044) (lf 116553870278696) (lf 12886352044) (lf 12886352044)) (node (lf 137453652033690) (lf 8486367065097252634678) (lf 137453652033690) (lf 137453652033690)) (node (lf 3473717) (lf 1117010363385987158) (lf 3473717) (lf 3473717))) (node (node (lf 48930482233367) (lf 864776894657396764) (lf 6494001592850987663380) (lf 48930482233367)) (node (lf 11658630516849915559964) (lf 819749697295401004) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16175128805) (lf 954875276826345530) (lf 16175128805) (lf 16175128805)) (node (lf 3506533) (lf 1130496974353940492) (lf 3506533) (lf 3506533))) (node (node (lf 53328528777233) (lf 1035913683047759900) (lf 6493992592248802672672) (lf 53328528777233)) (node (lf 12027736550504384708614) (lf 1035922479409578028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859763) (lf 9371900858127027437632) (lf 1859763) (lf 1859763)) (node (lf 3892641803) (lf 1130496976098770982) (lf 3892641803) (lf 3892641803))) (node (node (lf 1333091880732508196) (lf 9372062967922403770396) (lf 882806693443436586) (lf 1333091880732508196)) (node (lf 121510599237781) (lf 112157300195380) (lf 121510599237781) (lf 121510599237781)) (node (lf 3482023) (lf 8043744298613848326220) (lf 3482023) (lf 3482023)) (node (lf 3489988632) (lf 792710503452475400) (lf 3489988632) (lf 3489988632)))))) (node (node (node (node (node (lf 155653) (lf 125351036780568) (lf 693635708220506120) (lf 155653)) (node (lf 58827831877675) (lf 94562832187432) (lf 972870985383084074) (lf 58827831877675)) (node (lf 9002984002601856041108) (lf 981901273039798324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 8486484170782192386124) (lf 3211529) (lf 3211529))) (node (node (lf 112161730035853) (lf 1144019866924613656) (lf 972885277557686280) (lf 112161730035853)) (node (lf 3691421747) (lf 954875276826345512) (lf 3691421747) (lf 3691421747)) (node (lf 15101305045) (lf 1008906378532159542) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 8855446081551400173658) (lf 3424567) (lf 3424567))) (node (node (lf 48930482233353) (lf 981870486713860124) (lf 7969759133148945661972) (lf 48930482233353)) (node (lf 69823216705591) (lf 94562832302124) (lf 69823216705591) (lf 69823216705591)) (node (lf 136355549855972) (lf 1117004865827602490) (lf 136355549855972) (lf 136355549855972)) (node (lf 3457383) (lf 1103500665357533196) (lf 3457383) (lf 3457383))) (node (node (lf 87045020344130017658339344) (lf 864776895194464284) (lf 747685503771656224) (lf 87045020344130017658339344)) (node (lf 1477229061188665412) (lf 9150666019036560490540) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2007253) (lf 9371909865326282195008) (lf 2007253) (lf 2007253)) (node (lf 1026915279751708683) (lf 1130511269750145062) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 106663500726404) (lf 1144008871808172056) (lf 855766396733407240) (lf 106663500726404)) (node (lf 3288703013) (lf 116553870114856) (lf 972881985465417790) (lf 3288703013)) (node (lf 1108004270019068054) (lf 1008926169741606964) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227925) (lf 9150548947436481200212) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 1144026463994478616) (lf 666609715362562060) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1026938369496236072) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 9150539923744552026166) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 9371981940512506298464) (lf 3293511) (lf 3293511))) (node (node (lf 10470252690) (lf 8264916049926136627228) (lf 6051252714582900473878) (lf 10470252690)) (node (lf 4362477601) (lf 8043645201829859950636) (lf 4362477601) (lf 4362477601)) (node (lf 15906480301) (lf 1117010363385823290) (lf 15906480301) (lf 15906480301)) (node (lf 3482023) (lf 1130493676490096662) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 1035913683047874588) (lf 828753601907441700) (lf 11208532131)) (node (lf 15906480325) (lf 1144014369366392884) (lf 15906480325) (lf 15906480325)) (node (lf 17114783975) (lf 1080976068271767624) (lf 17114783975) (lf 17114783975)) (node (lf 131948911951883) (lf 134701986136112) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 882795696851353733) (lf 100059450884120) (lf 765702099425329160) (lf 882795696851353733)) (node (lf 1062944631225090188) (lf 1026920777309929512) (lf 7969876249829001691198) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 1117018059967332404) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 1035944469642133588) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122309) (lf 1117010363385823256) (lf 828753600296828940) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 126450951569448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 8855473083357955145782) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 134700912082952) (lf 3391829) (lf 3391829))) (node (node (lf 121506840682651) (lf 1026906483658752028) (lf 828759098526138390) (lf 121506840682651)) (node (lf 15235326147) (lf 9150503889449974857772) (lf 15235326147) (lf 15235326147)) (node (lf 202317723713584) (lf 1080989262411497530) (lf 202317723713584) (lf 202317723713584)) (node (lf 3187075) (lf 1130507970409906202) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 8855392004271011168284) (lf 882795693226885156) (lf 88253503491431971867082756)) (node (lf 5704933395) (lf 954868679756480564) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 1144031961552699464) (lf 2056411) (lf 2056411)) (node (lf 136347495383051) (lf 138001460543550) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 106507) (lf 119852807700504) (lf 101166881308680) (lf 106507)) (node (lf 26941055115281) (lf 139646432919592) (lf 26941055115281) (lf 26941055115281)) (node (lf 136354006221012) (lf 963870381587251254) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244331) (lf 1008923971389489238) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546408279781031942) (lf 1144039658134208536) (lf 828747003763834900) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 94565113954348) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369543845) (lf 112155286896698) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 134704670638088) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 8855256896282189807644) (lf 828750302701420570) (lf 2080595991)) (node (lf 125907840311429) (lf 8486484153190006341676) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007267) (lf 105560230395968) (lf 2007267) (lf 2007267)) (node (lf 774704900767711243) (lf 137999447474208) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 88859811120685952352403462) (lf 1008892085552283676) (lf 7969849215037097885734) (lf 88859811120685952352403462)) (node (lf 1531272257522516036) (lf 126450682888244) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114808510) (lf 131948912394312) (lf 17114808510) (lf 17114808510)) (node (lf 954848888546885656) (lf 16845094986) (lf 954848888546885656) (lf 954848888546885656))))) (node (node (node (node (lf 286731) (lf 139646432772120) (lf 792714901499052040) (lf 286731)) (node (lf 90068884532267570048622602) (lf 1008900880973791272) (lf 972878686393663536) (lf 90068884532267570048622602)) (node (lf 52232775721031) (lf 116555346772020) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 8412724216084984234060) (lf 3178765) (lf 3178765))) (node (node (lf 253963) (lf 119852807815192) (lf 118753564753928) (lf 253963)) (node (lf 12282388627) (lf 112157300195368) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 1144014369366540342) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 1035947768177016922) (lf 3244351) (lf 3244351))) (node (node (lf 10330573015638421438472) (lf 1080949679992406044) (lf 882806691967041556) (lf 10330573015638421438472)) (node (lf 96114251527134608856825886) (lf 981879282807029804) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16644964580) (lf 1008922871206674490) (lf 16644964580) (lf 16644964580)) (node (lf 3441003) (lf 1130488178797658132) (lf 3441003) (lf 3441003))) (node (node (lf 12886220956) (lf 8265006121918684200988) (lf 882806692772347936) (lf 12886220956)) (node (lf 50032947060803) (lf 864791188308672564) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147479) (lf 9150593972437638709312) (lf 8121147479) (lf 8121147479)) (node (lf 3892740107) (lf 137999850127398) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 2483101701) (lf 4832264216) (lf 82469680496648) (lf 2483101701)) (node (lf 97318390292645) (lf 125351036878888) (lf 107764488159300) (lf 97318390292645)) (node (lf 1777753) (lf 1080983764853276724) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 981901274113589332) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 1026937269984591896) (lf 666609718046916620) (lf 12013707411)) (node (lf 105015777091751) (lf 1035947767908483112) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818464) (lf 8412679167994082541622) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457353) (lf 9372026976508780085344) (lf 3457353) (lf 3457353))) (node (node (lf 14631002258) (lf 8855211860285916020764) (lf 6125057705276382412822) (lf 14631002258)) (node (lf 106115691323553) (lf 864785693569187884) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929839) (lf 1035947767908483130) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391859) (lf 1130507970141470742) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 1144000075715379228) (lf 7969759141945038684196) (lf 11476983971)) (node (lf 121509793800333) (lf 116553870164020) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 1008922871206674504) (lf 16577781943) (lf 16577781943)) (node (lf 100059450884103) (lf 138000521347120) (lf 100059450884103) (lf 100059450884103)))) (node (node (node (lf 581639) (lf 963870381587218456) (lf 90164651393032) (lf 581639)) (node (lf 4228259887) (lf 105557411708968) (lf 972885277557702724) (lf 4228259887)) (node (lf 66526426865689) (lf 1117019159478976564) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211559) (lf 1080980466318524500) (lf 3211559) (lf 3211559))) (node (node (lf 85771907383428) (lf 119853881704472) (lf 882806691430170636) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1144050653250650152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1035953273856082082) (lf 105557948629050) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 137999849668616) (lf 3539285) (lf 3539285))) (node (node (lf 121506840682645) (lf 1116978477548339228) (lf 101165136658454) (lf 121506840682645)) (node (lf 46734412161093) (lf 8855392013067104190508) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177905) (lf 1144040757645852730) (lf 16175177905) (lf 16175177905)) (node (lf 3383707) (lf 137999044821018) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 8265105201110486532124) (lf 828755801064947750) (lf 125905692565637)) (node (lf 14295916739) (lf 1026926274868150324) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 1117012562409111624) (lf 2007261) (lf 2007261)) (node (lf 119853881704455) (lf 134703328313412) (lf 119853881704455) (lf 119853881704455)))) (node (node (node (lf 1155085) (lf 7114014744) (lf 972874282441244680) (lf 1155085)) (node (lf 62126769446953) (lf 963875879145439272) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909840411) (lf 1035927976698921014) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 8486529212276024311894) (lf 3391789) (lf 3391789))) (node (node (lf 117659959222418) (lf 139646433312792) (lf 7231844334202947633172) (lf 117659959222418)) (node (lf 483357) (lf 819749694074175532) (lf 483357) (lf 483357)) (node (lf 61029808136231) (lf 123151745351738) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 16442572808) (lf 3440993) (lf 3440993))) (node (node (lf 6375596055) (lf 85766739279900) (lf 828753601236353050) (lf 6375596055)) (node (lf 1026932878448541828) (lf 8412724198492798189612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023651) (lf 8412634137495366893632) (lf 2023651) (lf 2023651)) (node (lf 954848888546885643) (lf 1130500274499485732) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 126456052375714) (lf 9371972895929856196636) (lf 91265773912102) (lf 126456052375714)) (node (lf 1531272257522401300) (lf 139646433034292) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3219847) (lf 1144050653250650184) (lf 3219847) (lf 3219847)) (node (lf 1026906483658555416) (lf 138003205701720) (lf 1026906483658555416) (lf 1026906483658555416))))) (node (node (node (node (lf 548899) (lf 94562832187416) (lf 81368558239752) (lf 548899)) (node (lf 11544125602) (lf 1080958476085461032) (lf 7969876242132420296752) (lf 11544125602)) (node (lf 52232641470487) (lf 981902372551442484) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 9150611993433217990732) (lf 3293453) (lf 3293453))) (node (node (lf 2214731789) (lf 131948912115736) (lf 5903624713299868942348) (lf 2214731789)) (node (lf 3557072917) (lf 981901273039798312) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701915) (lf 8412634131997808754742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 1144034160576118874) (lf 3440961) (lf 3440961))) (node (node (lf 50029725442067) (lf 6715389547731715719196) (lf 101165002637332) (lf 50029725442067)) (node (lf 12886466742) (lf 94565114003500) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545428901930) (lf 1117009263874179130) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244399) (lf 1130496974890811412) (lf 3244399) (lf 3244399))) (node (node (lf 1335331) (lf 8855301932278463594524) (lf 101165807943712) (lf 1335331)) (node (lf 12175328519691862294538) (lf 963870381587218484) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8523800631) (lf 9371972915721065496640) (lf 8523800631) (lf 8523800631)) (node (lf 112155286732811) (lf 1130507971483648042) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 4630618117) (lf 119852807651352) (lf 738678302235164680) (lf 4630618117)) (node (lf 130303739125901) (lf 136347495333928) (lf 12348637254) (lf 130303739125901)) (node (lf 48934106603545) (lf 1035951066443415604) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 8412724220483030745172) (lf 3522841) (lf 3522841))) (node (node (lf 14161207443) (lf 1117009263874179096) (lf 7969669056758351577100) (lf 14161207443)) (node (lf 135802102669463) (lf 1026943867054456872) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304993) (lf 9371909859828724056118) (lf 15101304993) (lf 15101304993)) (node (lf 3260747) (lf 9372063008604333998182) (lf 3260747) (lf 3260747))) (node (node (lf 15944730714125) (lf 85765799706652) (lf 7969732112650693017622) (lf 15944730714125)) (node (lf 106115624206496) (lf 954857684640268332) (lf 106115624206496) (lf 106115624206496)) (node (lf 69826438324327) (lf 1144034160575987770) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 137998776385558) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 918820093004709916) (lf 855785095276511268) (lf 15235113123)) (node (lf 1974477) (lf 125351036928052) (lf 1974477) (lf 1974477)) (node (lf 25233924214) (lf 1117009263874179144) (lf 25233924214) (lf 25233924214)) (node (lf 112155286781963) (lf 16443179078) (lf 112155286781963) (lf 112155286781963)))) (node (node (node (lf 22541666230281) (lf 1035927976698888216) (lf 855775192826560520) (lf 22541666230281)) (node (lf 7449468971) (lf 117653516009512) (lf 118753564753990) (lf 7449468971)) (node (lf 66526426767385) (lf 139646433312820) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326247) (lf 9372062998708729348180) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 1035951066443415576) (lf 972854491634925580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 94562832252972) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 981890277923356730) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 16443179016) (lf 3490135) (lf 3490135))) (node (node (lf 990879889489084564) (lf 7527091322972686172188) (lf 101165136986134) (lf 990879889489084564)) (node (lf 55531042086981) (lf 8412679162496524402732) (lf 55531042086981) (lf 55531042086981)) (node (lf 974931) (lf 1117024657037197370) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 1130500274231050272) (lf 3506559) (lf 3506559))) (node (node (lf 125355399856260) (lf 9150548916650155622428) (lf 7969786164642314584102) (lf 125355399856260)) (node (lf 14430134419) (lf 1116998268757737524) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 123152416637000) (lf 69826438225983) (lf 69826438225983)) (node (lf 85764591550488) (lf 138001863524420) (lf 85764591550488) (lf 85764591550488)))) (node (node (node (lf 81000834017446539126980612) (lf 918839882200645656) (lf 12348604424) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 105560230330408) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558295504352788506) (lf 864791188845625398) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 8855473100950141190230) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 85765396955164) (lf 828752501322055700) (lf 13745439023113)) (node (lf 434221) (lf 7896026213243641315372) (lf 434221) (lf 434221)) (node (lf 15504007335) (lf 131948912115770) (lf 15504007335) (lf 15504007335)) (node (lf 3391845) (lf 1130488178260787212) (lf 3391845) (lf 3391845))) (node (node (lf 53328528793625) (lf 981870486714007580) (lf 972878684917268506) (lf 53328528793625)) (node (lf 56630687899719) (lf 8855464070661142249516) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403)) (node (lf 3489988615) (lf 137999715745828) (lf 3489988615) (lf 3489988615))) (node (node (lf 22542605918217) (lf 1144000075715657756) (lf 828759099868315690) (lf 22542605918217)) (node (lf 121510330785989) (lf 1008918473160097844) (lf 121510330785989) (lf 121510330785989)) (node (lf 3318163) (lf 8855392030659290234956) (lf 3318163) (lf 3318163)) (node (lf 1116978477548142616) (lf 720652908340805640) (lf 1116978477548142616) (lf 1116978477548142616))))) (node (node (node (node (lf 1597573) (lf 1008900880973791256) (lf 738672804676943880) (lf 1597573)) (node (lf 3288703019) (lf 3892740136) (lf 972874283917967408) (lf 3288703019)) (node (lf 119311441748119) (lf 117654858416180) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 8265105231896812109908) (lf 3260687) (lf 3260687))) (node (node (lf 3288604689) (lf 963882476215304216) (lf 6493920523659648335884) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 1117009263874179112) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451359) (lf 8265096208204882935862) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162439) (lf 9371972933313251541088) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 7527046286976412385308) (lf 972858889278668820) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 864785691287486508) (lf 1581121) (lf 1581121)) (node (lf 16175177933) (lf 1026938369496236090) (lf 16175177933) (lf 16175177933)) (node (lf 3375473) (lf 137998642003988) (lf 3375473) (lf 3375473))) (node (node (lf 2886000675) (lf 954848888547246108) (lf 972865486348402720) (lf 2886000675)) (node (lf 182524098199564) (lf 1035927976698888244) (lf 182524098199564) (lf 182524098199564)) (node (lf 17114800375) (lf 1144019866924957760) (lf 17114800375) (lf 17114800375)) (node (lf 125351036878859) (lf 138000118693930) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 13221601413) (lf 7113965592) (lf 882793492458504200) (lf 13221601413)) (node (lf 130303739076749) (lf 918834384642424872) (lf 118759604551754) (lf 130303739076749)) (node (lf 66526426882121) (lf 1144037459110920244) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 9371954912317672259668) (lf 3293467) (lf 3293467))) (node (node (lf 29139004497941) (lf 1026938369496236056) (lf 828750301761896460) (lf 29139004497941)) (node (lf 105015642742935) (lf 125351439925288) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 8412724203990356328502) (lf 6913040483) (lf 6913040483)) (node (lf 3391821) (lf 134700106678280) (lf 3391821) (lf 3391821))) (node (node (lf 2214830093) (lf 954848888547082268) (lf 7969741119849947774998) (lf 2214830093)) (node (lf 5033730115) (lf 1080958476085690412) (lf 5033730115) (lf 5033730115)) (node (lf 13503584177088541573166) (lf 1080987063388209210) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3449251) (lf 1130494776270176282) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 8043735265026314502172) (lf 101166076379172) (lf 29140078370853)) (node (lf 1728595) (lf 136347495383092) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 1026938369496236104) (lf 16712130745) (lf 16712130745)) (node (lf 125351036928011) (lf 138003206307928) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 79790579942186610048679940) (lf 4832313368) (lf 91266847391752) (lf 79790579942186610048679940)) (node (lf 1450033) (lf 126450682773544) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 864791188308705334) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457321) (lf 9150566962934502342742) (lf 3457321) (lf 3457321))) (node (node (lf 47832447000599) (lf 1144037459110920216) (lf 6493929535256949604372) (lf 47832447000599)) (node (lf 4228341803) (lf 981879282806980652) (lf 4228341803) (lf 4228341803)) (node (lf 15369789605) (lf 105560230330426) (lf 15369789605) (lf 15369789605)) (node (lf 3440987) (lf 138001863180296) (lf 3440987) (lf 3440987))) (node (node (lf 2214846491) (lf 8264961085922410414108) (lf 82469680889878) (lf 2214846491)) (node (lf 125907840311491) (lf 9150548925446248644652) (lf 125907840311491) (lf 125907840311491)) (node (lf 679987) (lf 954868679756546112) (lf 679987) (lf 679987)) (node (lf 3892510731) (lf 134700912394272) (lf 3892510731) (lf 3892510731))) (node (node (lf 56628540153895) (lf 8855419025868775440412) (lf 101166210433062) (lf 56628540153895)) (node (lf 1744981) (lf 117653516124212) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 1117018059967332424) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 85765799510040) (lf 16845094982) (lf 85765799510040) (lf 85765799510040)))) (node (node (node (lf 112711552966797) (lf 1035933474257109016) (lf 12348932104) (lf 112711552966797)) (node (lf 16107577516) (lf 123151745351720) (lf 16107577516) (lf 16107577516)) (node (lf 15101305051) (lf 8855301946572114755638) (lf 15101305051) (lf 15101305051)) (node (lf 3506485) (lf 9372062999808240975958) (lf 3506485) (lf 3506485))) (node (node (lf 48929945346057) (lf 85766739132444) (lf 828753600833699860) (lf 48929945346057)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 963882476215304250) (lf 16711999717) (lf 16711999717)) (node (lf 3539301) (lf 1130500272888872972) (lf 3539301) (lf 3539301))) (node (node (lf 53330676293661) (lf 85769020981276) (lf 828752502127362080) (lf 53330676293661)) (node (lf 48933166964805) (lf 8855473077860397006892) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 8043744292016778559552) (lf 1728691) (lf 1728691)) (node (lf 112155286634507) (lf 1130500274633703462) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 1333088032240467976) (lf 94561490010152) (lf 101166478835754) (lf 1333088032240467976)) (node (lf 119311307415701) (lf 1080976068271767604) (lf 119311307415701) (lf 119311307415701)) (node (lf 3514795) (lf 8486466156383682871372) (lf 3514795) (lf 3514795)) (node (lf 3892641816) (lf 101164465094664) (lf 3892641816) (lf 3892641816)))))) (node (node (node (node (node (lf 286725) (lf 7113867288) (lf 720657306387382280) (lf 286725)) (node (lf 58827831894059) (lf 954857684640038952) (lf 855785096081817648) (lf 58827831894059)) (node (lf 9003002017000365523092) (lf 1008922871206674484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 981896876067078220) (lf 3227913) (lf 3227913))) (node (node (lf 918828892453707908) (lf 112155286896664) (lf 118753161953288) (lf 918828892453707908)) (node (lf 3959857203) (lf 981896874993221672) (lf 3959857203) (lf 3959857203)) (node (lf 15101305037) (lf 1035927976699035702) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 9150593986731289870426) (lf 3522871) (lf 3522871))) (node (node (lf 10330573015638421454868) (lf 1008892084880736284) (lf 828759098391920660) (lf 10330573015638421454868)) (node (lf 69823216672815) (lf 918828887084318764) (lf 69823216672815) (lf 69823216672815)) (node (lf 16108011748) (lf 1144026463994478650) (lf 16108011748) (lf 16108011748)) (node (lf 3539303) (lf 137998105296908) (lf 3539303) (lf 3539303))) (node (node (lf 87046200935750735069642768) (lf 7527136358968959959068) (lf 747685506456010784) (lf 87046200935750735069642768)) (node (lf 12101460469257547055112) (lf 9372026947921477763116) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023543) (lf 9371927879724791709760) (lf 2023543) (lf 2023543)) (node (lf 94565113888779) (lf 137999849930790) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1089541) (lf 100059182432280) (lf 882787994900283400) (lf 1089541)) (node (lf 26941055082509) (lf 117653515960360) (lf 104465953439806) (lf 26941055082509)) (node (lf 1108004270019068054) (lf 1026940568519524404) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162391) (lf 9371909876321398472788) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 963886874261880856) (lf 666609715630997516) (lf 5570224147)) (node (lf 105015777091763) (lf 1035945568885194792) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690018337) (lf 9371900852629469298742) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 1080987063388291168) (lf 3342663) (lf 3342663))) (node (node (lf 119857237680274) (lf 8412490002516081475612) (lf 828750302432985110) (lf 119857237680274)) (node (lf 1441187619047604256) (lf 8265006130714777223212) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1080994217999302828) (lf 1144031961552699450) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3506545) (lf 1130494776001740822) (lf 3506545) (lf 3506545))) (node (node (lf 11476967587) (lf 85769021095964) (lf 747687702794911780) (lf 11476967587)) (node (lf 13758931085) (lf 105557411708980) (lf 13758931085) (lf 13758931085)) (node (lf 17114783959) (lf 1117004865827602504) (lf 17114783959) (lf 17114783959)) (node (lf 136347495333899) (lf 138000521019440) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 73735) (lf 864791188308672536) (lf 792723697592205320) (lf 73735)) (node (lf 1062946280693858444) (lf 1035927976698888232) (lf 972881979022819390) (lf 1062946280693858444)) (node (lf 53332287332377) (lf 1144039658134208564) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195173) (lf 8855473099850629562452) (lf 3195173) (lf 3195173))) (node (node (lf 83417800140907063963435012) (lf 1144031961552699416) (lf 747674508655378444) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 1144040757645852712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 9150620988537844842550) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 137999446966280) (lf 3424597) (lf 3424597))) (node (node (lf 86322065875085) (lf 1035913683047710748) (lf 7969786155846221561878) (lf 86322065875085)) (node (lf 124258908405955) (lf 7896161321232462676012) (lf 124258908405955) (lf 124258908405955)) (node (lf 202317723713584) (lf 1117018059967332410) (lf 202317723713584) (lf 202317723713584)) (node (lf 3219847) (lf 137999044624410) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 9150539909450900865052) (lf 972867685371658276) (lf 88255274378863047984037892)) (node (lf 6107619411) (lf 963875879145439284) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 1008926169741606984) (lf 2056429) (lf 2056429)) (node (lf 139646432919563) (lf 138001460576318) (lf 139646432919563) (lf 139646432919563)))) (node (node (node (lf 221195) (lf 123151745237016) (lf 855780690384781320) (lf 221195)) (node (lf 62125695672361) (lf 105557948629032) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354476007638) (lf 981884780365168694) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260715) (lf 8855446079352376918102) (lf 3260715) (lf 3260715))) (node (node (lf 118209782145171) (lf 1080990361923141656) (lf 7231817312605183361044) (lf 118209782145171)) (node (lf 532539) (lf 1080958476085526572) (lf 532539) (lf 532539)) (node (lf 130307497435301) (lf 116553870278714) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342687) (lf 138003205521416) (lf 3342687) (lf 3342687))) (node (node (lf 4228112411) (lf 9150404801462079504412) (lf 7231844337501482516506) (lf 4228112411)) (node (lf 125908377182341) (lf 981879283881033772) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007251) (lf 1080969471201968192) (lf 2007251) (lf 2007251)) (node (lf 85765396856843) (lf 137999447605280) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 127005875298467) (lf 8855446047466539712540) (lf 882796791127900198) (lf 127005875298467)) (node (lf 1531272257522515988) (lf 7114129460) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 136347495776328) (lf 3162371) (lf 3162371)) (node (lf 963856087935844376) (lf 16845226058) (lf 963856087935844376) (lf 963856087935844376))))) (node (node (node (node (lf 548875) (lf 94561490010136) (lf 101165002031112) (lf 548875)) (node (lf 90068884532267569981440010) (lf 1026915279751708712) (lf 101166881816624) (lf 90068884532267569981440010)) (node (lf 52232775720983) (lf 1080980466318344244) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 9150593979034708475980) (lf 3195149) (lf 3195149))) (node (node (lf 385055) (lf 123151745351704) (lf 118754638495752) (lf 385055)) (node (lf 100067571941522) (lf 1080976068271767592) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832738461) (lf 7822338321638029361206) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 8855473103149164445786) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 101165002440724) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1008900880973905964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61030076604459) (lf 1035944469373550650) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 1130491477332590612) (lf 3457387) (lf 3457387))) (node (node (lf 15033704604) (lf 8412580074508629049372) (lf 101165807747104) (lf 15033704604)) (node (lf 58829979623499) (lf 100060390408244) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 9371954901322555981888) (lf 8121147447) (lf 8121147447)) (node (lf 105557411659783) (lf 137999850258470) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 4630585349) (lf 112155286732824) (lf 720660604922314760) (lf 4630585349)) (node (lf 97318390292621) (lf 126450682724392) (lf 972885284000301124) (lf 97318390292621)) (node (lf 53332287348821) (lf 1117012562409111604) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 8855419056655101018196) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 1035944469373550616) (lf 6051207673089068548108) (lf 14161191059)) (node (lf 105015777091735) (lf 119853881704488) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457315872) (lf 8486466144289054965814) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490121) (lf 9372063005305799114848) (lf 3490121) (lf 3490121))) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 6272631657866327261206) (lf 1286173)) (node (lf 106115288670369) (lf 8855301941074556616748) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574823) (lf 119853881704506) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424627) (lf 137998776188950) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 7822338307344378200092) (lf 828759099465662500) (lf 12013854883)) (node (lf 130305886822541) (lf 117653516009524) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 1035944469373550664) (lf 16577650871) (lf 16577650871)) (node (lf 100059450884107) (lf 138001461477438) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 22541666164741) (lf 981884780365135896) (lf 972867685371379720) (lf 22541666164741)) (node (lf 7449485359) (lf 4832313384) (lf 972885277557735492) (lf 7449485359)) (node (lf 66526963769417) (lf 1144040757645852724) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 1117009263874359380) (lf 3227943) (lf 3227943))) (node (node (lf 954848892909928580) (lf 1080983764853276696) (lf 101164465569804) (lf 954848892909928580)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 918839882200645690) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 138000118136840) (lf 3359063) (lf 3359063))) (node (node (lf 121506840682637) (lf 1144000075715215388) (lf 101165136691222) (lf 121506840682637)) (node (lf 55530505183301) (lf 9150539918246993887276) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177905) (lf 131948912394298) (lf 16175177905) (lf 16175177905)) (node (lf 3408255) (lf 137999044952090) (lf 3408255) (lf 3408255))) (node (node (lf 94569074278532) (lf 8412679153700431380508) (lf 7969759143044550311974) (lf 94569074278532)) (node (lf 14295916691) (lf 1035933474257109044) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 1144034160575987784) (lf 1941725) (lf 1941725)) (node (lf 1117015860944044043) (lf 1103500669115629636) (lf 1117015860944044043) (lf 1117015860944044043)))) (node (node (node (lf 42334217805837) (lf 131948912001048) (lf 96764405612552) (lf 42334217805837)) (node (lf 62125695639569) (lf 1008911876090232872) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275530) (lf 100062672142390) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 9150611998930776129622) (lf 3522861) (lf 3522861))) (node (node (lf 14362787991) (lf 1117024657037197336) (lf 7969714097152671875092) (lf 14362787991)) (node (lf 532533) (lf 7084369473998944649260) (lf 532533) (lf 532533)) (node (lf 13208400242012121219142) (lf 125351037042746) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 16845225992) (lf 3490145) (lf 3490145))) (node (node (lf 6375858207) (lf 918820090991296540) (lf 7969759136447480545306) (lf 6375858207)) (node (lf 1026937276495052932) (lf 1008900881645305900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023635) (lf 918839884214009920) (lf 2023635) (lf 2023635)) (node (lf 981870486713761803) (lf 138001058660388) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 15436529831) (lf 8855473069064303984668) (lf 972868784883318822) (lf 15436529831)) (node (lf 121510599237843) (lf 954875276826345524) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227907) (lf 7896161338824648720460) (lf 3227907) (lf 3227907)) (node (lf 1035913683047514136) (lf 16845226078) (lf 1035913683047514136) (lf 1035913683047514136))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038936) (lf 972858889278226440) (lf 77978150488493595035746308)) (node (lf 1400994) (lf 1116987273641295912) (lf 972874282441424944) (lf 1400994)) (node (lf 52232641372183) (lf 1008923970718318644) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 9371972922318135263308) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 136347495497752) (lf 6051198665889813790732) (lf 3288473613)) (node (lf 1387137825643986964) (lf 1008922871206674472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 9371864823832450269238) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 9372026973210245202010) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 774704901707366428) (lf 7969849205141493235732) (lf 50031738724379)) (node (lf 139650863194294) (lf 1080958476085575724) (lf 139650863194294) (lf 139650863194294)) (node (lf 1630361895557480490) (lf 1144030862041055290) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 138001058529300) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 101165808074784) (lf 2617548835)) (node (lf 1679437) (lf 981884780365135924) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 8855473088855513284672) (lf 7986798679) (lf 7986798679)) (node (lf 116553870114827) (lf 138000118366250) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 4630683653) (lf 123151745187864) (lf 747685501624123400) (lf 4630683653)) (node (lf 97318390243469) (lf 139646432870440) (lf 118759604551750) (lf 97318390243469)) (node (lf 53332287348809) (lf 123152416636980) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 1008922871877861460) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 1144030862041055256) (lf 828747003226963980) (lf 14161240211)) (node (lf 105015642841255) (lf 1035951066443415592) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272225) (lf 8412697182392592056374) (lf 15101272225) (lf 15101272225)) (node (lf 3293515) (lf 1144050653250650218) (lf 3293515) (lf 3293515))) (node (node (lf 1946378261) (lf 864776894657495068) (lf 738672808569372694) (lf 1946378261)) (node (lf 106115221553312) (lf 963864884029227052) (lf 106115221553312) (lf 106115221553312)) (node (lf 61030076833839) (lf 1026943867054456890) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375481) (lf 137998776516630) (lf 3375481) (lf 3375481))) (node (node (lf 8338730055520019054755) (lf 8855355975473992138780) (lf 882806693040783396) (lf 8338730055520019054755)) (node (lf 1974497) (lf 126450682773556) (lf 1974497) (lf 1974497)) (node (lf 206716307161176) (lf 1144030862041055304) (lf 206716307161176) (lf 206716307161176)) (node (lf 116553870163979) (lf 16845832262) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 40133852274697) (lf 1080963973643681816) (lf 882796790993436680) (lf 40133852274697)) (node (lf 4228243495) (lf 119852807700520) (lf 118754638495814) (lf 4228243495)) (node (lf 103971162662587912732344344) (lf 1117024657037197364) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3375401) (lf 8412697199984778100822) (lf 3375401) (lf 3375401))) (node (node (lf 116558702747780) (lf 123152416636952) (lf 972854492708667404) (lf 116558702747780)) (node (lf 16644513974) (lf 918828887084269612) (lf 16644513974) (lf 16644513974)) (node (lf 1603336999258325028) (lf 1008911876090232890) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 16845832200) (lf 3178841) (lf 3178841))) (node (node (lf 990879889489084556) (lf 7822239228152575868956) (lf 7969849206241004863510) (lf 990879889489084556)) (node (lf 46734412128261) (lf 8486466138791496826924) (lf 46734412128261) (lf 46734412128261)) (node (lf 974899) (lf 1144046255204073530) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 138001058627616) (lf 3539327) (lf 3539327))) (node (node (lf 1026915284114751620) (lf 9371909845535072895004) (lf 855785095410728998) (lf 1026915284114751620)) (node (lf 14698569923) (lf 1144019866924613684) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 1080987063388209224) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 774704900767711256) (lf 16844931142) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 95118293049477) (lf 963875879145439256) (lf 12348637192) (lf 95118293049477)) (node (lf 91882494649641645491159056) (lf 1144019866924613672) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 137453719216338) (lf 7822284278442500816950) (lf 137453719216338) (lf 137453719216338)) (node (lf 3309873) (lf 9150621006130030886998) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346069) (lf 819740897712603164) (lf 7969732111551181389844) (lf 48929945346069)) (node (lf 434205) (lf 8264961094718503436332) (lf 434205) (lf 434205)) (node (lf 16577781927) (lf 136347495497786) (lf 16577781927) (lf 16577781927)) (node (lf 3424613) (lf 1130493675819008012) (lf 3424613) (lf 3424613))) (node (node (lf 35736342732825) (lf 1008892084880883740) (lf 7969849208440028119066) (lf 35736342732825)) (node (lf 12027664485213765386246) (lf 9150611975841031946284) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056371) (lf 8855392024062220468288) (lf 2056371) (lf 2056371)) (node (lf 3489988619) (lf 137999715909668) (lf 3489988619) (lf 3489988619))) (node (node (lf 26940786663433) (lf 9150666010240467468316) (lf 7969786166841337839658) (lf 26940786663433)) (node (lf 117112149942421) (lf 1026932871938015284) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 9150539935839179931724) (lf 3350935) (lf 3350935)) (node (lf 1144000075715018776) (lf 738667307118723080) (lf 1144000075715018776) (lf 1144000075715018776))))) (node (node (node (node (lf 1335443) (lf 1026915279751708696) (lf 747680004065902600) (lf 1335443)) (node (lf 26941055131661) (lf 105557411659816) (lf 882809992917844030) (lf 26941055131661)) (node (lf 135804250415255) (lf 1080981565829988404) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 8486466160781729382484) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 981896874993221656) (lf 828743704692031500) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1144030862041055272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357932669026334) (lf 8412670160794827784246) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3211591) (lf 1035951066711900256) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 972858889681436692) (lf 85232590831888008332066826)) (node (lf 4362592305) (lf 7527136367765052981292) (lf 4362592305) (lf 4362592305)) (node (lf 16175177901) (lf 1035945568885194810) (lf 16175177901) (lf 16175177901)) (node (lf 3408241) (lf 137998642298900) (lf 3408241) (lf 3408241))) (node (node (lf 3422871587) (lf 963856087936204828) (lf 87967239028768) (lf 3422871587)) (node (lf 1495237412451287052) (lf 100062672109620) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 9372026958916594040896) (lf 16712130791) (lf 16712130791)) (node (lf 126450682724363) (lf 138001058758704) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 11074183301) (lf 131948911951896) (lf 972865486348091400) (lf 11074183301)) (node (lf 792728653582860428) (lf 963870381587218472) (lf 118759604600920) (lf 792728653582860428)) (node (lf 48934106505241) (lf 1035953265466703924) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178785) (lf 8855464092651374805076) (lf 3178785) (lf 3178785))) (node (node (lf 46731190542357) (lf 1035945568885194776) (lf 7231844329804901122060) (lf 46731190542357)) (node (lf 135802505322663) (lf 1080989262411497512) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 9150593966940080570422) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 137998641561608) (lf 3457357) (lf 3457357))) (node (node (lf 1946329101) (lf 963856087936040988) (lf 747680008897871894) (lf 1946329101)) (node (lf 5033746499) (lf 1116987273641525292) (lf 5033746499) (lf 5033746499)) (node (lf 13503584177088541540398) (lf 1117015860944044090) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3473785) (lf 1130496975293464602) (lf 3473785) (lf 3473785))) (node (node (lf 55528357437477) (lf 8412670146501176623132) (lf 101166076510244) (lf 55528357437477)) (node (lf 5839167571) (lf 139646432919604) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 117654858416200) (lf 16711884985) (lf 16711884985)) (node (lf 126450682773515) (lf 16845832286) (lf 126450682773515) (lf 126450682773515)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286781976) (lf 792726996127137800) (lf 79791760533807327459983364)) (node (lf 35737416622121) (lf 7114014760) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 100060390441014) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522857) (lf 9371927891819419615318) (lf 3522857) (lf 3522857))) (node (node (lf 84022336846697872777953286) (lf 1035953265466703896) (lf 828744804740546580) (lf 84022336846697872777953286)) (node (lf 4228341787) (lf 1008900880973856812) (lf 4228341787) (lf 4228341787)) (node (lf 125909316706469) (lf 1080969471201902650) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 16442245128) (lf 3473755) (lf 3473755))) (node (node (lf 2214846487) (lf 8412535038512355262492) (lf 972859988790296598) (lf 2214846487)) (node (lf 125908377182403) (lf 9371909854331165917228) (lf 125908377182403) (lf 125908377182403)) (node (lf 1666396739890462770) (lf 963875879145504832) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 105557411430407) (lf 137999447277600) (lf 105557411430407) (lf 105557411430407))) (node (node (lf 88858040197222780681601030) (lf 9371927859933582409756) (lf 972878685722574886) (lf 88858040197222780681601030)) (node (lf 48933972369429) (lf 119852807815220) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114808566) (lf 126450951569480) (lf 17114808566) (lf 17114808566)) (node (lf 864776894657298456) (lf 16442572870) (lf 864776894657298456) (lf 864776894657298456)))) (node (node (node (lf 94568470126724) (lf 105560230330392) (lf 882809985133166600) (lf 94568470126724)) (node (lf 16107700401) (lf 125351037042728) (lf 16107700401) (lf 16107700401)) (node (lf 14832853205) (lf 918834384642572342) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 8412724223781565628506) (lf 3522869) (lf 3522869))) (node (node (lf 18143619751945) (lf 918820090991149084) (lf 747678906701889556) (lf 18143619751945)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712081639) (lf 981896874993221690) (lf 16712081639) (lf 16712081639)) (node (lf 3359079) (lf 138001058463756) (lf 3359079) (lf 3359079))) (node (node (lf 35736342700049) (lf 1080949679992553500) (lf 7969732118148251156512) (lf 35736342700049)) (node (lf 40136939708425) (lf 9150620983040286703660) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056518695862450) (lf 8265105220901695832128) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94561490010123) (lf 134702523793446) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 1333091880732508168) (lf 819749693805658152) (lf 972878685991010346) (lf 1333091880732508168)) (node (lf 121510330671253) (lf 1117004865827602484) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 9150548943038434689100) (lf 3547567) (lf 3547567)) (node (lf 105557411561496) (lf 882782497342062600) (lf 105557411561496) (lf 105557411561496)))))) (node (node (node (node (node (lf 548869) (lf 131948911853592) (lf 738671705165299720) (lf 548869)) (node (lf 90067113590792198824411146) (lf 963864884028997672) (lf 882806693846089776) (lf 90067113590792198824411146)) (node (lf 9003002018649834291348) (lf 1026937269984591924) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 8855419052257054507084) (lf 3260681) (lf 3260681))) (node (node (lf 253969) (lf 116553870278680) (lf 6308806664) (lf 253969)) (node (lf 3959873587) (lf 1026932871938015272) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 100062672257078) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 9371954915616207143002) (lf 3391803) (lf 3391803))) (node (node (lf 10330573011789929414664) (lf 1026906483658653724) (lf 7969786154746709934100) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 954857684640153644) (lf 69823216672799) (lf 69823216672799)) (node (lf 16644882660) (lf 963886874261880890) (lf 16644882660) (lf 16644882660)) (node (lf 3359083) (lf 137998105427980) (lf 3359083) (lf 3359083))) (node (node (lf 87046201075363972919820304) (lf 7822284264148849655836) (lf 7969759139746015428640) (lf 87046201075363972919820304)) (node (lf 1477229061188665352) (lf 9372062976718496792620) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 8523817079) (lf 8412724209487914467392) (lf 8523817079) (lf 8523817079)) (node (lf 1144008871808172043) (lf 137999849963558) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 872488965) (lf 3892740120) (lf 82468069883912) (lf 872488965)) (node (lf 3020201997) (lf 119852807651368) (lf 104465953570878) (lf 3020201997)) (node (lf 135254427492502) (lf 1035947767908483124) (lf 135254427492502) (lf 135254427492502)) (node (lf 3211543) (lf 8265123246295321624660) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 981901273039798296) (lf 7969660049559096819724) (lf 10134659219)) (node (lf 101717107957927) (lf 1080981565829988392) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818520) (lf 8043744286519220420662) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408201) (lf 1117015860944126048) (lf 3408201) (lf 3408201))) (node (node (lf 14631010459) (lf 8486276978811053899804) (lf 7231844335302459260950) (lf 14631010459)) (node (lf 106115691389105) (lf 8412580083304722071596) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929895) (lf 1008926169741606970) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539313) (lf 1130496975025029142) (lf 3539313) (lf 3539313))) (node (node (lf 12013838499) (lf 1080949679992668188) (lf 7969741127546529169444) (lf 12013838499)) (node (lf 14832738445) (lf 4832313396) (lf 14832738445) (lf 14832738445)) (node (lf 17114783927) (lf 963886874261880904) (lf 17114783927) (lf 17114783927)) (node (lf 139646432870407) (lf 138000521052208) (lf 139646432870407) (lf 139646432870407)))) (node (node (node (lf 188423) (lf 918834384642424856) (lf 101166075904008) (lf 188423)) (node (lf 3288719403) (lf 100062672109608) (lf 972881979022852158) (lf 3288719403)) (node (lf 66526426865737) (lf 126450951569460) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227941) (lf 9150621005030519259220) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 1008926169741606936) (lf 7969759128750899150860) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 139646433312808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 9371981917422762115126) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 134701180551176) (lf 3473749) (lf 3473749))) (node (node (lf 121506572230797) (lf 85769020932124) (lf 855785094336987158) (lf 121506572230797)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 24696987696) (lf 1144039658134208570) (lf 24696987696) (lf 24696987696)) (node (lf 3416479) (lf 137999044657178) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 9371900838335818137628) (lf 972867685774458916) (lf 88255274414894044026257412)) (node (lf 14430150867) (lf 981890277923356724) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 119853881704520) (lf 2056413) (lf 2056413)) (node (lf 1026932871938015243) (lf 138001460740158) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 352267) (lf 125351036928024) (lf 882802288551657480) (lf 352267)) (node (lf 62126769446957) (lf 918839882200645672) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 1008906378532044854) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 9150593984532266614870) (lf 3309867) (lf 3309867))) (node (node (lf 12215050386) (lf 1144040757645852696) (lf 7969687075554907602964) (lf 12215050386)) (node (lf 483381) (lf 1116987273641361452) (lf 483381) (lf 483381)) (node (lf 9003074083391570215076) (lf 117653516124218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 16442441736) (lf 3375457) (lf 3375457))) (node (node (lf 6375596059) (lf 9371765730346996776988) (lf 7969714100451206758426) (lf 6375596059)) (node (lf 1026937276964839618) (lf 9150566939844758159404) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007219) (lf 1116998268757803072) (lf 2007219) (lf 2007219)) (node (lf 85765799510027) (lf 1130494776941264932) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 12215181474) (lf 9150593952646429409308) (lf 7969876236634862157862) (lf 12215181474)) (node (lf 12544182333624451366932) (lf 131948912115764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3187075) (lf 139646433312840) (lf 3187075) (lf 3187075)) (node (lf 981870486713761816) (lf 134704670687320) (lf 981870486713761816) (lf 981870486713761816))))) (node (node (node (node (lf 286739) (lf 94561892663320) (lf 855765297221763080) (lf 286739)) (node (lf 11544125602) (lf 1035922479140667432) (lf 7969849220534656024624) (lf 11544125602)) (node (lf 48934106488855) (lf 1117009263874179124) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 9371954907919625748556) (lf 3244301) (lf 3244301))) (node (node (lf 9961448981879765155846) (lf 125351037042712) (lf 5534689831825006821388) (lf 9961448981879765155846)) (node (lf 3557187621) (lf 1117004865827602472) (lf 3557187621) (lf 3557187621)) (node (lf 8265136760400524181660) (lf 7896125297933001785398) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309887) (lf 9371981937213971415130) (lf 3309887) (lf 3309887))) (node (node (lf 50029859676187) (lf 1144000075715117084) (lf 101165002473492) (lf 50029859676187)) (node (lf 96114251522628260181950494) (lf 1026915279751823404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1630363545429098570) (lf 116555346772026) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506539) (lf 1130493676355878932) (lf 3506539) (lf 3506539))) (node (node (lf 15033958561) (lf 8486367050803601473564) (lf 101165807779872) (lf 15033958561)) (node (lf 12175256454401242972170) (lf 918834384642424884) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8523800679) (lf 1026926275271098432) (lf 8523800679) (lf 8523800679)) (node (lf 105557411659787) (lf 1130500274902138922) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 1409392645) (lf 116553870114840) (lf 101165404733448) (lf 1409392645)) (node (lf 130304007577771) (lf 7113965608) (lf 107764488323140) (lf 130304007577771)) (node (lf 48934106603593) (lf 1144034160575987764) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 9150566961834990714964) (lf 3408153) (lf 3408153))) (node (node (lf 10403111059) (lf 116555346771992) (lf 6272568601973985820684) (lf 10403111059)) (node (lf 135802505339063) (lf 1117012562409111592) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556769312) (lf 8855401025763917086774) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162443) (lf 9371981942711529554020) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236565) (lf 9371720694350722990108) (lf 6493992586751244533782) (lf 18143888236565)) (node (lf 106115624272048) (lf 9150449846254446313516) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129856897071) (lf 1080983764853276730) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473779) (lf 137998776221718) (lf 3473779) (lf 3473779))) (node (node (lf 15235080355) (lf 8043699236229295472668) (lf 792723699068698660) (lf 15235080355)) (node (lf 1062970472097415308) (lf 119852807700532) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2039929) (lf 116555346772040) (lf 2039929) (lf 2039929)) (node (lf 1026920777309929483) (lf 134703329247300) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 40133852209157) (lf 1008906378532012056) (lf 90166262005768) (lf 40133852209157)) (node (lf 3154468903) (lf 112155286781992) (lf 972885277960503364) (lf 3154468903)) (node (lf 53332287234073) (lf 131948912394292) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260711) (lf 1144030862041235540) (lf 3260711) (lf 3260711))) (node (node (lf 116558702747794) (lf 1144034160575987736) (lf 972878683977744396) (lf 116558702747794)) (node (lf 12886417590) (lf 94561892728876) (lf 12886417590) (lf 12886417590)) (node (lf 195719848542276) (lf 954868679756480570) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408215) (lf 134701985955848) (lf 3408215) (lf 3408215))) (node (node (lf 121506572181645) (lf 819740897981153308) (lf 972878684648833046) (lf 121506572181645)) (node (lf 42336097181701) (lf 8043744281021662281772) (lf 42336097181701) (lf 42336097181701)) (node (lf 1974449) (lf 136347495776314) (lf 1974449) (lf 1974449)) (node (lf 3441023) (lf 1130494776672829472) (lf 3441023) (lf 3441023))) (node (node (lf 125355869642914) (lf 8486466129995403804700) (lf 828759099599880230) (lf 125355869642914)) (node (lf 14698602707) (lf 105560230330420) (lf 14698602707) (lf 14698602707)) (node (lf 137455329968348) (lf 1026943867054456904) (lf 137455329968348) (lf 137455329968348)) (node (lf 125351439925259) (lf 134703328510020) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 80999653353768227677749252) (lf 136347495383064) (lf 104465953177608) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 1026926274868150312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224275482) (lf 1080963973643714614) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 9371972927815693402198) (lf 3178801) (lf 3178801))) (node (node (lf 117659959222418) (lf 1144046255204073496) (lf 6125057704176870785044) (lf 117659959222418)) (node (lf 532525) (lf 819749695013699628) (lf 532525) (lf 532525)) (node (lf 13208400242012121219110) (lf 126450682888250) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 1103463281961631756) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 954848888547131420) (lf 882806692369694746) (lf 1318945)) (node (lf 8412670172895966150788) (lf 9150593961442522431532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023603) (lf 8855355995265201438784) (lf 2023603) (lf 2023603)) (node (lf 94560953106439) (lf 1130507971080994852) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 126456052375714) (lf 1080949679992946716) (lf 972868785286086694) (lf 126456052375714)) (node (lf 119311307530437) (lf 963882476215304244) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 8043735291414593568844) (lf 3252619) (lf 3252619)) (node (lf 85769020735512) (lf 666609712007053320) (lf 85769020735512) (lf 85769020735512))))) (node (node (node (node (lf 1204357) (lf 963864884028997656) (lf 81370168852488) (lf 1204357)) (node (lf 1417261) (lf 1144008871808172072) (lf 972874282441457712) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 1026938369496236084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 9372062994310682837068) (lf 3211535) (lf 3211535))) (node (node (lf 2214731785) (lf 139646433034264) (lf 6124985642184786214924) (lf 2214731785)) (node (lf 1499191) (lf 1026937269984591912) (lf 1499191) (lf 1499191)) (node (lf 69825498701855) (lf 7896161326730020814902) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195205) (lf 9372063002007264231514) (lf 3195205) (lf 3195205))) (node (node (lf 50031738740763) (lf 7084324429206577840156) (lf 7969876226739257507860) (lf 50031738740763)) (node (lf 17047224511) (lf 1116987273641410604) (lf 17047224511) (lf 17047224511)) (node (lf 13355938164155175485482) (lf 981902372551442490) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309935) (lf 1130507970007253012) (lf 3309935) (lf 3309935))) (node (node (lf 2885984291) (lf 9371810766343270563868) (lf 7969849211738563002400) (lf 2885984291)) (node (lf 42336231399437) (lf 1008906378532012084) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 9371981922920320254016) (lf 7986798647) (lf 7986798647)) (node (lf 117653515960331) (lf 138000118399018) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 10000375941) (lf 125351036878872) (lf 792721498568917000) (lf 10000375941)) (node (lf 130304007577765) (lf 100059450884136) (lf 12348801094) (lf 130304007577765)) (node (lf 66526963769431) (lf 1080987063388209204) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 8855446078252865290324) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 981902372551442456) (lf 7231817308207136849932) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1144037459110920232) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709823844512) (lf 8855419040162426601526) (lf 123709823844512) (lf 123709823844512)) (node (lf 3342667) (lf 134699569741832) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 85766739230748) (lf 6494001593950499291158) (lf 18143888187405)) (node (lf 1597507) (lf 1008900880974020652) (lf 1597507) (lf 1597507)) (node (lf 69826438324271) (lf 1035951066443415610) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408249) (lf 1130491477735243802) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 9150503880653881835548) (lf 101166076182564) (lf 1351717)) (node (lf 16175079629) (lf 7114014772) (lf 16175079629) (lf 16175079629)) (node (lf 25233924184) (lf 981902372551442504) (lf 25233924184) (lf 25233924184)) (node (lf 117653516009483) (lf 16845832266) (lf 117653516009483) (lf 117653516009483)))) (node (node (node (lf 40134926016521) (lf 1144014369366392856) (lf 91264163037192) (lf 40134926016521)) (node (lf 7449468967) (lf 123151745237032) (lf 118754638495818) (lf 7449468967)) (node (lf 123709622509781) (lf 1144046255204073524) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408169) (lf 8486484176279750525014) (lf 3408169) (lf 3408169))) (node (node (lf 1237015) (lf 1080987063388209176) (lf 5903633724897170210836) (lf 1237015)) (node (lf 136352328261814) (lf 954857684640104492) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848296484) (lf 1026926274868150330) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359067) (lf 138001460477960) (lf 3359067) (lf 3359067))) (node (node (lf 990878240020267148) (lf 7896026204447548293148) (lf 7969876227838769135638) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 963864885371519020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811091) (lf 1144050653250650170) (lf 811091) (lf 811091)) (node (lf 85763786211339) (lf 1130507970812559392) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 125355869642884) (lf 8265123215508996046876) (lf 882806693175001126) (lf 125355869642884)) (node (lf 14698569875) (lf 112155286896692) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 1117015860944044104) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 85765396856856) (lf 134704670638150) (lf 85765396856856) (lf 85765396856856)))) (node (node (node (lf 112710479093893) (lf 1008911876090232856) (lf 118759604551688) (lf 112710479093893)) (node (lf 132504104607917) (lf 112155286896680) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126020867820241050) (lf 7896071254737473241142) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3391797) (lf 9371981935014948159574) (lf 3391797) (lf 3391797))) (node (node (lf 18143619768329) (lf 85765799608348) (lf 738671709057744916) (lf 18143619768329)) (node (lf 368669) (lf 8412535047308448284716) (lf 368669) (lf 368669)) (node (lf 135255434215590) (lf 139646433034298) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457381) (lf 1130494775330652172) (lf 3457381) (lf 3457381))) (node (node (lf 53328528777241) (lf 1026906483658801180) (lf 6125057710773940551712) (lf 53328528777241)) (node (lf 12027736542807803314182) (lf 9371972904725949218860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859795) (lf 9150539929242110165056) (lf 1859795) (lf 1859795)) (node (lf 3892641799) (lf 137999716040740) (lf 3892641799) (lf 3892641799))) (node (node (lf 26940786647049) (lf 9372026939125384740892) (lf 855785095679164458) (lf 26940786647049)) (node (lf 121510599237829) (lf 1035940071326974004) (lf 121510599237829) (lf 121510599237829)) (node (lf 3449251) (lf 9371900864724097204300) (lf 3449251) (lf 3449251)) (node (lf 94560953106456) (lf 765688905285599240) (lf 94560953106456) (lf 94560953106456))))) (node (node (node (node (lf 1597587) (lf 1080958476085461016) (lf 792716001010696200) (lf 1597587)) (node (lf 3020251173) (lf 4832264232) (lf 104465953243198) (lf 3020251173)) (node (lf 135254427492562) (lf 1117010363385823284) (lf 135254427492562) (lf 135254427492562)) (node (lf 3326223) (lf 963886875604074580) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 1026932871938015256) (lf 7010429357724455305228) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 981902372551442472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913288357932668993566) (lf 8486457137089800208438) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3227975) (lf 8855473106447699329120) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897477251082) (lf 7895981168451274506268) (lf 972858890755178516) (lf 85232590957989897477251082)) (node (lf 4362592289) (lf 7822284272944942678060) (lf 4362592289) (lf 4362592289)) (node (lf 15906676941) (lf 117654858416186) (lf 15906676941) (lf 15906676941)) (node (lf 3441009) (lf 1130488178931875862) (lf 3441009) (lf 3441009))) (node (node (lf 6644097059) (lf 1008892084880998428) (lf 972865486348435488) (lf 6644097059)) (node (lf 182524098150412) (lf 1080963973643681844) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130775) (lf 963882476215304264) (lf 16712130775) (lf 16712130775)) (node (lf 7113965579) (lf 1130507971886301232) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 13221666949) (lf 136347495333912) (lf 87967238717448) (lf 13221666949)) (node (lf 1062946280693907620) (lf 981884780365135912) (lf 118759604731992) (lf 1062946280693907620)) (node (lf 66526426882073) (lf 125351439925300) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 9150611997831264501844) (lf 3211553) (lf 3211553))) (node (node (lf 46732801155093) (lf 117654858416152) (lf 7969714092754625363980) (lf 46732801155093)) (node (lf 135802505322647) (lf 1117018059967332392) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 9371954895824997842998) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 137998775795720) (lf 3490125) (lf 3490125))) (node (node (lf 88521223397525) (lf 981870486713958428) (lf 6494019608349008805910) (lf 88521223397525)) (node (lf 5570617411) (lf 1144008871808401452) (lf 5570617411) (lf 5570617411)) (node (lf 1974385) (lf 1144037459110920250) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 1130500273828397082) (lf 3506553) (lf 3506553))) (node (node (lf 55528894308389) (lf 8486457122796149047324) (lf 7969849213937586257956) (lf 55528894308389)) (node (lf 6107603027) (lf 105557948629044) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 1080981565829988424) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 7114014731) (lf 16845832302) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 79791760605864921497911300) (lf 116553870163992) (lf 101166478606344) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 131948912001064) (lf 62125695688745) (lf 62125695688745)) (node (lf 1117015867454570708) (lf 918834384642457654) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162411) (lf 8412724221582542372950) (lf 3162411) (lf 3162411))) (node (node (lf 84023517438318590189256710) (lf 1080989262411497496) (lf 7010438369321756573716) (lf 84023517438318590189256710)) (node (lf 34638576115755) (lf 1026915279751774252) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906676933) (lf 1116998268757737530) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 16844898312) (lf 3490139) (lf 3490139))) (node (node (lf 4228128799) (lf 8486322014807327686684) (lf 972859989193064470) (lf 4228128799)) (node (lf 125908377247941) (lf 8265123224305089069100) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023669) (lf 981890277923422272) (lf 2023669) (lf 2023669)) (node (lf 105557411430411) (lf 137999447310368) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 88859811084653856798556166) (lf 8412724189696705167388) (lf 101166210596902) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 123151745351732) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204511772862) (lf 1080990361923141704) (lf 140204511772862) (lf 140204511772862)) (node (lf 85766739034136) (lf 16845226054) (lf 85766739034136) (lf 85766739034136)))) (node (node (node (lf 112160656171140) (lf 1080969471201902616) (lf 972881979022753800) (lf 112160656171140)) (node (lf 131954281685164) (lf 126450682888232) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832853197) (lf 954863182198407222) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 8486511200076538052698) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233365) (lf 954848888546983964) (lf 7969741118750436147220) (lf 48930482233365)) (node (lf 69823350956091) (lf 9371765739143089799212) (lf 69823350956091) (lf 69823350956091)) (node (lf 16712081637) (lf 1008918473160097850) (lf 16712081637) (lf 16712081637)) (node (lf 3408231) (lf 1130507969470382092) (lf 3408231) (lf 3408231))) (node (node (lf 53328528744465) (lf 1116978477548388380) (lf 6494001599448057430048) (lf 53328528744465)) (node (lf 48933166964745) (lf 1116987273641803820) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 8855401031261475225664) (lf 2040053) (lf 2040053)) (node (lf 94561892663307) (lf 138001058676774) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 1333091880732491784) (lf 94561892663336) (lf 7969849217236121141290) (lf 1333091880732491784)) (node (lf 9003002018649834406084) (lf 1144026463994478644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 8265123241897275113548) (lf 3383707) (lf 3383707)) (node (lf 116553870016536) (lf 972854491231649800) (lf 116553870016536) (lf 116553870016536)))))))
set_option maxRecDepth 524288 in
private def p37215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x524974532584323e42312c7430c494c8e20a80e2a6430aac0f346398e2a18e298fc5c106320aac7b6931d9f3a07dc76a4b798a5a2de2966c5c10406298c2998a5a822317045088a170a66283a045c5c50116044431092cd047e4c560d58214a5fb06fc72f52f78b820c9c979c2ab062918860888f771f1a18840f98eec8c4304447bb8f8d032a012404582170b821884043808d25e63d941958fab06320c5c970c29706364c6a5c3d28f04dd18860888f771f1a06540249315011617043108fab045a3e6c033824f170e0c6414b81d703b93efe30c808e970f18847d5832b1eca025c776462182223ddc7c681950116085c2e2825b047e085400e92e51e9a01942f2809b1eca4c047df45e5849201242e0808f25da186418d85ef062a193414b81dc82234c5404582351f5608c47cd824700ce085c2e092f7025a4c147a68b8702220c6418b82bb06363cd402381631dda02649764111a5ee04b47df81111eca0ca40c54111a62a022c11a8fab1dda02641188f9b1f1a066c0248b8725ee04b49828f4d007201fc1238067042e17043108315063609bc33785e7074a179432f8fd31fca081c016833b022200525c3d315011608d47d58b8703464b840f352f78b820c5c97e92f6a5bf05049824621a62a022c11a8fab03ea08c47cd819b048e0a5c31092dea63709bc94781dca6331d0c32452fd82de4c5404582351f5608c47cd85c1062e0cd497e8eeca59b17049668316a62f1d1431b53158b820c5c04592cd26271714988c241261f0914986c1a504291a6e3a1869aa6171d1430b432b8b820cac18b408b81163efa984c63d03094c1e04d864ea60b170c093408b8b824c040458fab26070c9c18b53018b820ca418b408b84223e6c04582191eee087478380391eca3bb497e812d00f94bf612380670b820c6418b82ad05560c6c79a8f8d01ee4bf297fc0a701cd4bf604d92f30092193e0c1863d0c57179c30a808e8c4301240ee86490bce180404c92f30c4203dc001805a8c43012407b81f501ba077431587150c9d17de3a2862081174be47df83271f56022c2fb85c1039e3ddc0f88f8d25f70aac18c52f98b820c5a97bcf6506523efa97ac74b0e514b361938fbe8edf17cc328408b8b82022c18b47098e9a08163a3870881173efc18d8a1113fe08447cd82050ede1dc40458329064e3d947d5809b25d9188e15680e683af194404785f30c3907462e192ee81174bcc7b2808b1e9a058c79a81d11f7d073e0e7801903ad07462e082ad06520c52045d2f31eca022c04385f7259a170c093812b027e04b40a08017003a02740578f1d1e0e3cd4017806f0c1a183c2f585ef0ce2188c97a81d11eee06fc06280f31dd94bd69798f65011a021c2e0831706360cac1378faaa5e7170c0ad815d1e9a4bbc79a52f18336077296fd2df1e694bbe057812aa5db09bc975c08f0cde1d0c30a52e9806e01f22fbc5f725cf170418c52e38346079a5c3cf8d03ea3bb259fc3fb01a117de59f85f70b7a3efa5bec1a303d11c863a885430bf317e43904b3f967e2cf47768a1500b2208259fc5f70856170417d8b3b142e3bb42e08b3f00b2208a59dc58725a2175a58dc493094d17de9718b1b0bee2dfa58dcfeb0ad2158496785bf09fe0ab479a8b7d14062c6c4098b3b04d603e47d584271ec92df67f592e91fbd17fe00d8021039917de9718feb0b822cf45c385ff170613e45be858f097e4b9c3a785f70e0213b4974c37f1dd94b9e2e08b8705f6175a2ffc5c325c62d9c2e08b8705f615cc2b485410e3617fc38387490bb6175c24c855116b6143c211846b01ca3d34972c5c302554b8e17d85c124d22cfc2e08feb08a6208a934c58724d14b861558fbea5bf0ab47df52dd889a4a922fec5fd0d0906be2c184590b7d06b60d681af0af94b6e1f292d98d9216d42fdc5fb0e7d4b469688748a5af16242d852d58b0e1762969c7370cef1d1c33b52d18bfe1cd42da44178b2a0dcc20b52cf8b4215fc16685bea59b2c3c1738adea597161c2da52c98d8a0f925b9c26b16e54b1e2c985d8a58b1d2c33f52c3894e4b0636187470dd14afe1df83e4a57b11fc2e752bb886a0dcc92a52b981b60a7a95bc28303b60a72396c72d0ab91b1639d86c48bbf17042cd85de8c6317ec31852b580b210f481446d78d821d2c36b52b38dae1d2c39a52b18bee1a0c14f52af8d821b363a586cca55b166421c92ab81b61062954c5710ac649da953c5d50a821d243a5871aa54b16c4951c4a725431ce439d86eaa53f10bc94ec3bd07c54a6e00b801f06d14a66242818ca52f02ac0655295814e032a949c0cb003a074a948c271251f19243a1866ea51b17042e746a18d4206a638a862a834f069c0d4857ca51716f423352898ad615dc21144ab892612aa943c5230b9d4a162bf859b0b7d4a0e2e08d50a503142c282859d0b7d109e196827c8843109c2b68420a4ff12cc2e7527d9dc211ac774527b8a4649e62b9856524ef12342e75275871a144a939c5b309a249c639b86f38e8e1bca937c5730aca148c936c4850b9d49ae1c68472816b02b405a8152a4d316cc2eb92678e6a49963a58748a4c702d40925261889a16da92fc58d0b6949761e583cd004507be0d581eea4b7124492cc3c508d935f621a92589abb357421b843b1ac135766ae844d1af936066c08d8b086a359a92cc3730705) (ReplayFast.packedGroup 6 0x3cc07e8f1f1e6e0ac41968f6f9e7607d479f47ef8fde20ec60580bd128d1fbe3f780bb017e27023f7c8af01821fba32dc7230cb53d867b08f2102063afa7b0c0fb01f23b1233fcf311ec203dc77245618ac24e0c2b0867f0b820c0c9c045618ac23d2c2b092830cfe174c7a64561a69a3dbc0e885c70ac215cc9c3840126c60b549ba53638b8634b4941845926c6347a9c3cd0f03a23dbc7848bb7017e21aa96dc3bf08964b6a2fdc5fb0d913dbe636867f05324db49a68f6f1e224dfe2e1812b1f5b00740f34f6f976e31b443580db1a3e171c2b08573017203cc05f8d0f0802116416a8ed48cff4dc433f92e71e563d0c7d6934d1e2e21ac16780f11ede0cb47ab4f6f976e17147cf833326fe4b7c7b7824503762c4a9c2c5c1064e0c5233fc67f27070b9c5ce47558b0e16ca33fc2e50db219fc9738fac8cff170418c867f1e864dfc7cf832d0b8604ac09385c7003a005c054875503994dfe2e185c504b60ccc09592df003a005c0e68f4f842a09023aac23502b11d267a78f7a8cff0b9433f86d985ce2f3a342c7470db119fe1739383270a314433f85c31852164c2e386850d2a1d542ec82eb0932124c4a38c1b186a062422d84b68cff0a1c33f874b0de2170c614859326e2171414f829d01ae076c62384fb187e2f943a492c70e9a1d1c34386d905c60ba4175820108de2b8c4a382430aae01ec267834d17f11d262e18c290ad215cc9bf467f8b8630a42c985690ae619fc3a4829f0bb2035c9bfc4990926306c9bf8c34a70b164c14393710ae215a417385b30e6a1d2c33f829d03b2076c27b8c46a70717049c0c2e718a54dfe22d8422a6fb12a49bdd2a10b691ce639d8738a6f318740474f2b9e860744795537786564c4a9bacf2926e707447a046d38da61bbc3a946c38e8e1b0a9b8ca5d05ce28ba9b7c2e714b94db67a692830ba63d2a9b5c3271e814da60c48332a6cf164424a85d8a603170c054814502513c3607b80f31e1a4b7c778527d8e961d2496a411182224c0279ecf3d0a1a3d1a088c25b1dfa04447bf81f51da9126e93e8ec0822f045c24d8f4aa647091c1248f789edb011c7cc8f951eda05ac991411184b604447a7536389323cca9a6c0a925c94c064ff82e713f53da617389149df33d7c0ae8f2e9deb2c4c1738ae28223179404581d90ae215a49809351100a4b9400e8017039a4d640884805a69a3c7c0ad8f208eb33d440ad815d1e7a0744793411189ee04422f2c25b0bc9197e10485f3811e4c2c33045ef8e86197a2f5c2e715d1179e7b48ef51df117960458f4f26a24d8c2f3809b009209342f28ecd00ce023c96686170c3a17ac2f986610e2e09342f782651dc2143429c84eb1dbd17be0cd80670412143477045e58422085410b9313046200740c9935925ca17940328ec08bcf026c0fa85e7042a0074972936500ca1d6407b8f1e8bcf07d42f380670eb203dc79345e783ea026c024824d0b82023c30a86190bce17bc300864d259a3c9c07b805b10162014002853303bd4b36024824d011e18642f7864d0c2a179c33785c103364cb497885e509d20a5c9668315158e0c6c2968274a6c73d3c0459301269e3b140fa8f5f00920934034808f0c2a18642f385ef0cde19349b18f5126cb084410a8217032617929b1c049049a170428692f1265a2b1c14b852d062a0c6c13a5361833613ac0f1535f9e4e3c4c766935d81e603729adc099012a3ae29acc1f103ea3b227b4c225043a3da29a8c5c126a14d5e32086058e6618129a5c04903ea4d2a7a7c5c11e9e4d4615683189e9f3bf49ab93511e4a3d3c0b58f8aa6af01940338f3b263e3de29a8c0991d953d3e77e8f25008e022c126808f0c3217bc314935126023d3a9a8d35726a2011c06f8f8b082a3e129abc0f71d954d56023808f2656038a9a8c09d01464d429a9c4b5031d4d469728f3aa69f026c04c8ec4a69b05740b18f369deb086477a534b8052016a975c5c10aea15a498082c7063118363a2860c84e34bac1385349a4ca1bc297ac55d25ea1bc29a3c03900f94d16033804903364cb4104864b8c964d0e3a28660a683062419a52919f0e3b84996809925214cfe30a87430c154c9e04a822504e117d6352808f0bea187a34fc08f0c2a18642f385ef0c021a7c993805ea67b1ccc34f533b8ca21b8c351533183260852996c19b03bd4c9619e841506f14c7e97292fb803a08527a9d2df1ea523a647288ef0a6623a277ed31f2626084497d8efd1f213db604e80a325ca3cf277ed32501164c7c97d93130b820c5c18c829705763db477e531da65a023a7b6cf29043a094c0338f6d02c6028c023809504a6019c9984f6d86363d049729305002e007409681cd1eda0254018931d267301bc13793378c1a4cd63a28670a64b3e7497dc5c125f54c7e98f81a326424c92999d32b011d4cbe3998628a65718a43998618a64b4c5404585c1062e0c6419a829705764b7c992932b1e823e741268f29008e028c99780992663023c7da86190bde18a407184151f794cbe2e185730ad23b7c766927d1dc210a4774850d082a3962996c61d04e619d62f98674a6573ca40b18f40a64f001c1bb532580ca019c79e531fa62a022c2e0831706320c6c15582bb066a4b7c98f93251f223ca47ce8f4104a6058c99353298a662b82993c065008e4bb404c8ed4a64b3e749928f6ca5d3)) (q (ReplayFast.packedGroup 6 0x198431b811306160b840cd8651023d3e2634e8f838e8a1ac27bac5d3279d3dc62e984a09ecf044c2e185c11fb63e147ef85d31a660b847ca93ad1ee207cc5584ef79ef24edc77b4eff9dfe4edc7c94f57811e4cac06f4f11821a17040ad88051eae0aec18c4f059ebe3d247974b3f849a095c7bd4ac79f364edc783465185ee081a324c6170e8a17a430a87430c0201940228215003200740c981a51ece00ac0fb801500be02841bf837d1e223e2459f8f828717011427581f303ad0c2e30c87330c9a3e6c98a8f8d05f64f4402293c703e6065410a81dd003a0a5c14c80e71e69045e7f6864904a60194022819b071613ac0eb81f51f51044e1858113012e02647b18fa90a9e109c7de411386163fb47f181131f8e082c7cc850d022e19267c592f71df9045e1858fed04163e64032810d0b820e2c7d481f5158e4b3408b8a5c871717049fa83168417019402285c1262a08447c5821506320c5c10b82570326069414b831b1eea07cc0ee86510c921b8c3a1861d0cde023c137815b1f520cac7b1411386163fb4032804502ca096404786170e8a18dc3308113262a3e6428682e104160834007811a82270c2c7f6806502ca011412c808f0c2e1d143308f8b02263e6428682e103360832089c30b1f163fb40328165008a096404781131f5207d402282150326075c2758fda8227185c3a285e90c2a1d0c305830b00ca01149db8211042a3c1410b8193004e3dcc037838b022600527e4c7491efd3e460458fc89edb18a42e08319052e3db479393511f213ede0228f8d1fbe3eac7e981f5005a0df402f4f73804e01ca187c09701324fcc7af430b88d63f947b98f9704a6059c03280450616023c04b80991ebe3e9c2a7827d065a3eda185c46b1fca3dcc7cb825302ce01142e086190e6618a4326830b1f8a0c6418b829725e23e1c9f48efc8617186c38a868d1faa3f9412981670ad215cc17085d3061e0c2c9ef829706364e2c7d383211ebe03b40c784b5083d3dce2358f73013202447d393b71e014fa615d832b27d24e7c7af52f1808a4bc40fa8fb7064e3e9a7b9c46b1fca059c03280450b824c5410a8f87003a064c0d282571ee6023c0f986190e6619340ee829701ce0c649f482991f894a3e0fa8275251e4bc29fac3271f793bee04c80911df54fb69f6808ea7e70cac7d353f1881203a29f7c21902214fb630c860500bd4fae7f684151e694f7e7f28fe30ba64f7a30fc61f011d082e170850d05ee082a9f4cf3308d63cba9f3d3c11f26094c7e453e587f6119a9f1c0f301bd4f8602280f701bd4f7e2b985690852170c2e08d331a4a11ac20a8f2ea7bb0c949edcf3d1e994f667808f0708d64f5e2868392a78309449e053d5852e079a97bd2f71f791a7e022869e9e9303dc7a4539f81ee4e7a9e9d3c504963e4a9e8d3d104ae09647c053d19f1a09547e453cf85ba34ca9e6c5c30b823e4c7cb85d308d63a3a0ebc1d703bd1cae3a3872b0ab94f2e17f8a369973170c2e08cb905fa0c0469953c98c0a19ca9e3cf9b275a3dda9e2c251048e3e7a9e1c2e51a654f0612c8f9a9973170c2e08cb905fe31929dfc7150d194c2e00a808f261617a2333c6e30ccd3dae7b5930d1f1d4eb60d293ac8d1f0594032868ea77b074c9ddc1a504814ee605386228d4b1a4435253b7845a08429dac14925291a3e184811b0d1e1b8c31d53b385ce25aa99fd33f011d4ec601c8231034a07329d7c617011d4bce2e092f2a75b08ac10953aba6ae060a9d4c2ab06654e9e43682e710794c860d193208cff3d8433f53a581e63c529d1c6050c1d4e7e05180dca73b0b84103539997d60b9c67b537798420b9c6925363878a12442374f6f89223a6a787c3bf07c5366603382069a9b0bb45d34325a6e215849cc939d1e163c3c9d083251edd1b6617682e5176d1a4e62782e71a99196636c8cda864b07442ba85690b8a05bc96f9377058a0b2c0ec93150482096c196827d03d213f40fc865d0cb21a5439d87410d261d546cc8d4f05fe0c92787cf0f1edd3c8e97280a902b13c3e78581d127324e7c79185c3024e04fc78780f326c54e7e785939f039a4e8600e92e4a73f170c00b812aa73b170462985c11aa30b9c6a85399a7323dba9c7d38f176d4e669b8939903764e6e1748bb6a7333c2c0db92df25ca00749ca8ef4a72f0b9c58953958b8a4e4e10a8242a71f0b945e7538785ce0bb466d536d85ca366a7b7cf0b1e124d8a343c7470d0d3d26022809702ba060c06e8f0da65e1902784c5c3024e171c97280a902b201ac0e88f0d1e1203f47904f1f90d60b9443e4f0b8ac24dc47858f3f1e923cdc76081f51e823cec15582b11e860ccc78f80f7270d3d2676093711e924dc42b08f411ede4db47a14f4985ce20ec02c8be49e173b049c5936b271615842ba85691e163c7c162832d1e6e03dc9b14f0ba7163d2478580a70ac24dc42e385750ad24e3c1618f3b065a07cc79c803d0196055411a93918a9e09ea9c7c56105623d029c3c5c1270d4e3633386e30c254e2e2a7827c9edf0aac1958f6ea7130b9c4bd5347846a4d1a941c32b1e7d3d267a08ec11e924a0c2b085c1176e314c5e7883b05fe03cc7a182ad1e3d3d267a08ec125060b649c081011e914e1e475886b05fe21f27a4c5bd1e914a0e9418ec0a7030b9c43552838ac23d049b8928326c721ac173883aa507) (q (ReplayFast.packedGroup 6 0x192498a830b03a214dc31b93c104151886190818284170c2c2e1812b015202740e88053064a01143288069011e186439986290c42082c28693eb27c63c72105c0451e26082c7cc46218c423cd2328c0451f2e3cbc78d8fe300ce03cc20a8f568c9b3e9c7c7850d1f5519260298113022e4f4432486178b8604ac054809d003a074429b82150c2d19262b4857109ee014c7a68f3b09d6014c79f81f50b823d2c2e98ac48a6f025c04c8f531df509c69e293d31f1d045e029832504e23e4408b850d1f89045e08b827184e24c5418581d10b8604ac00e809d260a04b42ba856903ce0a5c1628053064a153c213827d06360e2c29b850d1e0914de79a8f491ec90e2e7938f491ea10c2e02993dc84e3014c19285c304e23f7c7a2812b003a08547ca850d1fa909c6029811327a20c942e185750ad20e2c0e8812b0596007404e80a9042a185c04b809104e214dc2868f5f25be3c02138c5690ae213dc7cc830b04e10e2e02983251e9a3cec7a38f3d00d24eb49db82151e723bcc0c980910715185e0298325008a1924033808f0c321ccc314864d0a1a3e1c79786171e3519360228f351e3a185c7c64649808a04847bc8f2700d20a64047932b26bd18de0b48f351e5e18862868f268c2f0a649ae45379eca4b7c783430b9f3613ac7bc42718b823e6c7bc8f270ba60a64663420b882a4f8a103c69b0c01045e02985c31e86045c7c9412180a6170c7a38f97022f4bec095411382d205b479981d11e95014e08981170132014c5558053022e025c7c5405380a6044c2e181211f223f142868aad00a63e4408981171f8a14342e180571b8d04862e181130242014e08981170132170c2e080531f3e3eac1058fa880a7044c08b80910b8617045638eff040e4c547cc85d3119e014c5584207822e024477b8207158d082e2e98ab1022e044c2e185c100ae3732103c1130b8615c42b485c109ee3d9c2758e8b1d1e14a42a78b3e82430b8452a81170226170c0298862823f01149474117822e044c185811f01163bf431081211f9201142e185c114aa2ac455685330406143429492908243047c08b8efd0c42022c03280450242023c0b3820a8243170408f8319052e0c5c18d830b022e3bf431086190e663db409086491f09048602281f51e21047e0898271262a396429b8f7100ca0114185811704e24c549e9808f0c2e1d1435881130ca214dc7b88065008a0c2c08b8271262a4f4c04786170e8a1ac4330863702260b84090811f0022003c050812d040e085c10e82190b86044c17085c11a6601947ae93d90ba601f478e803d1eed14de13893150226396413893151f263e6c7b88065008a0c2c08b93d3011e185c3a286b10226170c2e08f751eb909c6138864d022614da326c2711f8609c47c28f7127a219341388f948c9b32e418542719ee2019402293d1011e1864399864d0c2e1d1433086370c2a1d0c300830b04e23dac1708f811f2207d4275932c9ed715a42b884f7022e044c03285c30b8234b46998121023e34ac00780a1025a14cc1038f1d1f6e085c10e803f00fa3c1a138c5690ae213dc9e88f710616044c03280450b8617047b58f811f263e440fa84eb1d16075c74781930a52084c10b82709ed73dc4032804527a2023c1858f6b1ef21926324833d1f0d3dae2b4857109ee3dc4032804527a2023c30b87450d620c2c7b58cb9842a32e41084f6b9f363d7427593cc9973064c10b8cb88617045c089830b15573e9477e8f7b1f56170c2b8856909d613dc7458aab03e63dac2868fa68617045c7d281171f3e059403280451f56096404786170e8a1ac40898fdb262a3e3c1858f5c9f9307d47e44cb980ca011404786190e66193408981f525da077414b8cb89fcb1cac37f4fdb8ad215c427b85c30b823e7c7bd8fab1f523cb62e984eb1d1d2cfe2e185c11d2a3a442998e8c86173e7c1858faa8c434f4459f86209e2308541088193042e4c6a0f1d323049e3dea08bc1e3022e0594788832b1ee1045e0f193150b82045c7ed832b06320a5c15d8065008a3e547ef8253011e186439986291e593f6e08b81e3262a044c72ccf950a6f3f7c7e18fdb0617170c2e082e10ba634ca08bc30b03c6170418c82bb052e4c54089808b1cb2045c2b48573085214da72cc30b03c6170418c82bb262a044c03280451e4e094c797808f1fa63e0c30b453780ca170c2e080a3082a396472e853726a90c2e0f1931500ca011418593e7011e185c3a286b103c64c547ae430b83c64c540898065008a4f9c04786170e8a1ac41858f930ca33e447e98fc486170194022808f0c2e1d14330863702260c2c17086508617044c2e185c11eea0c2a7aec11300ca3fb47cc8fd31fc53cb6796939f1eb93f4e19e93d6822f045c7cc4e939d263a047dac4951cb1194608f8121001e19427b8c16502ce3f1a0f1c1e30b820c5c1938fb503c6170418b83271efe15a42b884f703c6022c2e081130b863dc2105c20b1f313e2e2e08317064e0cac7aa41e383c63e0408985c30ae215a42e08fc309ee3e447b8c4eb1d163a3c294854f1d19078e9e88f6702ca0194022808f0c361c5437081130b8615c42b485c109ee078c7c58f8d0ba63dc474783731b99078e0b28065008a023c30c87330c9a044c2e185c11fa613ac6958e8f05c20c0c2e98f992662078a7e9c16500ca011404786170e8a) (ReplayFast.packedGroup 6 0x1d66037938d04110d0e0a685ce86830d0c1a0857c8e9716942ee46638c8e198a3a4c6ed094d1d1e12481f10e8b025401882250e651d0e1df834b07c51cee2de8508859316b416142c1858215bc16446658cca4efc184473380c64ce20ebc04903ad047e124811e8e63019c9ce472f80d23f4a396c04b26c11ca624692988e4700f494947199aba360206ec15d01b91c5e0ae93e08e2b018c7b94713849e4d1224dc05309351c3601e81cc8e033bf43a4405f808a017a02dc04500b50186022806080bb011402e411b80ca046a0eec04903b901ce03180728413019c104411d80ca04721bbc04b06ed01be031806e872301a41c8437580960dd21bcc04b06f1077e02481de83c301240f040e3808e038a06fc04701bd038602380e0871f01a41c7407180c601c2106c06704190e4e03483928deb1cec39646ef8e761c02368c73b0da11aa639d86a88d071cec34146bb8e761bd2357c7470d7519ae3a3866a8bdb1ccc2f646478e66191a34ac7430d5d19f634a867c8cdb1a54336465d8d2a1972319c6950c651bb637786ec8dbf1bbc36f46c98dde1b2235fc6ef0d7d1ab637786ac8e0f1c8c38647038e461c0a35ec7230d791aae39186aa8def1c8c37b45f18e9617c237ec74b0e0d1b963a586fc8d231a4438c46e38d221b9234cc6910d310be637182f88dc31b8c38b46b78e2a1b82321c7150c8517a63a285e88d2f1d1434b46458e8a19122aec7310ab91a26397855c8be31ca42ae42f98d120be200ac5f1002917b62f680148bd317a400a4615812e011430a46b1808a056c04c80fd03ea00a40978614835f167c0d7468d807a4a5a2f1c5c10bc517762e085dc8bc317042f044018b06100223bc5c308ed11d62e1847489cf160427344078b06101a201c58308050ffe2c183fe880b160c20245bf8afe16fa23cc5c308f119860298ee88ca3014c772464d80a63b7a324c0531db518de0298eca8c6b014c764462980a63b1230ec0531d7d186e0298ebc8c33014c75c46178206061230ad3ab00b5179e28f85ce8a774cd4330430d892a2d3a138c6910d6d044e2b0808d0b824c0a047c7430c6902362b0808f011a014c0898ee11dae01a4982813f025a4b7c0e880531da23afc9ad8eb91d7a092c0238169005e09c499f806e84e3014c10b821d04223b32089c0531dae014c770808f02264c541388333011a07440298ed1269e3afc762816906420c3475e80f100a6074475f804700d24c14096864e861b014c7668ed10b8a4c0475c8241043a0b6c5804113811a07442ba85690596023c19982ce81bb027c07880dc811f044c04681d10b8615d42b4808f025600740f382c5065a4e2a047c11702260234047937e82fb007c1b7408f852e044c98a808d03a2014c2e08ee11d8a3afc766806902be011c1288eed0a1a3ba42e9830d04f209f46cd82170a7e14ec38987170e321ccc37186910c521874334808f041205f400780dc861b1434128805303a23afc0238ec502be01a42e0830d11d6023c07880931d7a4c0475c430d8c361c54346825100a63b140af829706360c342e98ee88ac3014c76a4113811a07442ba85690596044a29bc1bf24e50e2e02380491e49044e086856100a63b84776850d263e3b32046c113262a0232192c0531dc10c3e0298ec08617014c776420b8b8a4c3c10841e380a63b42090c61b011d044e089811780a63b5a089c5690ae213dc02985c30b823b2c7768edf09363cb4774408d810e02349ed8f0a811b014c2e18ed71dc23bb4170850d093634b2043cecd00a7014c0898efd010e044c2e08319052e0c5c18d832b0119021e089861500a7170c043812b003a08542e180870256005c00e81d1022e044c02983250116193409092df262604440e685e68243048402983250eb2143477c408d8b8604ac04e9305025a0744090808d1e9205ac7b1408d9e4205847994087822e0484043808d0226014c02285c11e763cfc0fa830b0422085410b83170632064c97041218226014c19285c30b82078c98a831706320c6c14b82bb02420c3c1059305025614dc096809d06560e2c286808a8243044c0f185c106320aec98a81211dfa170c185812b013a4c1409681130b820c6414b831706360cac1c58253011504860f180450b86185c095934d013a1864047806700d2048230cc1130b820c641558297008a186439986290c6e4e9406e46378226170418c82ab00a64dd230bc11303c618562e083190556014c7a041e3822615d42b481e30416074429b92f925ce0c9c163420b8132025c089805325063cda0f1c1130b8615d42b485c104160c5c18c831b052e18540e8930502564bac163812d003a0274193821503c60e2a30ac1130b820c5c0298f3b04924dac79f420b8416170c095809d003a4c1409681d1022601142e0831706324bac10a831b052e3c241c58067011e185430c87430e6618f4314818301ba3c82105c11700a63cfc79d81f500a63d1c034811326ca0c2a08bc11300a615d42b485c1062e0c641939373058d044e0898fc500a6044c19281171f024c547c9850d1f21045e02981131e56045c0b58fc6822f045c0898f9f00a63cac7a185c3025602a478b80f30a6e4d2c30087430c2a09240348045011d044e1058fd50226082c0298325262a3f7c2868f948227014c08993d1022e082c30b80531e89082e08b8053064a)))) (q (q (ReplayFast.packedGroup 6 0x3fc2a0dc4bb099d506613b8334a82f0dcc886460d8c1a01c2a0ac5212519503605f83eaa3a30a0ca06512b881e44aa790c3391e4146968d281f723a1504e0f881f320d50b2e17d82caa82307d408090f0a81f407c07a900aa81b12ec7e1859725e9502e0789020a813502407b80fd21b9502687480f32249501e07b9192a80b41e48a880f32225500e3a485d8a80317543a4c7490ea52cfe59f92ac895b1bb425653ff8902173a996c05920714af60fa81f3235942060fa92089e2f4f347b34417877a105c2538b3f8d9a1b9a389c51b167d1a4629192bc8cd302fc7db463b8492075a308c48102b114e619c837b06e9046e06880cb001f122c1ff4005835a079a001c2e1043a001408d8003001e14e2002c63b0c72199c3088731000a01ba29cc2472101038e0b180a301c509a601f836a81ab051406a426388fe3c5a0efc04b09d601a4286819b04c6075c0ef87130ca609a4348853884c7098c104866926861a449d7826d0a71098e1328263265a14e29fec2ed17714fee0aa8f2527f302a409553f78b164fca9fac7070db94fce69082e718394fae9f593f30fd602fc4de53f38176030445553eb906e250c05e8c06a7d3168c2ee53e7878e4f8e2d6857ca7c30d441f586c70d961bdc33e84d527bf156414a53dd86a24f6e25e84cea7b3169c18885e0a7af0d3426752d3a7ae1bdc26885510ab216cc9698294a7af19e439e82950aaa16ca9e8c49327a2155c2a993d38a1e1c242ea53d189261b7c9d553cf837e0a5433c867b0dee1b24268855707c94f3622093c786a23e1a9e2c5cd278305540a9803701014ede35f86f8a75b16b420f53ab892611b29d2c527097e143a9d1c52300f609020bec01702f94e7e01d8084a73b48c483d837d24714e3682891d706fa47629bfd1cb23b614348f053758d761c7a9b9c0b905294dae8a191cf053248129b2c0bd26014d862d185e0a6bf06f426b4f3783b63cda9aec0db22a14d6e22d92e0a69749942eb53458aba4cfe36483e2a67314642e753358dee19e2999c5cd04814cc624184571ee54cb63709378a65711ec0c65323837a4c7e25e84d0a63714840e9530f871a143a984c38d08d94c0e22292bea573166495c5301877a10cc1f252af8b32036c21980bd08324abc1f252f9871a145297bc67d0d954bc606b829ea5d7163497552b1a5621d3a3a0c741053d4bae14f85b50e8317f43a0446f892611ba973c02700ba4e8c38a52e18b3e16fa85fc133217d2a5e0d581e894f300ec04041b3952e2a0c1a68a78836306c40d9857c9f130cf41bc8f8907254b3619e84eb06f14b262c785d6a533153c196827ea4fb49f439a529789ae4a5693885b285470a8c16b52938a864a462fc873c8547167c0c7845b059e16fa14dc29b0aaa0a8a947c46b071d420610e9080a50700f4068508180de4e346cc506da74601ba7abc0471ead41962638fed8b5615f229dc24704de14ec6cc4fe589ce147c29080849fc702bc07740e182ba4ccc07046df8dbe1d4c36e87070a52143c2a885d49fbf123403d81589fb73edc24a86c124ca17527eacbbd05e62c627e9cbb11f930bcc5864fc792de0bc46674fc59f4a10b424a8fb705f61b0c19886e902de12a27e1c4bb09a13ede1de842d07c93eae37286f09f4b0ef47d24fa989523e9e37687529f4b10b49b383e50d8a1d3a7cfc4830b9d3e6e24183fe9f330f3c23b40d58152048a067c0d5002e033a7cbc5290bad3e562b485ce9f270f241ff4f918a3a14127c7c6bb0e151ae62e185ce86e31ae41ce436786ce006c1b84f8d892612a27c5c47d079210027c3c6c30de6133c2ab83e29f0b16042e74f81879210127bdc6af0dd13de62d684289eef16b41624f75878e100a7b9c3c708013dc61af84e69edb14a428946fd83120cc235cc6fd0d713dae36184951ecf1ba42534471892611c27b2c06500d211cc1df92c90db53d8e39b85b49ebf11fc2c085e69ebb06042574f53819210127a8c4c50986008a7a6c44307ca02e40ac8f4b82de12ba7a4c3c908e91ef613b83328f3b1e7417387bc9e8b1af436e4f4380d2018c1cd4f4180d2019c3b74f3f8b623cf639c870a8edf12f428a46a3850e0c0c1714473877e11ca005c0490d464cf43b78fbf0016077a79dc0690c553ce600b81cc9e6f3f942774ec583063b140374f35807601fa799c03d03a51836306869c9e4f3c9c832825920d93cbe0238415264a1a840714f2b805e011c0498f2b01ba3cb6312860a9e5704dc0374f27849a092c8404f25890e0562790c02d06fa0ddc103805c9e3b3c7490a838124213c761be837f24253c6e05780e69e2f0f3c23a4f13815e048a788c523075d3c260378ec503093c1e1e78f0588f611d2780c0a91dff04fc0914efb8962173a77cd2e9029200dc11c807f01aa3bde2448ef38b06173a776c48b0b9d3ba61a083689dcb0f1c1ff4ee184722b1a76fc5a50bc13b6e9d180709daf00f494a4ed5864e0c4a768c327055a0c4a2a6c54d0b9d3b3628d85ce8cc7065c104866303893b2e19c83749d93029c0774ec58c1a18fa760c34106d90afe15f82b70af91d6601380910eb13afe24484009d7b0dac01081d29d73069c0e94e5981be00560d480149b3715242e74d8180420daa6aec57f0b9d32e63159308969f08ec2e74b3f8912173a563c3a901012ab60ad812f00521852555c3a50101) (q (ReplayFast.packedGroup 6 0x14a42998dde9d3f14a42998e9ea56b036c95a4e458a5214cc72255058926125470c550385ea271aa80c0c1017e1fd2a5bc445296d53fe294853318914eae1df93aaa5670efc9d58587256553f6a61842f182953ee1e9857ca9f3166c2ee52bb88ce107a36bc3bf08e61b5c1f14e479b66391c95d8e229cc312647304eb39d2e3acc6f58e7b06e6124492954f787a603947bc54f586a23e1c39b54f3818202fc3ee4fb589263ed2a78c493286953be17a898ca9db12f429b54eb817a4b6aa74c01b03a54ace95985b2a5b34b641f554e785ca2ecaa72c2e71a9d538ea7182e705da333aa71cbab05ca2f0aa70c4af254216daa6fc2e51779533ea678516a9bb149c724527da4fa16d2a6dc37309d9145e25f85330a2d145637a870b0a2952861a8929ea8a75284a294de38d921cfc9654ddd9bba378aa6cc5291675535e220842d1b7953561b194d38396139aa68c7390ea9533e37a870aa99b14b496454cb85ea25d2070c04701c1270617a89c09f1f3e3c26854c98b0e49caa4ad49f2929531e0bb88789e7b3cf47b654c5928e0bc45e74e1f886a387aa61c441085a2f6aa60c1810fad52fe1738d22a97b2ee41758948a97702a406954b98882110c2168dc0a96f11042168888a96b0b9c3ed54b39a6e14cc69f54b1a95a52be17a82e712e952b65d894ab85d6250295dc533257552a6a5294a785ce0bd44b754a592760bac5d554a3989214cc62b54a185ea4e22a4fc2ed05ea0b9c4b4549d85da0bd44c8549b8b0e16345d1549797660bac4a15495a88e51d617882e5126551561728a1aa8a72edc1758946a88f24d41758ba4a7f72efc1728ba6a7cf110c222883ea7a324dc1758ba683bf091c0ef5325890e4fea001c24b00053c260498f088e67025439953018b1e511a30bc0970c2d3f6e2c88fda9e5f05ac797411f8132047a039c03100e54abe02494549e8f14a49e84aad8b064f9a3e7c3bd255d1f2607e8aac8e630944398472d84a61cb23e3c04b26491e7e017945281bb011c06e471581221c523c0c06500d23d1a3bdc4f328e91dc617682e70f610e6e171839b05ce1efa388c25b06651c3e3c285210f9d0e6e17382f3073614843bf46bb8e7216ca1cdc2e70d7601a403180670e22145438786bf07351c4625e87ba8d771aec290851f0e211aee35d87c70a460bcc3c1471185e61e0235dc2f30e22148c3e48f41097a1c2c35d839d0ef51c463c28f41097a1c2c35d839d0ee119b605f9300873b06fc268437188ba16fa171c39d0f460b8c336879100d2018c29085230f361e7c3c9834d06e23d02336c77d04ca1dd2289d3ad25fd0e7603480630a3614643cf87930f363d0438786bf292a0e72171c06300ce0b8c3d1851d0a321df43cf879b1e821c443368229037a1dd2171c79f0a261c44336949705c61e72a4bc513040a1c74293854285c7144c38586bb05c61df429085230f361e4c25e84cf292b0d343c842e385c61e943ba806300ce08a40de94948a270b8ca4b87a485c701940348067293a526c289949f0f1216342d987370d0e1e7c29485270a2a1ea43ce85590b46178417d82e30f15144e03480670a261e7aa4fd49b00d2019c9ec87a91eda1e7aa4dc70b0e72526c2d9858d0f1152763c7879f293a1c2c39c85b30eaa16142ee87a8a93b3d043cd852105de1df2a4dc70b0e721d549ec87a8a9330e6c3c9549780d24e947a0879d292b13ec3cd5493837a07ec7e194918de6195aa47c01d002e074aa46c1a303d5522e2a392910b6d52262bd82c685470ca4151548785ce0b944145167807a034a7e3cfc705ca0bac4c350bf85ea0bdc57350b9a17242fc8b3548589061002a41c5950b16164475954819bba37842938de69bbb14b42948ddc94ef0d4c1a88a76a0db009c836547f879211daa3ec4c90045515e6218d4585ce3512968c58725a141b6048906d00b546968d281f528ad51ee0578622920f241ca3d8911037e2492a3dc1bb037a250a483c8f1120e0704479547984f2147413e532b82864cac0925477890e50c2341c52d0bae1d3c34186ef053a156427754758ad6158c2b8857728e706b40f45471886610e421f8e388beb0194025840b02ce17d429c542fa85e16caa37c4b528db160c2bf8466a8d7122420254698aca157c21454678a3e1604242928ca8cb0eec21452d1a5a2175231dc1950c750abe15782a50af9518e0ae809b1ead3b160498ec4a87f0efca1f50b9826e04bc85c546182d6105406f545f8b9e152c13d545da87e16c2a2dc2ff286951661d38d9aa8af07cc8d75453826e514aa2ac067033617a2a29c09300e1514625a818c9d9b1214766544f8aee1012a26c489078e1012a25d2910a8101ce1128072a8931cf42db41dd832a0772a23c52d09d950a6a148382a88b15842e750e388d6438aa21d44320e60e04914544386fe0dec83854418b1616d2a1fc5fb07c550f632885cea8774a443aa54398336075aa1bc3a30b9d50d693e8754a867191433854318a3a173a31dc1f10c754fbe9f78086833f1474285419d833e06742f8542f8be21cd2a16c6790cb607eaa15d33d06f150a6356873ea84f142c28484c109cd50962718f32a847452407b918aa843475c0fa9206a83f161c2ea541d8bea0de2816c2ff25a90e3e19e838e9fe711f42e74ff19fe240147f7813120053fc67f88ff3026640b27f8c137025e) (ReplayFast.packedGroup 6 0x5822a62cbed1806302c1c694c4acc710bc22488b8acc310d422788a49ed711047b5929eac8b1104b22565f80320074068565d869611049618f0eacb71bb439256598076055ab2bc3c509224ab2b2ac6e50e35594e2938ea2aca314a42c985d4ac9f0d2c94f564dac0a4a4496b564b817e4c0ab24c283053d59161df834b2c8a3c3c1c686c32c623d9ab23c3bf071a1104b22c34b2c81590e0b08ec4ac830f8c1cc86bd0d8d4eae24b8ec49e8b2ff462c8be9185a31441c6834b27563d141cc563f8a521502b1ec01900420da27f6c58109823fb2959c38d256511be1df846e9647124c5915637ac7a52e2ae2c443088e112c4464b2f965e5712a2ec55b0aaa5172ac6d58d2c6d576eaed8c0eac7b11142248dd69c7738ec22888b4ac770994b0446838b261a0a65eccbd088232226b9c2830b1a0a726adcd5b1ae558e62c48c4cac6f2b5c1778bc2ac6b3a141df8e38a7cf4f9c5f48c390882303a9f3d63527ce11345ec563597be111c6024d5b889a356a64dcc9b088e320aa5cc8d9112a11044594e4d9bae3ab47538e671d420dcc29992549c8f117c71c8e531c8e3932a38d6352972586445994711c4558d6b1c96372c6958e670d8e39087636aab1bc431088e36e2b1acdd7085e399aae1c38d2b8558ce226882aac63314c2498c28ac5f0f14956562dac3e30e460f8439107d58ae25f85270a2158a6b14882b08722f6ab14c44f086a20c2b13d627185e12446105627892a124c60946df871a1b7ab12ca1d05de27eab11c46507fd587eb0f8835087e3052b10cae505de2f42b0fc451086e20c2b0ec82108722d6ab0dc0db22b958662288437089a2222b0bd617087e114c6dc5617911a10ec45c5615917e0e3444d5613831e054ab08c38d2aad4ce62c09338ac1f14a4a0f4b8385e62e0a7a3c38d1e8d555e248955724b55836a2592ca9af712546bd560b87760ffab04d2930ea9581e1e3845907fd581629685408dbf0f1424c86df08d9580e24c85d4ac03069c0e64f4d877e3d32affc51f24ed57f636d86d1255957ee1798b64aa4f0f1ca9355d58da21b6a664c5870b1a3322ac4c2ed2b11562eaea958aabf3146c6ae558bab16251a72ac4931ca957de1809366941707040df8a0aaa4f1164a9355c5ab8a2f4aafac5ab099215f2af9c1c1037e2852af8c4990926399aaf7c5a908c9042e02c810aabdb15dc2b695e8abd70bbc5744a0983822822af4c1e509ed579e24c8e5eabcb06f451a5593a4e216c2a88d5112b25578e2d4857cabc306ec559463b813618eaaefc47d07925776020803d0809576e1798b4ca5474a8c9655295a52a4f6a384d5930e125732aced59d15c5576699f93daabaf0d449ee933fa67e1be2ac3c3bd1cb5245e48b9586ab3307040df8a00ab0f561cacc491785da0bd448b492585ea2492ab4d5690b615756179892985ea24a2ae9cbcd05de2b82ae8c0bf07c92e061798b80965f0bb459755cf80820db2ae6c5330b1e1752ae5c2830e563d8aae4c3531f0d571e0de9272965f0bcc59755c585de2b9aae1cbc705de2b6aae0d5c105da0bcc59855c195d20bbc5ea55bf817a210249dcad705ee24eaadec44927c156ee05f957daafa1be2adcc1bf142d56de17b8930ab6b12542ea55b385ee250aad8c6e50e6956be25f8c32ab5b12ec2c49272ab570a0c2cb85f0ab5312fc29994daab4f1bb4ad2c495094d568e05f87deab430bb44a1559f85e62c9aacec2ef179d566e62c853318954ca69948ae8922f0bcc48b559992220bbc49a55978b1216caacad58f1275564e25f85330a1d564617b8ad4ab0f0bc4ac3558f85e62472ac6c2ed05e62c7a492c2f31249562e17b8ae2ab130bcc595558785ee2b42ac2c36909cd560e01c807eab03096c11f557f8ab60fa2abec6c907d555ee60782f5138955e649c82f1178155de0df8fc2937b0bd44de5575837e23e2ab9c353253955c61df942eaadf55bc17a82e70ecd55be3b282eb0f151dae17a876aaadb03047b2556b887616c2289c513084155a639b868524b5559e2ce84f6aacb05ec0ba88d0aac716a427b53b3a7a20bd49d9551b85d624daa8cd51b2a31531ea63898c9b9f558c6e7845311a1558e2268451111d395624a8e54aac355849fd4f5389120d847a9556185da0b9c665555f85ce33c2aaec2e71a11556e1738cdcaab3062499255578d0a3d9a7a6c4431e9a16daaaac2e51761554e1728bb4aaa32ec41728bc8aa9f0b9c689554d85da552a66fc2e719bd552e1738ce0aa930bb4aa3c2e719a555161738d32aa872ebc1728bc6aa830b9c696553f85da220aa9ec443088e3762a9dc0bf2a730a0c14a553785da35e2a9ac48d1ab954ce2c983010bad54c62c685b2aa5f007c00d80d09e9b123439b873f0d861bb47a6552d890a3572a95c2eb127d54a62d4841ea85f12fc2c4942eaa4f167c20f54cf897e163ca6754d18d921be2a62cc03298a302a79fc5891e7e4e923a7d4d10e9d549622184471ba5375622184471ba9548e2bb856b083d5486249951fa5ba2f92a8ec55b07c9546e17a82ed132954664a582f117a5545e17a89c2aa2b0bd44fa49f185ea27c2a89c7370b655316a628c10aa23161c35dc6bb0e15543e39b85b6aa1b0814a85c71d0a8154262de9038aa0f163c29685d4a98b30347a38c049c9712f41ce4e439c86392aa4ed49d2989390e2968e429bbf))) (q (ReplayFast.packedGroup 6 0x59d6b3a8aaaae7f3c3c5af4b2b96564b42a2dc2892e7d2aae01d8aaa96572caca2d9743962214cc589441d883a106c2be569185ce2c32595d69116555d0604685ceae030f3cb7a4b71966658da5b4cb6f09262d9a5aecb7116d212445ae4acb95965c02b9fc28b004559d62719674ae7b0bb4610573b86020c0c5255739ae72221c2288daaae73112c221888c9af735ec6b05711aa960bb45f556bfae5a5afcb8892a50aa60f8ab9bc2e529655cd6b6c973385b21582b3ad6752e63122c28c858105b25112b3ac5192ce93936af88e4d2a0b125472d4e27aa0a389ab3ac03b00f60da4010854f1d5158deb1b94b92cea38e2754c215047d3a1e3aa92d1286a1cfc17f86ed29665cc42544e0f9d52383c1c68e86a96752cc69c5731863e50d2b97cd4f0a663522b96c2e51aad5cae2458d9aa5b734fc1738c3a959707dc0f8905095632b2c54e8ac5156228d440580bf0b124b6aa61d4c3180210d45ec57218bae5c842ea57298916497401180c708014f0e9e1972785ca0bb450d572585ce298a9e1d3c314395c8eb7f8a74ae1b2ff461c8c0f185a2fa4b86965c99eb33d41738be8ae231b2439f82ed187649845f5553d85da5baa71dd7112a7a38ea6adcd5b05da4f9a759ceb31d595c7eb8f8d12add730e461684932dd55c86a9982ff18ce124c632571f9a060d2c67a571daa9e303ab8dd6fb05da5afc1a58beaadf70bb45ff543fadf634526c2c5b71b0a50fcb5f571985fe2ec2b8bd3ad0b5a15ec161571599d21264673571385fe0c046314cbd997a328a6bbc44318c1356e6ad8d671aee11046c54d5b9ab6111c2218d60ae2337ac72984411d595c3e2238ce6ae1b30b424c8c1eae1720cc24c8830acc359848aa5709a446482c1909190ae0f5be41dc569385fa21c2713ce1b0932389ab30c0f320fd22e6b4988c7093222e2a5bd4b72cc15c16467849111895c0e24a8493153d5c068e792bd20c50d061468340adff0b9453156fd807e034266fccdf05da0b945dd4cdf99be2f4a63acccf060631d2b7dc2e718215b866898d311a0634f4b2e8cf4aa9b5534b70554baa962f52b7cc4871ab902ae05580ad0af95b86b708c2eadef123478856f5890211d2b79c2850506319ab78c0a902a95bbe24683b8addb0b9c69e56ebadd65bb43a78be9181e2ff4b2e8c2caddb2fac6178bff2cba3042b75cc3925a230eab74c0b108495b9e17f94ccadcb2f245df8bc717822f0cb71c4932cb95b8661d8beb17fe3044b13965cadbf162473b56398b661d54b1c56dd85ce354ab6dc2e714c14f0e1738a4a8e9f1d3ca0f4d85a7863612a9fd53f10815b6624385ce9c4b3894b6c8449085e2312712ce25116a10f46da56d99b8610cc44b56d18932583a711ce232da211242198dc0adaf20bc2298bd896672ccc223844b10252cce5998453102922be457844708962242457cdaf08a622bab6ac44708a6229259ad6d5166a114c40b56d5887610fc4094da99b52111c2188db69b53386421d8da8ada710bc22488309c47388c459843d1b655b4644a842f11855b3e5df96cd897a4f5ab65c22520d9495e1c692568597164416556c9871a37f2955c49925555b1e1798a22ac43036c8a74b2dac422cb2b62c52925264b2a955c3c525555ae61a996b8ad5b02e4b5656c380b24132b60c2a31dbd536e29394daad7f35e41768c10a7c302fc9f0550b8de6542a151c48708b64d6c15184b6ad7b164436985d49d5712f40e082831d555aee0e08c56ad730d446d256b78d924a72b5ac3bf078a388ab59c48b08015ac6468843f1cbd5abe21b845111755ab603581588d1f028434756ab88a220aab54c529254d51f62d4857d0833131ca3e42cb8d9a49941e284990832176406b82caac170d1cb0556a7887e236a369c6d30831583e3a7960ead4b114421b881694030bb41798a00843714a410d56a3837a56f2ae3c4bd2b8d49f62c3927c843f087c268569b80b2411ab29c5292d35512634a860a843f1bdca24421b84361c743798205263e087cb475271a4e216daae5c58d2b9556f62d89271a4e24c7a6d1c35306a2368a9a5d34b0e354d1605f95bc9d5717c4378931e9d3f0d449a24e319d3e594c7554a09837e2822334c66909222314b258e248cd339747188669119d3c5e2208f16ad3b5a7441d56a180b256249af569f8d5a1be2b4ec4451e2e2f92b4dc1bd263e4dd410d55e588b23dca7d4cfa90bb156e6adc82f32bc956e6adc8ae8ad331234afc4f8f8916581a111c26b0a85086e25e85430436088c7c7968ead2f03cc8a2562185da5882596cb2d17a15a566c982ed18890c36249830cad27124c24a88b69af7124c6bd56918a662ca2b47c4bd0a215a36a7f968b8a4e3132b44c1bd0ff15a1e1768d90965b0bcc5965685a79a542ab41c4bf0b2e149cb40c1db09dd4fd69fa850e87b300841ec567f87d253449ed55fd871a0e62acfd59f179556767c386a70711562637c86ad07114d8eac4959c963b2c741798bc0a2bb0f1424895fd26c5446e8ae911aacfb534426b519f86a657628aed15d01e2467ab3dc15302aa59e601b80d0acef12fc9a25661acc2369c21c8886acc7598c6dc8433111959d62278db2ace711245ef46bb8b121aec9d2567184d6522ab37c0b301d559b6b2d84a6967f2cfc25355d5abaa496ab35c2650a8559a61a39426accf0994a4556658a52) (q (ReplayFast.packedGroup 6 0x40f2157ceb51bd6385cb238e9683bf0e34a67411783be160428c81170916173c157808d0d620ca42b046b183be160428c848b0b9e15c4273803b1ee21ac4a0c80808d63077c2c085190916173c1928069011a18d427c831b0a7e0c9c0f1934f0d1e085c11f864d152e4e849a88637100a0e2c124931c855f077c2c08519022e122c2e78561055e0c9c19481e30c521ac42b9848b028a138c20246b1861e056c2f242af8b0214642459740823f2cf424982e92dc1045e0ef8519022e0abc2408487091a053c0a68147023e00ec1b480210c9a2aaa08fc51909f20c6c27384c50c9a047c3bd846716ce44448b991dd20ee46442fd91b88c9b09dc754411f8ad615dc5b4872d064e084c18d853f03d20c6414b82ad08ce4a243588cd3023e193455b8b5d1562589a326c8b90c9a446c2868fb51685047e8d8904d023e469a5b4c54f06652d9e9f382f316e12d0ea5982e705d22b7259ecb4316ce2d345b48b3c8c7f18fc70782db1c4f2eac5d78ba72c8a2ea2707c2e705e61f26ba18b0b09261d3a31fc2db1fa517ee0f987c8855f146418d812d0b02173c2b885610c6a139c04683270652078c314934f055e054c18793b902b6187405185fb0946061c31f931709360472347c21127dd17ee2b4857327ca17ec32842af811a4b949d0929b00f6084c9f7411783be14642c08039055e121c0c496d909c618a42b08117028a0c3c0ad9283003a073413b81e30bca0cca157c4e30a321604157814f0b9e15cc2b484672506194405385fb884a51c2157c1df0b0217ec08b85c7091a05348fc827728320ccc26d82af05a919a668a8d3319ee1d0c682464badda30e208bd3b100720c6c28c853f0b02173c3248561010e186c01a8117039a085c13b81e3011a0c94123932106520cec31b8153269e4b94139809d255e19c208bc61b063604b40d18637049e4e840a9830f06520b5408b82970d1d17ee0ef85190b0215cc93c85cf090205340a391f928324ec427c91f904ee0ccc17d83bb063614fc16a8467052e4c84156864b1c762adc66984211d66589c2db85fb0cd12ade55b8dd91c1e236c02c90888c97119c13b84f9063614fc325963719a61084726464b88ce09dc18d875524d250d439b86c30c9610843588e2711720f9488d80bf0a1a38e461a51f9807202028fbc0e9058d4736aa582ed29bd077eb9881dea33315846cd5197878e11928c3c5730b9d326e8fc905f06fa47ea644cc9b089a322259ed65d167945b61a5839e96cb41dc90581f523b92d8e5b2853316c5077e0ef91618a321604b9a511f876e0202358d1f520c245b488191cd0d62461a347c2e10d1d35ee2e1933883bf077c28c8b258b02391a591c2ed17610b4690185d32401077e59182d103be123401c81cd003a063c095967a96470b4401c81df0101192e215842128e10b4688f82d1199e1234325466396462c92325c5810a3259d427385711b350b4626685192cea13e40ef84e7098a447c16885711f090b462b58577091a05342a782130102009418b81e90e5a0b4433184670c95198e2e982d9244247dc56592bd23661434129866285a32cbc74382d11676119c9d68e271af646641909212a23f077cae04cd3a116480490c811f23dd1cb6215841f28e1193688f908d01e64582325d1a124920c8490c42d18b0e1d54933972083bf59d428c8581042e077cb6c857109ce08c411a8325011a021c0f1830b062a3bf4123850d052e18dc326819b0e5a192c10441df83be136c0ef84c50a320b442a7823e85a308b475441df9ab61464b3a84e70392077c27c858119a6391c1685175a47a174c91f4e478b864ffa6c2c3d72de90b4611a807500f60b4403d8d85232e5c3472391ff22ea54f28ffd6b52b0d465e03d92451b090b466c28ccf05a20f4c01142d185a2366c2b492ba85a3171c0a6857d0b5a0c5416884672e11334e03d84f90af65bd41408d85199e334ca9e91971c5f5ad4ac38e2ea32f3a1c1768e272c4e0ef460a4cd38ade15ec95d41df8a321604b9a8d5b0b021464b3a84f90986139c118823503be1ae403d8cd3068a0f44923919723fd491eaa69245999e3a1c17696272aa947feaa597111d2e5bec7298ead2c8e3ad2669c07b19a5077e03d8481029a051c010834507760f4422f953d03be3acc8cbd70d22eb0a14b9d96e083bf117caa68ccf1d0e389ca2e8d7b24d207a418b9245241e478c8ba924723fe465c0ad81de9af735ec17f834b19f6125467f553d9b0a333ca9e85b705da566c2c387352c4e17c4ad78c34ab370bb47438c3b2e365afaa9ec2ed2e19334e6c28ccf19a654f4b9782e72b363142a9ec2ed1d0e5cdc71cd631092614cc6134cd39c72334cb30971899a75bac173971e999f5b941738ccf199633546698cdb2c8e333271cd53d2e323a9c7508e392c6a163cb3b5719a4d20bb4b8c553daa7a598693492d105da0bfc2498bae9b0b552cb8d8d852e59322663f8c83088632223a0c5870e824b2a88ad66122295d5e2d5945b0af95d5617f8c5cae7734f424a8d22ae2b00a402e4d7b9af60bfcb8a4ab183762ac2b4dc1bb2d3558665248a6305fa29d29e5d73b279628e295ed1f7236608649024acb9596411c95e91a2ac2f5864b0b575387925bd2ba8cbc305ce333aba7c44d19c95d3660282e71a155d2e1639749816615f2ba3cbbb04063142ba2c48d2671) (ReplayFast.packedGroup 6 0x4b46a9e810325a1061e3218186aa7b413407c901aaa4b007406555118146037a799c1a71e653bce2418ef2aa1b028c08e524982ba03dc924550588d204929e4d3c904dd53ee0fb805aa9bf4c1418754d5881e11521bbc33d06ed533e013805ca8ff005ca3f54b395ca520e1738b148a77065c10c853aa8ff007c1b543418042007c1a0547593c21fb40c0898ea8bb20d44188495108151164ad890503b627820d5c1ab03cd075e2ce81ec802702bc074400d801a004c0eb487590ea06040bd87e490eb21d40bb89889b1b51146c6888302ee265aa22d44513d205d446d5445830205ec3fa5435808e012415053ff8a3a08fa00ac2a127fe011c00a542988f611daa08c6c30cd9502e12d8546a81301040ea5407817a0faa6f1c3bd0862378c1f253ff853a0a840b480dea7df170c2408d5ca7db14a4a85931ea7cb0d349f1c54126ea133a9d8cf9723fb0bec8fe5383a4ba0ffa3a8c7030ea14df6a1485b08ccb0f4c21242df8eaa1cf42fc960483430b7c0d086651b3147fe25e86f70e0e47fc2684b378a522cdc199825b2c11143ea86850ea58f1bcc36184d705260fa2958c59325624b1a9b1c04527d94d5e0d681eaa6a30cf41ba479f8142056c08e4617894a058430b40dd8f3e3cb406e533b88fa51fa96ac6c30d4d4b4607b9132a57b16449589366a5774544a039078a55f489c275921ea4af0a1c14e5249812e060c9ab805ca48f14b4920524588864df2921d2910b6548868ec841523bd485e2bc856b058d480e82884eb20e5480637982051f8647feb4781b7040208fa8fec25b065d47d6290944f09cd47b60d88214900b03c440251c980f65bda8b0c5c12671446e29194d49ee3147c7b850d585da51d2039c09500e53e4e23e8f92a19f029c07450c983e65042863c4eb259a4cec0f0480582ba2012844d38318d93f4e01f929b01993ed694d96fc9e8b1bcc26b4f399f72173a791c5c128613ad6a928daf089a38d2759d11120ee03cc8a74ea789264b1a750c0e508493a1e07282c69d0b11ac1c74003812a000a72dd3170c05394e22584471111356e0c48f24999f0efc1f44cbd85fe210a644cc8919791d660c7815884570b9c51b411f87920f340954117823e5cc427c811f05b2045c2b09744822f047c16c85190b02045ca2241df82b205540549282822f047c16c81df042e045c28c812d090e333c0e48f4f04562df42338758999f146466747599ab647f491d91dd219e41dc91f824f033614343ac4e4dabe254147424e3b99d2383e1738bdc999f4e4c5aec4c516b90d161e8834496df2d0c9f34b63a9065b7a5a1c2e71681077e0ef811f22c12cee513838d14412cbe1728ace83bf333c0ef4719943e113451442d1ac3a2dba0efc11f03be10ac1688b2f1ab60ffc1e3871905da58b2597c11f03be0b4408b8d5b165e063c0aa4b2f86ca0d742159729003a04aa595d4092072502c8064b1d80b20e12088c1e3022218620efc5810a32077c08f97348cc7288c50f834b1441077e0ef8e0e84f30b9c68241df89f2077c16881170a3209e41af83ae84f3047c59781df023e5d4c13c82ef26c60bccae98b1d2a2109e613c8663165509e6595827905fe2cec5b1849316852c769b18b1d05e6570a71cc1bb14ad389e2e991b29c2f16a4a7d4b5d8a322d72669ccd32485383670691f5219208848d84e0f823e5702706ce0d043208948634e0da18208748d547c986020bfc57542798f922c320efc2d1022e09e40ef85190b020ebc2718d9b0d1f078c046868f0c69077e2c0811f05a2077c2e18d9a9af70b9c6684cd3a49e174c9284ccf85a235ea13cc11f04f12dc61e793e285a3122c24382d1023e356a168c11f0902122c243848d03bf13e4ae08ccf03be2cbc74385d305a12cde17d9268855f09840ff411f822e146408f848703120aba08fc1170a32160408f848b0b9e2cdc2c085190916173c15786190656078c04681118422044410e8086855f1604113cb3d0b9d047e08b85190b02089c08f85cf055e2cde13b9312855f0abc233832b0ca2078c30c8b71043a021c31fc1a504250cae195808c855f05540ac93a10e19047e11381170a32383c706816f091a120427c811f08ce0abc31f8cd30c9518fe965873f0dda2cda168c2d10c7d383611381170a323834707c27703923d3a706c2271bd64a0c1138deb0902045c09581509bd7007479c4d0b9cb65b2473c4b5fa3da42240fa9216844f045c28c85810ef6089c2e784670ca2186431a8b71044208440434b3d9e46055259bc4af166e37aa113c48d0902045c28c877b09f2089c08fce3b023e4f9a113c467044e0aba31fcb371fa50b4696884931c1e389c1748ada844f08440ef822705a218fc59e82f32e8d2d065a08ceb088e342a5a0c4432e9d2cde96587370d860ba45a38b41166e1d0c5af4deb99fe349ca5992571a71077e6f58e0d1d4e34f45b781df187138365a18b3a9bd7334c9658b3b0e6a499496a84931c720bcc5b1411f823e19a20efd6351c1a3a847428203050a077a334c2f32d21047e9f38e0f023d0abe15785b70e6e1b0c33485eb85d217aa157ce53055e3ab2113cb43239243541138b0d05ce2b72669cb3d05e63d146074b5d80320084ac2411f823e2ade61682e71a612ac639690ed202a03dc8704805813e037a3bdc27704891cb6358902901fa44a2358c0f101e6))))) (q (q (q (ReplayFast.packedGroup 6 0x17340f286b31e4242841d083b909060d9c2719392884f3bc4777945f1fde011408e82172e6a152ca3c822f046e426484a8067032e427421383272126056484f809702be09449bc86670e625d4a2f9cf2f212e17cc8554f2f89d22df454b854f04f6090c29085049dab5d3cba34ed1849a3efa397d731057705ac0b682ba8d6703dcba7420d82c23cea08ed0a9023a425c00e820d0d6613a40f4420d823a083484b411d823a423c76882990e5e427a768d0a3215613ac359472f8e5e426c14b8ed48e5f1cbc7f7400d89d65cdc006472faec20474847816b21461054b9c81f5001a1ade27590aa801b002c00683788d67428c08e908f013a42a479790a4893b1054854420d803a4f5208ec11d213e3eb484b820d2e6e4274768909a841b083497d90991f5a425c05790912e72428c85590a909d6059ca1c420d9fde026404b909b2ec6424a08ec0af2122059404e801d2156083485190a9214a174c235811d0d661cbc10a9098823b42a4852846b0c721adc08e849d025a128c0bc818d212517ce27590a2841b42ac057909102ca3eb484b80492e72007410a909903360b842f9820d0a1a42922f9c0652e7217ca7d6d7411f595ce6bb5801d03ce5dac85582592e715dae84b976984ae42aabb3c0e9211d5d9614495ed2be95d16ba29092aec7153cba2576181323fbabafc09929f55ce6b9c909eaebb120c20242bba11e0aec84f574981625d22badc0f72eb3039c847574788121054ba3573182d6059cb98908e9dab3b5484e5755825a048aba9c12321215d3e84e82b1211d5d1e077908eae8b109c84e5743865a4272ba0c2b121395ce6155909ca873019ca1c573783ea3fbab9acef11dde173ab98cf1b21215cbe275833906f136661738d98ae5b08d455557218a42509ab8fc51b278958deb1b9693ae725716ae28453089a22a286bc44b08a238ca6a5d711198f0ba41778ba498f331e46a582fd198d2c0663c830105fe31aa3e4c7c915da2c041818b308f931f2457f82fd163142c665e9693110532f665e8856a15b03ec080810321ad2c161738b04844342b41108219216142b6856821d225d5c6ea8088b4ae33006403f823c923b5c64b8d891d017e2442b8dc0bb017a2b5ab8cc8150faa0304406571185da0bcc1738b00a90f521c42c82ed104d5c36a1190708387366417381c2ae130bb451552e781224b9a069c03701a55c1601f80d2adf72a5c5be8242adef0d9c1db8466ab7f00441ba49bf8fda26fc05f8944997b32f44225501aa0256fc4a656edadda5bdc0c0817711f15bde536817512095bb640087fd02f61f4ab75c3012ea9360e6928cb305fa360ab72ca1d2b3229bab70c2f105ca25aaa04c36d00425022b40c0192d015b7e1e395e2a7eb0ef421883e4a1cf0efc05e83e4a17342e4873505d890e4a32236c38d27ea11b2822c52324ed3fe68c480f7228d1cce01387329fef3fdc8228ff504323fe2822c21d04424112821c49320f13fde7fb9043044a4172a16d42d052958ee294963aad9314746ae56bf89164582a27c48906be513c7b85593ab264f6a105c07b0a4609dc9d1820b24ed34b62e18d2cad6b14847c254d38a420d94a69565d80fe090aaf0c4c503923dc2a5cc35327b54ede412884901821f6297ec5810afe142a4f5c9eb037e243a5b5ca29186206f456e4a0b941657845b54ed3a5fa2a8254ac39f276e135a4e2c5fd0e09238634d86d49143153c2854809837a2b5a1f0c5810b0638cc54a81bf18090f761ee88090896114c228810101fe15fc2c18ed305b222841f08daa91430f74404844b08a6160c45080bb17b122862c1899a9013040407f857f0b0622844049636914359744e248098afe0f8416c8ed287c3062476143dd87ba15fc41f8583116603043f983e1017252e42bf883f0b02238440481bf0afe1604470883f09ae0bb417986f91102208435f81891ab63f7c035839f11415a4602081d32d0300841b643dd8b060f74b3bc82f1ca7111c41543dd8b060f74173885e87bb394c22383dd07c25a44b3b9680ad2316042c188ab088e223ab40c74b112d59de2c392c72a25081e1039350aceb0bb44405661831212da97ad2f5099d59762bf844b017e02f44a55645874a3cd24e2c57f0b06303c45980bb1389236e4e280bf1295229641887e50182229245cc8b92e0a236ab1ac5972d0158c62938540ab030804ac051ff84b647fa776c5831dd958b62c182c72e962ab4074561d9f0e3d8a15ac57d09ee06b415a4d818032360215ac2b503cd582641a82e710c950ce244835f07fd495e0ed9256808f0114023804b204d09be04c8247032e00ac10c81f704de50cc0e155d3808a02641238120a79353ec0fb93c89fe7160c2e18ff2a83f124ca0f55c38b16124495246d38b221b4c2ec538389164e0aae0cb0f159e06fc4ff55af8b0e4a52acdd3dd088e564aac3d3310906115caaac03f07fd4c261e29308a17b14a428844aba6064b0425550b5a17a555485a5585815202b423b516589161012876c52d0b1e4a9a85ec137216931e66cb8cd9060631e285bd0b7026604bc85e50b7a16e04dc8b250e7a14e439c09890eca1cb439409890eaa16b42ec09790b4aaab04cc8b14a15957e28cc0e08a14aa9b06ec0de8c42a487490c2a34af7aa9a2e640dd8af6aa9b06fc0de8acca9f700aca7d554b80560172a9ecdeb0195) (ReplayFast.packedGroup 6 0x4d242c18489041652daac4d3d7069a5622b4ec711186a113c41d568f8a5a36aa943d2872691598e2c584432549588e3888c352bf310e441d551f8a363fca95ec303050e4af2a85d50b187e57e462887112a3e30d2afccc4f18a613ec8768c46aa17306c517950b18162f943888c35078e4b7462884591076113c02c84a70dd61aa41c48347069a42bc5fc41e583ca06d2a85c7112d3a30d25dbc303176d1bf616686fca7bf0a1c95c536388ba1002949c5231dd92f3e94985b295c713047b84711945e1c4461f83b5189e4f7c629962308564d8c62892cb0e7a17e42a386ab1076599c571950b17f2148c5e79662aa1710ac5f293f1869a3c2e02c8388979f4d8c6288711187e4f7c629962308564b2c39b8583181657241d88bf88e234f7c629936318a220ec38889471e1657e2388d3df18a60ed4627936318a2588c215950b0a424fc45e7858125961cf42fc854704b6121c0c485cf0e220cd4b3fc6290cc205842f2566384b612142e78f0b00f64c4aa85c3b5189e4d8c628962308562b8cb338a2ea7e30ed4627936318a2588c215950aa6c7588c5f2845b18361174605842b10764fc49b1871f0d520e241c3835106e630fc27d8c46a7e30ed4627962317ca116c60d845d181610ac41d93df18a6598c2a386a70d86593c5fc8a2f090a0994571852327e23572b31c5410a5a311c517805907120d4427d8c3eaca3036c21990e0ac471b645e795e328a5588672b836aabf3161c2c082f715c614842e785b3090611ec39b8c0b18521b0c22590e6abc7121cb30550bace228baa7dc4470e8552de785894705ee173ca2fc52315c5512e25d9634a7e3170c330849918514f7e9ef93f1173a4f649c75439a89616c29f8d3f10856178c3a593e9188e4b5c39a92c51076306c17d92b9050e2eda9f8d3f1179e4bae9ec874b10762e7460d80db0bc60bec5db94f917ca0a1c628845325d54fc69ef85af063617743a585a718362e7441d82d327c703b421f9620a7bf53e462853d58a9e0cd29ddc3532ae64e6ea6884ce9e17251c2e193051e162edc08a8c28a6c70164517534b89fe30fa58ec43d16394d269cd8ae29ff33fe483744ef897e14cc27753219af203044cb5319837606f462052fb8992085270dc5292a164f6a6d5d34b0a81194e29686529b4f369c21d96d49b4f36ac21f844b1b4d36ae4438431111122a6a5b96631b5622a421e8e1aa15f12241ff509d87f6427a32fc0670cbd088684e8221215d4b3626095e2a2ff2b4c1738b02a2f300fc1fd929b01a145dea3982c6a27f460489c80f720a144b626f8504a163120c6ae50ab878e107a854c2ed10192c5e1738b16a14f1c7c3779634a14b19f414a50a3868e45925a4c0bf1691428621b94409b47073c0e9851d27750a360d6828c8e43368c6d8834d1be5176e39085da94bf0b9c52f4a5985ce2962679d6dd18a92a1e67982e717cd29de0ae8184836729dc0d98a86a13f00fca97836ca13b01ac110912d044a44fa84dcbe114fb2f5c1a98bd8836706cc53b834b14f929de53b81b2937f26fc84d80bd018220e284dc8ad0176302284cd65111c34d249ed44a58a525a3a22ac4a508160dd44708454a12f1a741ba509585fa0c0c6b442e185c214ea849c155006e054a848c03d0072055a847c3532cfd271692b89c52c6940de28e8ff29fdf02a40924fdb806e01fa63bd71318ed3eb67268eac9f2b157c2b492869e773cec7ca903703e645fa7cac1f703e240d279dd179206607d48bb47538a3a5c7a256c5912b6a5af47ed875301e212b2268c6f30cee4f7c2684f2f891257e2778c353099d3bbe1b0946a9dab154c1f24ed18a460912759c3111dbd395e00f801b019532f665e80bd017e252265ec9c3017630324fac93f137602ec601493f817a02fc49f47c793ea02ec62a47419cae125473f47319d661cc486e810120411cc607d80f520191cbe173885c8d6f15b42bd82c48d67045c284469f84ee0cba337d08b211a174c83f465389764f8a2f9c3c72865127629084e6884f34641738c1485870d1c8e442bb86060a1c06d843f0e810ac6245962284eb157c7ca427185d22ec20f0c5790ad60b0a0b4c0cf1655047604d8ed081b332f4858830106062162006d6372221001e851811d000e0a5cbac82710019001e0068fef084e05a484b824903ea42ac00380d9218e429206cc11d08120364bb3400782d2425c35b8fef084e07d412481e12632180432986a5001a5d8408e805b000e0de420480e9211e09c60b590a8801b047413893f1084e05a484b82492ec200348554271a156109c0b49097211e0924bb0849d001905a621397611fde01148528069214609c40fb9095213a42ac5be932125c60ac412684e9213e423c0b48fbf267a1f1c8544271a152109c7f7811d0be60dfc85390ab0576093419e80692ec23fbc022811d1f7e4cf413887c71daa0de2138c24d2ec201a47f780450c3e09c479d866f0c0204742748b7d212a53ec13a90930d665d6a13ac24d096a4d4c18d82750a7e149c1dc8395072117ce03484272ec23fbc855824d0e5e1a7c9b184e900562df484a42bb857605acbac4427a136428c213938b0be61cc484b8fef2e86424c04b8045023a5da485590a9214a05840348fbf267a4b343e384092ecd1cc69c882770b9a17ccb7d8eef0e625d12777c1ab25c6090a398cfef012e)) (q (ReplayFast.packedGroup 6 0x4bde97b9538a9b712fca6d435786720d5ab6fd23523ba13ac91f56dd88f64ce2ae1c4372b8547be8e3908b03e647ba87cc1db0d0543c687c900b03e643c2b6ac58309064a32b50c25b24853e0623e8f80ad2f5a5c8835137a03a07c480d50db820203ec86d4ff783e644da110cff71c1a03ec110569f8a423bb2b4ec0db225159ce03d8ed0acb31484b7c562f87f65bf22fec59d0b7d0a6e2fe829aac4707dc82c55b3807e5962492c9252b662b7ab0ec3c924c524ae49582f515c957e68d685bd236113c625d84f0abeb122c2034b6b8e0658d2505c1db1ae527a65058b6a93af275c4e5849913d155f6b13957d1845579e1738b06aba7177418c55b585ce2f6a5c2cb8504c236728b3c483080d0f5e92e840487ab0f5c1ea80229dab459cb8284e689e31bdc355870309a60e140f984f0979f1b0c76a45118b661cdc1028bcf04321442abcc03903a54e3eabc82ed271d569e17582e71295093e229843b118108261fd80ce8337066c12782089cb71e7c72d805a9d4b38c4752559d881a2f92ac3c4bb037e134aabecc3b09323052a90d5e71d35499e24984911b85497e92f92672a653da617a82f31ed154461e78422aa1732f43f880c1107942fe85f897f05d224b2308c61102a154060a88159090204aa350c6a117c9016e014809701fa016a308c61125dd375e20496171bae10e444a54e186a655f47784dc1ac2e230c6e0844f1ccd4b56217929f25aa0e0aa67c4bb27ad52f6a1985771ee15226a5e94892ce63012a5ec82b106a11044175489889e11145ec5337849a4bb2085c44f02154c9e22284410fbd01ce0399337264d437eb758cf6a01f12fcb1a5001a01e03ec86f49c781f240024d5c9c7088e26aaa2fd5012e36271c05d8c10a883033c62880caa80715e42bb93ff81ca02da170c09905c127d64fa88a7018220ca9b1d3ff26c6209a9ffc0bb017a2eaa476c3c71f35236e0c584b6916722cc46d80bd0176303a459c8b30fe6030441f47c78f8e23b29e6c57922ed176e29485daa71f0bd44c25363a6c625bc05f87daa6c7030405d885e84ab095412891ca8acf15bc2b385750af647b29aed4bd26930b9c17a897ca5d7048c23b52ab86064d9a943d287175a0bac49e528785ea0b9c4b8524785ce340a389c5830e253a5e7268e9689df163c27750c7885e569a7f7c5912b693e562c196de83af16840eb416580ce574a001c16500053d3624193629e9312147ca4e23845a09ea6a5c2171a95044698981109b9b0244a674dc584ee4ffa29cc40b0a711e7e097879e96c716bc5b1477b8a3a1dea6dbc47d1e9135f60a48fda98a704fc7f74c51878e561a326c51d0c99313e145974a988f14749c94c3f84ae431a61ac59125551ac607a86b096e3170c5b84b638b0e2d8a614cda71c45306e14495f4981736dc6e684951b892f960b1951083ab00f401180cb250607541ae9382976f15b4a444b9d8192031c20c4a2f86a6110cb0e43238646538209ac135271d251eb4f8d7c90771254a0147118a3a3bb2369c2fd27bd1ae62cc83730976076c27841358e2230d435c8c1b2bf22f949758c53026a31443888c350d72306c24a859125b904d63888135077220ec35c8c1b128e30a41e28a2f059a1b4c5ce4a2f8d72306c3888c3525d6314c2c88495145e16742df846128060bec0469622945f1ae460d8711186a4bac6298495026a313c9238c46928f251c5ce92cf08fe1ae43888f4908c1251e23f86b918364bac6298711186a125414b80db0da60eec23b8fe322be16f49ae46d38d72306c06d8711186a4bac6298495176e1b4a35cc6b92d3a2f9235cc711186a1ae462889470b82170c6298c290b0e54824a3c6b918a258bcace8947145e30a49a48711186a148c03d8eed1e9a302a517c2632c5d0be617c93788d7315fcace89472c5e123420481350e2230d45f28a2f18161ae4a208c3f0a3e173c27d85c10b86311c6298c290b1e124ca8546b98afe123435c86a70712014c94346b98e2230d436193cd1e1e30fc614851f0d7128be5f2883b2b3a251cb17848d1f1e11641a3835f187e28bc32896a128be357292bc59724ad58be38881350771588e2c18489250d56760969452a8830d1c1a88f8f18154b5e06d92bc826b1c4461a93490a3a04d460d962325ae1ef434f816f2b3a20ecb6a84a90dd61ce4368944118a20b349f78b9d2c5e30a2b6ac711186a12542f18c52ab3b1c449a492d70d3e04d460d8c35128e567424a8c530bbe5af69ec82d4ab3b1c449a492d70d3e1ef40b781351836588c61a84a90dd61ce4368944118a20b345ce883b0f9e4ab460583c5206e30a296bd4532692147496b8c29296f170c24085cf0aca5bd296bc1351836588c3888c3509224b5c253534b8b823bb296bc13518360f143888c3509220bec37586e70da249949b38c5306222e74956883a826b1c449a4851d186a2f9409a8c0b0b0640dc614945309163bb49468c530926198293bc51d04ee368c3bd4135ad3a04d4628883b145e4d2c5fcc05906a2567209ad69d026a30fc9e3950e84170c441974135ad3a04d439b92d709f2311a09ac5af2d3a082c09a8bf884171b0c357834b073e0fac787813d18525c044a34135a692147434286c32d3a082c60593c7187e160409a8c530b8249dca2941358b021c4461a85d1022e251ca5b847f185211bc09a92be8417) (q (ReplayFast.packedGroup 6 0x336268dcd290922346abd1c50d0cbd31e628e97a31b892c065808c78af371624bed4e61817e215a3a0c74109263982478c2f505e623c2ba5d74b11e20bcc47950d7a1ae5e6abf2c2f716313f56afa8a7925a117ae2f58fd495d72bac17497e385ce2b32575caeb05e62e221e8c3d1083d5c46bde8adf97660ba456f4b2fae22352c5978ad0afc30bdcbefc2eb159d35c61a98d70afbb0bccadb4515850e1452bedc58b0b1a32b2becd6bf022d5f5e1738ceeafab5e8c11f57d38ad617728b0d161022d5f46bd997b4af9f0b542b057cd871a2f72be5d2eb1f155f262918ef6af8f520cbe157c5973e31be1738c6eaf872b941748bb8af830c047cb57b79e1e30aa495c92b2f6e0bdc4a448f9943a0bd447c57bf94ba0bac48442bb8b5e0aeabdec2e705e62c3abddc35d2e515ee601c803d02b15eb61ae97acaf6f0bcc49557b595c20ba45da57b385e60b9c5884dd59baa38dc22888b0af632fec09a838d1855520e1799482aa3b16d439b86c30cee547414a57af85ce294252fca5f14615eb626083652b955eae2b08ef29d433a8406556b9ad720232bd4cbc505ca2eb2bd3cd7b17893a862d68ea0af4b51d40ba817b11a55e8eac18240af430d947a8579fa0ee444407e9190954b3dac552579d85ca0bb45d9579b91a2110c455579588f6173abc8c01701015e0e35b9472aa43548473e52eb879211f497580a908ed27febb982e705e627fabb9ca1b05d227eaba9ca09144d5d2e17582f713fd5cde17a8a34ae37160c2be85c708015bae2c185c3079215f2b5cc11302215a9e9228022ab97160c92e9756ab8f4e1c09a55b5891615dc5ce8400ab6702ec0ba90e8aaab08fcabc8240a56303940655245aaaa1002729c44b1ca522462c3889091db314422b836b11d9370e2298dc2a12b4254417843f18014256218844b106139a684a8e6908a2231284ac4372d4d40b624c902c9ec71254b3148d79ec6399421f88d69ec7114421b88c09d4f3114707c2e71a8d36ee1738c4099db0bc417a8bca99d3313c8fb4c7398e60bb45c64b6f87a251f2577c07506d5222605c916490b7115c47642bb85765e44175973705773d8c15d888915de2dbc228885b08a25e0a5b7d75319d52bbead992cb0e6a49945778b6f06065d4c7538e0f206e5d125b7d5b319da33c425e85872e352bbe62e8b6f206e0ba45774b6f9906161c640889189264a92444c2bb16de0aecbca95b311124b2c39a926506065d4c7538e0f2e025d4c95595b491133d8cab082bb2f2a56cc2c6973511120c64ae3488999d63394965873f0dda05bc9228f8d092a33a4b808ce6857755847b190952f2a56cc44496ad057522262c6818905f60c0c3de8ced256233c215dd2cb0e6a4b142c6927d2bc6115cb5c8287053e36ec15d8891111220ac25e84132b950aee15d95b49b77223c15d8dbaad73216c67392b92d570a0c5d35095aac23d8cad990952d565ab621595e2ad57578c1db84632d724b2c39b86c305ce426c7878f0717b9425684a8cecab8f1ef4b9c509599ca42540c4848725961cdc35786c3076e338c1a9839f2d5a0faaad9d735273136e66058493093236e27ccc4811f314ac658195c714994a5e03d848d02a93d8e7b18cf4a3ff036c24c92b09ec74eccbca97352ac23d8c1738beb17ce47fc21595e32d562f7a8ffc3032dd53d8eba297951ec65cd46768ba719ee47fc21597732b6601ec96851ff8eaa1cfc37687350d9a16348ff8ce92ee60f248b283472e964a5a8ffd1ff2ee702e4ba592d2a3ff2c6c675933119ce30d442d4f6399ea5cd4ab08f632a360b9c5f58be7171a0c0c8ff96eba9b204d28ffc42b2bc64f9a7b1d7452ac25cd46768ce518ba2e9c67b859305ea1d544b58737212a3d8c7c382c319c5437e29491fea12b10acaf18b4099975dcc4cd42fd85fa31cc17e909519950bf686f82fd2dd6322abccc241034e55e2bcbc3c523a15c6eb8d8ba68a2b080c28a5795971a5e4e1738c5caf23546c4b5578f8b9a0912bc5c3290bbd4b462458f8b08020f34bbe5123a5a25e2c8be80fb22455e360dd81bd17c15e2e9689032af13578c1dc578783120ee28a1d143226207dc810578590b65e0e173882aaf0315b42ee577f8752173abbec12b02ad5ddebbb8a1eab67122c7c58401080e0f341e5812b2b65465e20291972be95dee1739748aef30b549a043238646151a6edcddb111e10fc6dd4d9f887e367abbbc1c1140556cead9836aae875d0c52656139e36584abbac28305ea25424cfc2f5133d568ebb395a2aee726a4218899caee35dc417a82f715a55dc649b82f312315dbe06d9156aedb26a417a8be8aed71bfcb1a5769840a1bfabb3c0c1017a20aabb1c35311095d86b70898305ea2efabadcbe305ea268abacc35313315d4e1738bdeae9f148c9464f058bba15b4782574b837e2932778c5571de1467e1de919eae930bcc58155c98a46357299fc737051e1caa2a8c353145e15442a9933f099d3d8eae48f62aa1f112ca8751d1837e4742ba3c54f2ce64c349d15745ae825ce2ba1c2e7143d5d0617482e715a55ce658182f3174d546e173951aae6f25ac17a8ba6a3ff17e48ff8542ae6b53e4b98d3e90a0d5c7e173813487b300741ec550fab92543ab5cc2e717b1375e67682e717c136ce6d996b91bb537066eb8dc0ae3714dc526570586b242bab7dd74901d1) (ReplayFast.packedGroup 6 0x211417688248217042c0b982ed05ca2e220b9c10b17160b9c62d412f89024582085c10b05f21f72085c10b05f204bc2c685b10e6a4b1417882ed2e1e1d2ca63412f85f2245c86a82f914ce042c2c685b10e7e18c42d78173025e14842c685b10e6e19dc2d782d711f2033c19182f517862efc05e805920190c8e4c390e7126904be16b88f906460bd45df80591e2a604c06d8107021240840978f1b205d0c8e4c180591e2a262406d80ed204105ce0c8858d0b621cd4962873d0bf21c0c35585af05ae23e4b418bc905060bd4a1a876910ea262c4c1840900b2150481c854707120e1c0b9811d067250aa17cca6705f21e3432783230ebb0bbc8544323ace2148492f85810b1a16c439e85f91016417419188008c9f0be4327881105e620a2327c2f90f1a299c2c085210c9e121c946888301b25362327c2f90ebe1d743fe878d025a16342d8873f0dda1cf42fc88770a8e097c13684af254a0584327478d85f2042cbfc42f9821616bc16b82f918ea46443c6827f140209ac90582ed24be16bc231874b2bd52806500878d98ea464492f878d090e299c2c08521251a59c4b7f4b5984c22d628c8cc7502164ff263acb2f0f1a299c2c0852120ba31d48c8858d0b621cf42fc963f17a9464663a810b17a131d60858a670b0214843c682f90b1a16c439b86772ab631d4873c58d0b5e02fc96c9539068e06dca134c75a0ba35e463a94d899c301ec0ef967296430994590478d85f2299c0858b2f0b5e160416b84671f7641141dc430580b241da17cc2f921aa59c4b9342f98216299cbce848b025a16342d8873d0bf2439c6708b2f0f1a1e3c2c082170a424a345ea94d92d8a0c14183830304da0be2670cb2f05ce042c533979d0b1a16c439e85f909161604290928d2c7e3382873c58114021484b1f928d14e94356085979c94cf042c2fdc5af0a15042e2fd8a6702153c5622b907694cf43542d782d71e2a0bb48c88a6705da0bc4873938f09f225129c7d7f3265b1d2c4a650e78b5e118c9f1893c9e2b16342d887370d86527c49a88292322033c5e180bd21ce3c54b6e8bc6a3231464bd54fc7a9e63f1a5e4c191126a2f244148bbf02ee4cb286ac58d0b621cfc37690d505da0bc43eb82f11eba250243ac1910b5e11949f1887523214356a4f94468bf7042c2d785fb2137121c8b045fb8bf62cba7aad44f1ee229a606480c71ea117ee08585af05ae5f642fd8a6905da515423390d494d314642c084f905ca045c8b084670b825d1c8dc8b5d188e07ac0a7834323ba41dcbcf81f30ff517ee2d7810b2fb216342d887370d8619dc16b85fb036e45842408f5508ce13e4a46909b14d21ff405f8a1c8bf714642c084f9022e458423385c12e8e46e45ae8c4703d6053c1a1814723ba41dc88891910bf645ca86ac4f9291a426e2a78b649eab54e45e4882917864c0c5e34a6583ea4812369c2f5120d042e0858a6529ce0bb4532410b94ca16bc16b86d302163d542c685b10e6e1bcc17682f11f8e4f7449b4f558b1a16c439b86f327b60d1c42d82ed032253047aa8713271d042e5978a6502160bb42c6909a82171b4c2c685b10e6e1bcc9ed834714ca0f1c42d82ed22ca2cbc05c959305ca4354a77810b105a5b34415410b8e7e18c40c0810b174d53be5ef96cd17e5435651096cd143d1b4e53286d321a9299e17887d68da729942c685b10e6a4b1453382ed2f521b4c84dc5b10e6e1bcc9ed9593301e426a533c5af05ae299ca778b2e8da760343698acf2d46286aa77c51d2f55299e53282ed091616342d8873524ca16bc16b82e5165e584cab28bad14ce20d4afb884094cf036c794871094cb29942c685b10e6e1bcca77931f288e0bd4aba4a65ad6216342d887370de6567c9ed83472392163425e8a650a6e5b3c5e04a6594ce5b34532559fab3e4c7caccd5992dca06f4568550ba81659ca65ed50b197a22c29c7c6f32dc25b349c754efa9de2f2aad1d7672b4624daac9c2c32b2548fe296923eb0272f1417a8988aacb1704388487590ea272aa63c93d126a1f5c3698932931b2634ab294c71b0d15462218550967b171c59e581182960fe406749c58b2e2712b90c4f92e414f2604c93c8834309440d054db8b2a536ac07d3db2d9a566c1a391c917d9584e7649612b01b0b94413498d931a1fac0c089dea9830bc4a608940ae1f24d44a4925f12991f763ee82f105ca1f6a3eec7dd05d62162683cd0708625c3a683c85f087e341ac05c453087622fac04c51d1de537b603c803f075d22661a8834d191a226406d8dec86df00fc1b758078eaa437c39e580586a20d3444c5803888e114c45a580186a20d3467c407780ee010aadec1b72b795ffe22384531161582622684532c115ff660682e71a21589617482f3177128065009624ade3062424396f11ab52b5eaf38ad705d22eaaaf3c2f32bcd5fee1818bacaff321fc176883caf3b4ff4aadd55b17a14ff617293fcad635e7466b82e717955abeb5796b0afef14a47f7525f8a52497abfac06b073d5fce299925eafdf03ac76483cd29095ba6b74857cafc35f84bf78910afe328a42218a22afdf0ba4499558f85ea563abf6c44308623052beec2f52fba244abf5c2f50fe1258e17a8962ab4305dc2575521986e110c6064ced99da56844c64e559caa5482bf4cc312fcf110c6035553aaa62f32bedc2e705da)))) (q (q (ReplayFast.packedGroup 6 0x2e7ca45825b287124464899495122216bc99b949ea8ab16bc2909427068e16cc39b86af02762f22a1cc24500d659a41cf53379b8a09dc0d58a0b85aa2b2a489c91314163cde17388f694170bd4489492785ea2412489d4551222085ca4a831b0b021c6451487730eea23cc50c85b70b1a1cfc37684af02e205e44898a311b8a40dc51388912b8628d451283c70b4a3cda489d48b266e50e2488c91128aa153c1dc4911a8aa224cbb8949f29825254ba58911290216dc39a92c509f22f240b782f50666244c49382fb14152446bef8910a9830bccbf0549fa8aa0ee2a40d45505ea248a9e4c22527915076a0e9770a8ab16047b485211f3e15c424e8f35288f044c1224f699ed25f82497d58b05ea0bcc197892f05f65362a21c7d5089624eeac7893a9307260c606542b986e11345f3541d88a61f56a0e82f505e61f52a0ec80d05ee1f5a6dfcbf3089a2f5a449d771089a224c49182f31281224e17b82f515b9093e1278dbf087e224a6d8c9031e1e23fa3afc75f2ffe112c6d84db5b00636d42258896a82714642844a4d94a2293452a9333888e3c3a900d2012fca2602900c2e905d624ba698cd03071a34c20dac1b50af9439613291b0836b06d492e42d190360b4285bd58326653eb68d2905703e241a2114c26504513cfe0ed884e9be734f4689842d1a4531b60d5913a98bf34dc7278d389103319462f88811be631b2686cf3f1a193a5e25f8e969e7f343c6888e4f18c128be5288a57145e293a79bc5c123d93b961438f369d2f149c1c6850e9be30e3473a49bb9be226e41e289ba9ceb4e94bb496829cc7387c92b4e4faa6256c4b4149cb897a4804bb5464f8c9e11444e54df3871a3cfa6f8c3bf077a2722662c4912cc5272e21f89ca96a32d44658859519892d462cb85991ce9206eb52881b087e2d4246ace63087e23522a2d65b0a8936ce1a5889e91b323646d94de5a16e43940034ddb9e1e37ca6bbc0f12049279e2d78c051bb522066bb8c6682eb05d4440818113cd372eae6853324021d324cacdf1112237ba440c88102ea26526d2cde51b4a0e346e547f3874614920bdc17b0fe526864cd9759134139164439763111d390e2158ee51185384e1b98df5887a48d26c5c0eb0e61360e81c8fad231533466c58e451c8531de6c18c7706065c4c6684d8b9ca2537472747418e823a5a46cc8d91c7e0d2c1a88e1291b30d341a88df482eb05dc0ba8d8a82f723640bd8880a813170cbca4fad86fa46327b7c59d2bdd3a8e21a884e9d1f5e9443d4e899ede3a2273bc58f2d1d1d063a08e8f092239da74bc7411d4539367268fad1d2e124473d4e33913a01645424e0b9c660d2c70553fd869a0d446f8488d877e575a445c88b112e124c44653e3831218a40e893690bcb17940f141d182b6057418781d10c393fc61c08ff0a71f076c3f64b6f9c2e2dbc0115307a00e07c48044b4d8b5210a2599cb33169a112441052d9803e0db2963c3ff0b9a139a950c48b091a0d9a933c71306d5497e9ac8636a433146426284e6a3d303cc8a54dc180820daa461c8c31b81474e92e90ae9bbf57242854ddd9bbe3772461d6171185469e8ee80fb22713c56a218f14a0ab415c1bd9054a323302c91e514da29a504c82681f5236145368e99623234d439e8e3921903ee422a562cac503ea5a5a562d0ff01e644ea552d27f03192a6655a8a99154a2b1278ec3a106cd399e27194089b7336e482c4dd99e3a07d46dcd1e706fa47a2605cdb91816499c6ec4ddfa902377a6d5c5291b55230e733844f086a230a733c8d9087a399a86ac35f077142a628f8ef6a14f105491c4aaf951e0e345574f159e2a48b278fc6e50d8137a602c81b29bbf377c6f44e9f897a3a7a71ad66d0a8d387e17d85e2827704ec1cf4dbd9c3e36f46d7842d1ba5387e70f94d7085e398a70fce1f1c693c5683b837d24693bc61a8967d294137766ee8de69ad30c641984d6586964b526a6d0a70a81333625d94e098eb542481e4c7386960dcc96a4c5b9ea2516c556407da89e0d7c244851f075e00e41eb95e100f93016229843b1175106683284192ead1046b9a8bea867f012c19f841128392f2622684af25424982533ca6723e92f1e2ab83e89787110c2574b6b9de24b1a592c541095e129c2a3824d02c24c1a533c1cb07ad28061618f0e9317170cb5a498985864a524c3c4bf0a6658d24c1c44717cd245eacb84bf0a662dac39e48f98a423fca44dc2e719992216aa38bc690eb1484592480bafda300421b8c048fbf12f4267960b0be11f7625e92f48f1b0d1c16945ed8bda04721c3c293263d0b4e28f942682e70c0ca6c410b82160e1c78f410b82160b4c0b9410b82160b4c2298c728ed30b946a642d385a62cba3afd7ff112510c63f184310fc9193e3f484370fc918c644d843b11090bf63f2843b0fbd0b4e17e82d30fb90bf608584532ec20b4e08585af05a60bf41c386312cee0bb417e46318b1a16cc39a92650b5e160c31882ed0c9e20dc29097d920ba20f4be088408c9f16cc39b868508564a541a395f510b63e4c8e48ec9106220cc4169309071a10348a6463185da58cc41a43878216114cab042fda90e042c22597510216114422985af0b1a160c1c385211ac24174bec85b30b1a1cd49328d6505fa3e5c6b443878216114c15d432385e604d2085c10b2b8d0be6246916082e7) (q (ReplayFast.packedGroup 6 0xd1c24e84b909821c0c39549b38b1a16c439b86c313662792381c58d0b621cf438189ed077e276c72849ed9d2a3a444c38e8c93cb376c70349b38b1a16c439b86c313661cfc37686af13b650341f58f0f01863a0c6e484a717924eac1cf49db9c6e224471649b5811a0bec6b9856126b24e140f149b185ce26c24d9ce951e1e39424d8cd2f1e1e34424d7c521098a3d4403a93929357244c4d3c8750a55244e0288913134e0b9c1798669160e110c49149a792a65f1a4d1c2e71615248e9cb8e4f12464fa4bd949238b1a16c4491873c922716bc29589531226042a4cfd73f168d254e29585af2fb22d744a9864d0215254e2c0852b0a32391c27c805112a60a0c17982e72f662c2cab88b0692a7014448ac2f3272d241629585af213501462c6852b0b0204d448289150916254c290928d0b661cf42fc805117f6260eb1f8bfe80a31634482852b122a122c2c0810b12a614849468911026a0c6c096932d0b1a16cc39f86ed0e7a1c0c35587370d5e085c61b8c571306130424e942b17ce0d1c253838917920e7c24b805900a23b1248ac135120a14ac085858d12a6244443a89150b621cdc361899f0b5e2fec5f68bf11c9e3c3c5fb83472e41267e2d887370d861abc29085af284e0d1c99b8999af6e30324c1cc57130e31224acc521284e58f41a397f52725244629081350b020624b6c940920ba244404685b305f61cd419292652f620e347cb8bfe92a704d4482858d12a65f0c72793e92f69254e09a85b30e7a5f1c491c5eb0bf258fa48ccad505d22ea248bcadb05d22eba489c27b2ef124466158b37185d241629585af2fb2042c5ae864d0b5e14ac84d93e709f214ac28c85811222391c482858d0b621cd496287370d861abc4888135068e535cbda95fd1cc62eba488c1352c721cf42f597b50e06261a138c27115b91aeea4d8ba30b624a44b1f452b8a56244435d8b5d1232244c27c9495122e23fa489c2f51225245e13b89169233244435d893a922714ac48886bb16ba5254511891912751aee48989110d7614ac27c8b5d03d652542d7892304ee0bd450588f49247244c35d97dc92370bd44af49138d7614ac50c891116ba525448c94c08d771634a4a89110a562d7435d8913122a16c439b86af2fc21dec0358919144245b450f491984ee13e448bc1eb0b5e282a48ac5af27cd244e1da852a920b5f4c27348fbac8a1dea35dc9110d76163429584f916ba07aca4a831b122616c439b873f0d5e1b0c37682f5122a23f448288fb069650341f584af094e0e7c17980c32c85245618d891505e60bd448c892312360d2cac7491584ee2b2c945914c9227111c221899e8d7714ac48886bb292a2444295858d0b621cdc17a86c309f22d740f585190b0216bca04891304ee282c47e88fb069636c2489c2f3123224841a5891a8d7713e42d7844705ea268c47d89a519961d2c48b89aa8a5714acaba89110a561aeca8b8c0c8d771634488852b0d762fec4c18be70b620d2c39b86c3197a0faa35dc52b0d760bd44a482830b1a16042d9873712561b0c290940913b60efc39584b9093a269c1a3844707c51aee2c686bb05ea14ac4958c3717f651545f346bb8b1a14aca4a831b13de27944a4890b0b66110c141873d0e6a0bcc4958703258a1aec4f681db130e50bc14e89f7077a0bec76f89d08d7725244da89e5098212744d38347290114ae488852b122624544a982f5171e04d417a95470b021484a048b95077e0e344ac86bb17352566260849d13322e324a9c9611262254cbee85810a4250244ac83bf071a26bc35d895e935f130424e895113330d1c2239640922714ac4888913122b556c5c84913922a14ac17a8b97298e2e3c22185b70e6e1abc48949158a5616bc4a9895b088616dca63948b0e6e148412d86af287114ae29582f5122224542c685b30e6e1abc4d6958b2b292456295858d0b661cdc17a83b90e7a1c0c3618581122a23f44d982f32d06246c4d885210982502424e8999135e0d1c99949158a56163417382f305ea4cb448a558f85e65204bb8532d8b662b8639b86af2b15249e17389788a5716342d9873d0bf2525418d81352b1e4cb42958e4f124e2514b1f93e91299249e09a9495063616342d9958f265a14ac72785b312220bdc2d793e715c213044938347093a2b4c1a59590924f1cfc37687370d861abc1f58139027a0e7c2578bf28a5704d439f86ed0e7a17e43b9877511e6249c17b84430a82151c257852b02f205c4976532dab1e04d42c685b30e7a17e439b86c32b26565c49c893706964cb2acbc2f705d616bca138521159d564eac781350b1a16cc39e85f90e6e1b0c1a39593126e4cb694f963f265a24f2ac9c3470b66244417b87370d861604ac98ad517ae1484223940929ad564e2d982f70e6e0bac357958b159d2b862d987370d5e2fdcac58ae0ab1f24442c685b30e6e1abc5f6893b2b17148499b557592c62e7aaadc2f512a9551e17b8accaa130b9c67c492192760bd41799409124153ce41382eb0fad253e17a82e7129d53bea068b24a9c323cca6ec2eb143524867878920a9af2fb47878bf09d2f2e7c5c78b9b026a3a5c5ca54c7afba5306adb8acc924f249c51452f185f64bc2a4fc2f5288952062db873f0dda1cf435587370d5e2f242538389073e0584028805905ea3b1299bd6a10b5e50e2489c5210b5e) (ReplayFast.packedGroup 6 0x2d429d848b0b0214ac29085cf011a0c9c2b0467185ce18c6179880e8a7716bc05a8117000e096c2c0852b0a42509c1a3963d253614ec9c9806b1c8e18c431d867105ce34546998d3f1a0a591c67b4671a98a2ffc61d8c2f2c8e2faa31dcd51026918c696587370d5e1b0c38c96c5122114ee2908581090e0624b6c92e52cf514ae2d780b5022e001c12d97c70bd65b141f9c91502690bf60c48487278102d60038051016a13047b4849d1e6a0fcc0d8c5210486130424e85ab0b024e4c08982fd03610fce7b48521016a130424e8f35048658f410a435581563b5205ac0070b5e3da413b8508800f014400384c1016a1484109823e861b122c7cf81892bc608548bc93a102a5084e2d5931509ed02d61aa8051000e02d40da84f9098216042d783f30426509c2e2832f042207941868465078e0afc5a6421380a2001c10980b487e70d540288007016a06d427c85af0b5613042c08213284e171410881e5061a11941e38f9522ca0aa40648042861b3f5406493828427130434797ad042207920dac48b0b5613042c0934103124da415282ab04220c342e281b51fda047c84940b586aa16bc0288007042613e4a1383b90b9a17142608581268206249b482a51fda02d4b3d812b16e20da623195e2842758f41aa858100a2001c2d58369042616bc94d83470b6e119cb7e87370e7e1b0c3768a792a0238340b783f309be391a1f9c4af133d0da694d8487268206249b4967b054a5bf4972950100763ba21aac00709823da429082451e6a1272186c5810d1e173a0f2c28903c9010e5b7857b0851001e2d780070086082ebec8508808716bc02180858a121484122864d2c8a4862021c051061a082c021830d031a0cd2021c043010a0c362d7850900a24f641864341878e3dcc9228ea0861b010c0c6833300a2010c28c8211000e3fcc04185af05f60d042328e0d29624804186927c86830ab4123c3c71ef1010e00385190d1e3bca018c73d0bf218ecbe340078086001c02885af07724f6408b40078b5e001c4098508800f16bc28485af0086119c5ae8213063614fc04180cf099a383448e800721ea440c8838031032e091c04a82730ce619c432393431b32071a021c5af0086426c2844085925624bcbf040438b5e504c1aa84e7098a3aa41b4835500a2139c2628213019e010c00b80850682049ca01404386aa033c27384c3098a020c021802286ab17842d7909b0a3258f4754939f1fa60d54b1e821306810da62c0940886830c6c2d7846306810d5602885af1d66045c79a877b0b5e014475981170a3216041a385eb25961cdc36189212fc10d06706891d220e405487a9103013207dc137c26f05ce14ea17ec3f30b9d051e17e8453087e267205bc63108a6367a028c52b0b5e01440a380b682bb50ecb1f41478a42122c2c097cf0b9d0146028852b0b5e051c0ae80b706aa21d4be283411d2e0b9c4408c6a8683170429085810b465c84b1e8341272601d41b4435580a2051c2d78c8900a2051c0ae90892f8a02dc290852b02160c6c09685af2cd216dc39b873d0e7e1b0c2fc86ed0d760b9c63087ab18ce1eb4a77415d82162d7432680b6828f14ac0858581090e24140c480b70a42173c04695e30ac20c9431a8629270a1cec03481d103c60d5438040b795d6014629585810b5e01440ae80b70a42051c24597d9251a1c0a488c135073e0b9c68047038e06297a0a3c147021602dc02885210b1a16bc488853f284e16cc39b86c30d5e14fc1a385af149a0b9c4ac8a208e0716342d9873d0bf21c0a488ca5f10272d7432647199baa0e7c4f247038e060b9c09a8a350e3205ca381ca5d2c7e298a31dc63b05ce0bccbd99631162518ee09a96312f690576295815d0856578c08545eda9a65eea0aec9050a56121c2c685810b621cd496280b70a42042c0c485cf011a0bec48895e3050635cc2b083250c6a18a414f83270e7601a40ae81e306ab13a431d4147934e02de4ff80518b1a14ac02880b7028e0d5438185b30e6a4b142f6470385e619a4228844d10250d5629580b712a601442c685b10e6a4b141aa85ed936a5a7a1efc48b093a29a48fa435585e6248cbe341478a56042c05b89530b5e0b549a085612d3e09ea05bc0510b1a14ac2c089130a4202dc2d98735258a26d4b6c8b42816f244c4a98051028e127426080b705ce343205bc58d0b621cdc02882831226051c24e84b90e5613042c08521135614ac39a92c5136a02dcb6c83bf132a0d547028e4f1c050d561e183c10b1a0a0c2d88735258a50d439f86ed0e7a17e439b86c30d5e19dc2d7870306aa0f7c14a81b9095e151c2a084a71e8605842f649959d02393c73f470387d60a4c16a91b4828f02dc489852100a216342d887370d5e254c0a382e7266e33e20a3c147068e26ac2c685b10e6e1b0c94e8f0f0e061d2c6fc47038b1a16c439b80b7122614843578953266d051e05b89ab0a56244c290858100a216342d88735258a26d4b6c89530b621cdc3578521028e4cdc4ca8df68bc316bc2844147868e16c439b82050d8614841f18f0f0aae051c7028e092d8a560485e414795c216c205bc52b0216244c290858100a226ac2c685b10e6a4b144da96d90e6e1b0c18d8953050604b4381928d13620d1c24e85770af215ac2629393028e053c4d780b725e21782381c58d0b621cdc10b82831366))) (q (ReplayFast.packedGroup 6 0x259a534c2bb11a9293e1798afe8577514c7b487550e7a0aec29190df26ba0ecc15d4a4daf9e1c4a517c7550e7a17e4b1f8b148a231d5439b86f305e604d425e931f2f86161c294851093930b5434f42bb899a0aea228c45110ad254e24a89c892070d4499942bb92a60aec481496d85ce25b24a9c95305770aec17a82bb05d6282c0db8a2f24e612f409a4a2f8b1a2e2215dca0b036e28bc4a7858d057528be498858d141606dc15dc5b30e6e1bcc26b834d0575287e7ed939294230d4c1f440e39e5a038a505c2792929280e274850693ef26d4a79481b90360bccb0f49f5906e0bd43f549df93be0bd461848ab9ca65b5a447c89f11560d2c44749edb00a39124f2c401248a58841ff42718cd209c2264c35f23a5079626481e486570f2cb824111811a0cac08892df0935276e13b8c7893670c6cbd2483b8b2220ea4d8c12d26c526ae09689f48a270f1c289499586fa3f324bbd3192965248649081549257556411c96d892434fe40ac490b92ee525a3b7c63b29c11cbe17588f284f309e42d780072e6118ee17a8f368aab04545dc428585060a1451b42798ede001c39782791c1e5c940df82e70c7634fc25e821f08a221c213cc72f0ede5c9413c876f12161cbc0df82e70c7621c425e92d3043e02e4998843f1a4909e6397876f2e4a2484485872f0ede09e40df82e71a2a0d4c45784d70e6e1bec2d9867d0aaa0a5454a80b900d6356a490c72f0ede244617a82e71301242e397876f000e383a397c92b0e5e248400385af1b8a242c38885690ae24c5427b8506921724443b783b50eaa1cdc3798587132a26c448549958eaa1cdc2c388af05ce28bca768d0e92d70b9c67e491192421dbc3978007122226cc52c491192421dbc1da8dc504ee001c2d790d714b24c544ca472f8e5e1dbc00389770eaa1cfc376873d0d561cdc35786f305ea0b9ca58896d122225aa485c2e7145d1cbe3aa87370de61dbc003872f12ee242c4d589b185ce06fc98f8d0093571d5439e85f9151a58fc545490b8eaa1cf42fc873705ea242c4d5963f121126ae37981bf1c96135c1a689a49217161c48594ed13dd22be37988ae92070b9c17a896c91fb06fc7a2472f8ede248428e89ab12061cbc77990371362537c5278a85022a23f2397c5870e5e542422580bf05ce54740df8a4e920726ac490876f0a3a276c779903713625efc19282f5071a240a4edd4a72a1e26d617a94b493571dbc003897785ce0bd44bb476f8ede001c6228bff135630ec42084510b6e1cdc37981352d9a2faa4d9c2771b8a26bc38849ab93661dbc0038c4517fe04d4420950f182226ac2c58c2108ae578a4d9c76f11ab23544a649b18a3a09dc6e28ef3135f4c5492f81e293574a541a68bea91ab0bac5de48bf91aa10dc22888be8edf1dbc495c0070bf51dbe490892b0eaa1cdc3798587076a04d43b789ab17da566c5eb49abad9a52e45ec476f8eaa1cdc10286f31b8a40dc100876f13562fcc5f88dbf112126aeb6697cc934f2ed41758944932b119c8a6495392720bac5d4492b9242001c3aa873d0bf2254c5fa8995125604d4b1f8c41206e1c44612838d064926560038bf50eaa1cf43558c07132a5fa4515883717c2267e1a58f0a932b24ac00387550e6e1b0c0c489951882267659b8134932b06240038bf5180e28ac13b87bd28320d9c5f08e53055a0aac41b834b00b23cec6bb83ea92a71d5439e85f91242001c4a98c4112b358fc09a49538b5e24fe13b892f86321eaa495c007292d248e17982e7163124862f5892112460bcc58282f30eaa1cdc379892b14065b34508492b85e61d5439b86f305ce06fc26b834d1605248e490892313fe1d5439b86f3264604d2488d4cf1221248e56a89fb0eaa1cf4355880d15a6114c9f84921800e5c4248ac2f312270ba45de4911889a129c1a696cd092612541cc8f89070524160df8ae4915f0d4c5b54893a08e0df48db4881889a129a409c5af16cd1eae16a832e8ebf4ff470546738b5e141a109c91d05ee241a028c1c1141d001e0da84c10ce6148427c800700a2084c13e823e8e770b9c68347198b02170c1e48f9318365eb2381c5c12d3d1c061ae836528b636147a896ea836b01440da86bb8b4e1772359c0e522ed19ce0038b2e836b06d42d786b28c330b945e0453bac3e0bd43274341868210fc21d88968683370c462430d87d63c3c49f820b93ea1f9a0dac007292906c69908bd4810b15dc534916480db15dc2b893cc800f01449ec8007085601442d7808500da045caf181b50a42509cb1b836506ba06c41169729003a19ca0dac007085601b42d781172bc6014410896930916585c7218f7306ca0d7406397291ea214ea036c08500da16bc13b8521284e3cd402881b1000e0214036827704b61d7c45796651b69051e1b2835d18b501b600388930d76021413d80510906020c003842b0b0214641a08147166a02dc03686190b9d02162d78701010a045c0da83b90a4208fc1ef8581061906d62458007085601442d781b52c2e390c7b9836506ba031c3478c5a836b06d410540858b5e1c0c2908245010a3cd4b904703a83a001a380c0070b5e1c043818521048a16bc4098f35284d1c0e00385af0d761c06b5696368d77510c003c05127b2001a339c9af004614ee0f28508836306c4284452b8916005c064977c816b5e44aac4007800e) (q (ReplayFast.packedGroup 6 0x200a754c5910a52580a65cc09719713a8692090a722a52d362c084e70b8a15f20efd48f2f72077c5a681d283bf077c0e74e9789c60d9a667c3d301cd266e3618cce910f221c49b976717b1221ead1899b0176221a5a5cb4b22991d2624a87491fdd3a5619d8397251e51240384e8d852e036c07685bd22b13a26219842d106911b61e2846c957f0064a92400d88ce003250acabf14290736bdc81cc96eb032492e4abf957e5534af98ae6957f2afcaa68b749d0f0c640464e83aabe04d273fc5810b8257fa731c5bf0b3a141272ac19121d1394e0db827899cf0c0c92b439d8ab20e725edcbdb05ce339a3fec7fd1ca5393e727818a9ca736445378265164d394621e96c29c9f122c1e683c92ef939161a0885b1b69390e2d987550b12378271bc1171ed138b60e581c90045383617b880c9c172e5c5c88b93095a20923fdc7fb05ce1fe2704d6db1465381e842840d204d380ebeb8be283e3012c0348fbe83bb09240f881dc9bcb27a40c08ddb927e5b945e581bb164d26cea3a89b302ee36226ead20f23c607d483f4dc988a216ac45f4a73808200ec9c948bf9baa14746e483b30916160c45f85b70e6e1bcc5398347230e1012539c4d727b606dc09a827905da06fc53948bfaaca1474245858308565accafa8f730ae60d1cb6c8e692b5e22fa6eac3b3099a073c13c8b2e9b9311442d784cd07663724064827903a62e74af44dc985b2122c2c191989b872d1cbbb4dbfa0ea36c683c846b205d21fe43f8e551cdd10de21b956892cb0bd44b24d9f86a6386a256c42d092a0ef42564d678b02359a6bfcc7105ce2e826bac0ab25053546312869b082a56fca3043d987b2069a43fce551d11207e43f881f10212d2e6a88b4b1aea07c47d6840f203935d6825840f20352d2e8d281f703ea44aa558c101219203ec86c49c7956242b44e386b101fe40624e3d0ad138e401240fc26b04c2207a58fcb4b04d6099458f4b4b969609846ba487f84ca098443f4d519aa2103c8978ff7203d2d669e59618964303acb378017003e0daa553d10320c203cc8a04a6b9642281c5358267154d2c865ac8b211afd36669c787d89aef4454800810101ea408a6b9c01725b12a8652080db1541359e28f926c9aa33eb48d74b5984d62d62699ca3901b629aa686c5a10b7d26a68668ffb06fa432a44acd6713522254ad98be8918b01140259072912f225c47383731189224e44991b480ef032403b41b5a89e06d2682c48108ed2bfe2b68afe96e70bd44a94a0d997a517c29689be900f162cab547fd8ffa09845b947fd941a099c55e47f7900e1fdc13387fc99d3148c03d848d044d332e6f28ff1217132260c6833092a7124c4a946b38b5a516c3598022962f07a458b43658a42072c1b2942698f3148426281c909cd31862bb94d324b9312624992c3257d306e2e1847f2b912f867c692c1257d2c5e2d68b16979310d47d44bc58afe2f121efc35f07bd11b6248846c978b1704822471385161c4a5e0c457176b0f1c9d643718b420dc25c4c5912b9a1d44ad44b818792170c2c195df2c012dc62498b6c96df12545b6c4a71f4e541a5b5c52d254d2d9ebd0808496af13640424b4da74259ea530c1e907b251ca1adc35b06c6516a486c90d05d629825a3c1bf037a2b4a404c1bf10110b0e1618e1a96870dcc278d4a109e21b1a509c26b04c22b92482cb43120a284a5a1c1bd038228c2504d753141206f456d4b3d96fa47da58cc4f3242d29362d0857f2f060b023e9c7d305ea1fe2496ca4d0fee06fc4064821925a02ec4104b1785163a1a583c45d259d2bfe2bb857b19d12be61a88bec91c31124a0645d78a5223842eb4947869a251ca67436b9d7e0dac201497fab4e2eec17a897e95c32b8457382e917752b861798b1686c358c4b2a94da80ef0d8403b4a4d83825a22517c43f178924fe2669598902753fc09a471387a64ffa295c0750a55144603d818c88a305cc08543f3afb6554a0d2c4672c6e3ee20b9c2bb0b5e133449f881302e6142c03d82770ef640dc9d181a50a56074a146c4d1037e4dba0b9c813127e29340b987130ac20ca40464173857629340c48ae108a21cdc3798173068e4f6c1f94173927e0aec526818915c2114439a92650e6e204c146944d02e50a3652682bb029224fc24683af10260aec49f848d15c229340c484510e6e1cd49328173078e0ffc06385830b8a2c1c7b78b9d051a558a0b9c6f310362be42f5931f0a2228bc57f81732fc52c2e1d183a5167a5b6257fd4b30a225aea526c813127e16bc5268afe95f304d41798b6d16262d5c57c92ab17012bfe5708aff07e50a36146857c960f16bc2668500960b09ec19a481390262b8615d893f091a2b8413a85dc95c324fc2d784cd0a36142a409c319102616bc2668ae088a31d542db85b30b1a1142570c2d50d3e142a409cae107e6204c58285eb2f8e1444517817315d52c165708813127e146c15d8ae1091a16bc16a84671f763ce257fc5eb166e5f1a4cac9951fad2b8656a83b7127d008601094e895bb1334285493f927e2b5626685fa83bf2d3c0ef4a8da77251ec0a942fd836e54e205ac2fd016a04aa49fc5af099a5cc42d784cd127e2a2e0e7827888a3114465f4667a5961cd493285871f2e47f4b62419b8cce066a534c91111a90aee53482bb099a5cd44884a69899a5cd4534496785ea) (ReplayFast.packedGroup 6 0x468c06a91cf15965b2a06fc54f1595034e04d8620819b47640a291d7019a477408084a301aa0dec06983db01be44e4a6a86d51aa2477a06fc10101a6051442d90ce81a7037c09890c302b6034c89c415b819a47740a291d706f6103c5ed80cd01ae1082098c1310202051403583b7090a03348ee91d706f6035482883af0122147c790973509d2102a098c0cd23ba037c06a8fdb0261051606691dd01be03548ec96450263430c8ed9051042209ca066c14523ae037cb2290c307f600fc08091df096a460425880d5297603348b5958523b604c423587e6828b040425a918123be414404b91d901aa0df4016805d0c021a6c6a88ecb2272102486740df82ca475c06f90c3029246040a2916b02b6040409684a301aa41440168097030a1904118c605271a01720b2c0df218605248c0814522d6056c01b812d020241448ec84a301aa3df47bf8097030a1904321860502ca468caa5975f06fe473c8ee8ee11df50596555972d0462473c0b291ca81bf0d5c8c0905101be475c0808f7d1efe0dd48ee83fb1df60e8c26f836686eb04b406a91d906fe373430391df0c86185a1abd051025a040409f916b06ae44e4867840901aa12d48ee91db04e647621abc0d502c612d48ef91dd2b3a189c98b950d08d6476a10ed1e1049a473a06fc0df0122414206fc10101be477410e9139068e04b425180d520a212d48c08a770d32190210ec0df23ba040409684a301aa477c82884b5230205840c286410c0a3a546e640df825a47641bd8675006603548288dcd01223b6a069c0a701a5004634d862506ea004406f41018c26040429c863f23021184204835723ae414401691d9043a180434d8eca843b03547bf821c8c7f18fc08080ce8c7f05bc31f8f7f20a2025c34b916b0d42053c44586010d2a1d4c1dc91df23b647641ca8e848ea71d4c6ae488b86ae475c828802d01aa184c02e46a186ae475c828802d025a0354861867500e2183c34cc605271a373234bc35723ae4144016812d01aa0514861867500e2183c30286131b9919d61cb91da8c7f14e408084668c270d5c9c64539a3ba0404b1b92e123ba0404454435786ae0404b7e4357a3b2040406a80a701524a6c89c916b06ae10245f281a90a724774828860701aa0dfc6e683a5218514e61ab81011ae6119c7be8f7f0b3e144e26c80aa86af0404053913923b20d5c23091dc881737748f04357881e0d5c5ed410181aa04048eb91df1b6e102c9c68513181653e423245138e96222a205d1df23b247741bd840b0a262f6a22ad615116d0cde06a88b923bd040608083fd1da9040608091d884e70dfc1034101a3b609cc8c0810123ba0f6c19b835786fe414219bc33d01aa11548ef427382023dfc13983a31ded0b261bf840f040f081c6e64273a3ba03548eb90af1f260f1c62990cf23be45ac89c840d0d4214e2080c39507b603547bf83fb20a2475c016810123b24e341ab86990c1208766e6805d2186026477c91ce8203475c8289181271a0402108c40b23bd040604b802d01aa0174301869706ae476206ac0d52302414410891dd234e040487d90cf25fe16b410e818f259e42acb1b421d81aa46041089051234e477408090fb219e4bfc2d680a7288242ac0968eff23be45ac16490c3004e0244b7e8336842303548c084b5031a03548c084b50592430c828802701223dfc096821d07720e5424691d923b601c419e860b0d2a0e449bf821107be377a10ec12d0592430c8288027012203548c0853f0a9e47848e7824d043a01bc309867504e60c6c9a9421d842e087411291cb0c7e468a2b7c4670916465a056c0cf019602b41ff42c98ade0ea406a918105920534774456f8ade03548c082c9029a3b567be8f7f0c1b366c1dc456f81aa4604164814921f612d48ee810120a10b2606a918120a2063425a91dd234e040487d80372769040e053962e81ab414406a816f0206477416480fd21f644fc0538f7d1efe03a420d841d0ade430c01b947d1ea259e4a9385068adf45ac8ef80970262009c053962f066f0cdc8eb40d582de040c8ee80fd21f644fc053809701aa430cbaa801308124764053802723b658bc74a91d726a20e5c30642c982de040c8ee80fd21f644fc05382c9218615bc8b592ef1e265c04009456f812e04c4086856e9d2b029cb17938c8adf3b7c8b5802723be0cde74a91da859305bc08191dd23be058407e90fb012e011401b85790ade44fc0538f7d1efe3b54b7d82b7059210248ea80d501a20cdc8ec916b07f601949c68375267a3efc12c91e09dd33df47bf85ce9dbf58bc8eb4ed5a302414489f80fd25fe43ea762c5812bfd3a3e2de9214936716742d484628d6b23fc51180bb0ffd0cee4d98e8e8593516c164419b9ace021e2e380870336138c1188f10833715d42b885690ae614845a683a5288d021e2b8911b07be14840438243074a3f92043c5c709c63c4427183df072a085c9a3808d0c92537c04383250cc23bf419d928f011618dc35a850d033535260e8862885f31234b6482f887bf0f7c27191c8989713fc08b43df891a01ec1ef85210b02173c2b985690ae215d49ca93a1169a0074b7e815695672acc6a444ab82ee12aa5e3c4d50d922f1a55ec189090e1decbdc927695670b9c62546e795662a8c7628abd15662a8c76a86e724ca5fdc55d4ed5956656945514ec58872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f64420462da8963eaca0d41838afe163cb028b6b1cee1c7439286f30d5e1bb4a6788370a42060c414862d28125c2c22d95e329e518b62908835092620cc43a8ff30fae20bca44822c8c4f20ac312c6270e7a17e431285408c4f201c418874b0eaa2102312c1350a4e58fc41c93e9108117ce0c4899c887720ac215843b115617cc418462187be599c406461783564b8c11f4613a9ca04d2306c533130e1d44a9946098ada15ec1e68b3c8c0f0aa40754605910e26fc1b988a48c0306ec8db45f785ea26922f6cf0d14ed15561b98dd9210914f604396b48a7334c46a74535a0be47cc0fb91a88a5f389c8dd44efa41a46f40fb907a89432994837443195662aa41b98a8088172a6453f43938b024b321c7d5cd0ea213ba1bbcaf7143227f40e08a4286eb56e45608b7703763112062c92d01890cae19596a6857b0af4a394357a122368a19bcca1193e2dbc64b42ff817a02ec5c842c997262e8c24c8b9484e72e7c0ed8a3084bb0b540c9410d84ba043410e8c2b0bf61604b12935d15ca39fc29097b120ba30dca9085b70e6e1a1492d874b18390976be18c570eaa1cdc36185fb021a303410e8be7088e26641a58bfb07be4d7210ec5fb0b02087461b9625281214845724231ac9e2a1a116c34b027704ec257421d821a30342fd97c70a4216049ae8481251a315c7b197011839082e23f851f0b863e12086c20b021a0ee2106d295026904360868be708a620f2086c10d1b6e30aa086c20b021a315c2c3820d18825e7413c95bd026908361058007021a315c965873d0cb64d7410e8bd1165a07241068c1d10b6115c26e85ec843b082c00387a10f465f0c0c48483063606dc10b96b51462014c0fd81ff0c523524124809b26390436105810d12921d2c60e83c5043a1b6c39c85b6843b2fec09a855524d50436bce810d188208469ec8172821b120cbce818926961d2c60e83c50b82082c5fd96b5026a16dc39b868524d604349e2420ba6ba08441058c5684234d742c185c1208a5f0a106c73524ca40b45dc420b8eaa1cdc3798587026a082c620931f13122412105c3df2f8d081e294960c83e3076c0d4c1ed0021064e0ed8010830b4f64a43418385fe209a0b5c80d05d2209a0b2d0f7220207cc80b41638a9635720add2672b9d051683d81f5241904c6901907a822b3c6cb37847681ab28940de8ad8819b5b1c50240c5903a20dc0dd880281235e0404840a1a262411c07b917a8123123423a408fa1e644140fb900c81135d5c00240318b1200c42d9406185ce31aa02ec52d0a522b0a02dc96d127100467be8f7f20a201749c681451efe3df402d91810022414402e938d23b20dfc8ee84b500c2430c09683b90a92153c7768e970261018625a814d074a183202ec0cd21f600a4008812d00ba476c8ec833d0096016c8c0806901aa3df47bf820726a2425c86186a50bee0504304916b00c25c5405080990bd203148e781b90686468c01c8ee08023004402d9181011212d425991df011e476c06690fb01aa03b478d8f731e0e45ac235820a811f016c8c08089096a00447be8f7f011e016c8c0808903164f6406684b51a1a12cc87d95231ee65c5c2d6945f11660bec1da926909ee2832044c05b031a460202ec05b230201740c6808900ba10240088f7d1efe03b4047caff019a52148ee805b230243ec06a818b01da004c967916b285222cc2188da9022a341a044c05d00b651448c0405d8812016c8c08011011203a400980b301da12d402d918100ba063a044d1dd081200440668f7d1efe03b457f8d0d2d6630a202ed3d91a0a0cda008c05d019a43ec8288029002244e404f91db23b20cf4025806901aa47848ef816b28c23964313862d03263e0c352839106f24dfc29a8f57013202448e790c3045a083a02ed2212271004606690fb2272027c8ec80d50022475c9c6815b23bd004689c839523b20044861905123b6035402e82c923b9017604880cd21f6027c8ed805b230201a406a84b5077248848ef816b011e3d5a008d139072a476402d9181019a43ec06a8f7d1efe59140a0814d22d6058c04491cf20a200a404c801123ba12d4306401186fe103c02e80110c010226b22803b1dc20d0a02dc089019a43ec02d91d7006a476c8ef816100d203540b29051008a08c47df4089a0a2016c9c6805b23ae476406a80891e4247842978a87011f153c10e405ba3be058406690fb01aa08440479139030a201499781a90c82181c0f8808903060c6c828820d00b507c68ef808f2272061406690fb013e476c0b0806901aa05947ab4185882a4762047c08f22d6061423492ee830b0614828808f22d6025c022821123b6477c0b0816f00d203548ec81f106e6097465c93af26f2128c24a8f830dc20e3c1ca83b90a7e14f48f041f1811e45ac0b7825d23b60cf48288097008a477c0b0806903e24ebc30f933d1f061b8c1bc8393094214cc8f0425d815e03348f0824d04a6473c8e5854f0246388c308408fa0a2025c06690fb008a08448ed91df02c201a406a846b1cb61e7c31c808f024218f40c1831b041b09749c591ce830b084482891db23be058406690fb01aa0114014809700ba1804303869b0d2a0834321818523c2476419e935106ee124429a83928423033487d812d026e59148614165812e41420add461082a18b43528eca828b0e84a1b4131a0a2) (ReplayFast.packedGroup 6 0x168416693d91a7e14b432e825b065e022c823900d09b635d232ec86519d6016433481ff0cba1c9cb0246698fca2ec441381b70cd20e141ef800709fe34f23f2cbb1104e06dc1c28d3b0fca34dc52b81bb161a13ec1ef80071a791f965d8882714ae1444ba683850b0233ac0dd8b0d0a420f7c67f834b05da33547238d270fca34fcb02829313361c723f2d3d90fc919a671c8b0c8a2319a469e85110b6e52c439e85f9091619a41c2858104e24584a0a8d3b106234fa334c66909fe0e12334c3851a762c8c66a8803259e19a45d84803964633544328ceb14ae016422c8d19103a34dc4018373059a41ca40ec4fb070920162de90628a2310ac2888d3d100a4b3c41248058a2234f41c28bb109fe34ec334c86514ae13ec24e8d368a2333ac2298864870b21942888d3d19d6114c69a8385176216dc39b86f30d8620142448a57037e135c96994af068e02e48cb4511870a2ec469a8ceb104a144469d88651f922ec44158bb10afe19a437c86c9100a1224ba78d391a7e201e16194b0900b5d341a888e08cd34c7c69c4511976234d452b84fd037e219469b80590a221bcc17984d12b0e2c3405f8347100a5d32288cd351762295c0df865703fe096c69a880717620b34334851b283214449884805817202eca35927b12e90e1652b8bb1070a20bc69f882d1a7a33ac69a8cff069a06fc7a2871d1062201469d4385905e34fc4168d3d19d634d467f834d1762295c0df84d70df21bcc356871d106234ec27e8d37103a4b3c166842b10ca4f8402c974d070a06bc1b98d18906358fc69c482f976220bc9ec881c905f52c46758d3519fe0d345d88c6714ae06fc26b82710df619f4a9c8865017e5d34ab283b8905b33ac67f8bb11a6a0d34b0485b70e6e1bcc41584d68fcb219424ecc6709d2127462f8d3c893b127463381db0b2e13a4b798d1901b60a8434094112e9a200c675449d98ce0bcc58681db0b2e5bcc67580590fca5d3405f8449285a06dc24e882d097e34e224ec2f3161a14841a3834b093a33fc95494b0905b503436494af0aba21d41df8d268fcb11641e387e49007219469b8c671a32200c1b9843d1d19201e52b84511a7a201640384fd1a6d200e4328803100920ae0df8a56905302fc97b940c904f532c5d8453d891214f2412cbb1103b0bb466a480d837e1bcc7e1480799d6319c0ed8bb12de606fc8e883bb10ca0164a1681fb017202fc05d86572e9a25d48518f44900b177c68c8c6701b634fc68c8db71a4e12640769150900753e418c47f99d924ad23f2d4330faf13fc1dc47a3ad1a150a3d0c02f006a3ff215dc8b305764faa3cfcfc712691d760c48f688e9314a43a44753abaa595a3a8cf71000d1ce636a87e48dc30bcc0b546d585ea05aa354c63102d51a86176816a8d3323ac29388e68d2f0b9c0b5464191a222ecad288e28c4f394c98f4625aba6178a2c8c67102d510eebc5928482d7105c41b816b04bb097441b84178c8208b212ec22d082e20f427c883909fe20fc003948727b2523412e4417a90e189c41f84fb045a4f643fc8839104a04d429384bf1a9909763fc825d104908b6116883d082e189c41f4417882e549c0c14417826a08b441e8841106216440c196a91b6e5c2a0c1c183106e21044178417105a0d4c11686971079060e20b822d077210ec34c8417105a08b441e882b1082060c73b875d0faa0bec414862184f64da221dc83f105608b4312883c882f210421d8621107e425431c883708c6147c2c08417090a50f2310c43b106220bc41596d30c4220dc1a886a12d6e1be2350c82b0c4220dc41793dd0269188621d882f108220acb698831045a20f427d88390a5a0dcc31085bd24a91886415883110720dcc420822d107a14b491c443b88761884116883d10825224350883709f620e4296830b1acd1a8621d862129124d6c415882f06a2521c1668825026a21042c9822d107a175c18188268c4310ec4178841045a20f40b588371056188441a848508b61fe409a86512ca657244064621845a20f442096850a5204d20b5d4f307be05aa21dc83f0c7220dc116883d08761fe431094f2845b0ecc354882f108220b436a84ff106e1a8441c822d106220aca5094d1299d1b5636a94f28d530ecc354882c8dab20fc08b8639106d1aa635483951056210436a88370dc2312c39c46e18dc258a239cc82b072a1b5441b873909fe20fa39cc58726f61f5c70684a7092640dc41946e1876620ac370883f09fa20e427f882d2a4e08b2370c44d0d530ed441a44178d5220bc4188e890ba2517441a882b218e1cfc20b92cb107d105e27e841710711aa641788311d1216442e8945d106a20f4354883710564b745b68699107d1aa62e8945d105e20d478b882a8ceb20d44168639107e17441a686d5107a549c418945d2c5219d43a484a71c6a096437486eb063a1bcc35786a909ae0e7c9e483888dab20b431c883f099a1a8441c89472a4e20c2350c8370c7213f441f422d906e20ac4178353299e1be435f86c90dda1a8441a9489045a3c3c3eb970110651a8641b8639107e20aca6786f1258a116c3fc980d10524b3c4128ce7104d1a6e29f83b88d3313ec41c46979c3604d233ac8312c5220ea320c63929f220fa31cd48708a204d425e8639107a4f6442094c9036e0ecc13c463988a218e431fc15d026918f60b994868c73)) (q (ReplayFast.packedGroup 6 0xa760c2892d011624d4438849509262184431859f079e107a0fcc1850d422164967892d011624d443881f9092a124c43088630b3e544436a8f1b1f321f6a0fcc1f910be24b44a4808a83f305ac0c281f9068e0a7442e8489215e15ccae48630853b22ac0fcc93510e224b404581f910c6124c0c286a110b24b3c42180a510da426443541f982d624b4045893510e20614179880f1836217443587092f95029649a8871030a13f4434858f02d61d6c27f88672f0a1fec0df86a110b24b3c421828303b6474440686570d021bfc0fc81fb053a0a8435c824b00ae0c1c0528f56925b521c0c2896d0856117422d885f2f0a21841de816b13ee0bcc407886b2bae219c1da83df10da21741a5892c815b0d7c03e94bd007a02b24b6d5e313ed252678b9784928313f4436493989f6061249ad4f9030924b694e86c1125a49942e085c310e23aa443148ab869a5e12437d31f076e394a0c2c86b10de06144558870830b1d2c0c2463d84d6151a0c2c16b0b820614433863d125b0bcc4da882d101d18f6437808b030a219c430816b214218f442f82f50fb61cdc3618e7f10ba593cbc2463d830a219c0b585c105e626d4b4f880e830b21bc0c2863c91d72174384c8ab10de05ac384886d0a5258fc7a3871d0e36218c37992650d523fbc43a886110ce12f426788af068e3e3c42f470982d622ac43782f3101e14749f7886309260e3438484fd10d122ae45586f30b0e23ac98f81b70b2227dc4c48279290d23ae49689f70b5e23ac2e88116925b05ac482c2e710cd23ae0b5815d05ce21b2455c5872a2502b60568406911b22342bf84852e9e1214a4385231aba3a1c452c2cd0ac12236173880e91170bb47e3486585ea1f8a420c16b037e1fea41fd4bd000d20f613596648d6b1ad405e80bf11e520d69f5834d06a227b44d680bb17d920c627b8525262a079c97197188a2700fc72b80cb0a2609a2417c5731e9a3f6cb5c482d890e5ad2413ca1d145a0b341b98e8d1431207e2c6964881a7057c06944ab817a12aa21bc58b086d1e861a58f6a80db15ac036402980521e82303c0b10c0d2076bcd8b508b53043462a40438b52010a405d3e32681158e227899e80db158c03648078082399a401cc7914cd200616681ae8c97162434d456f8ade13fc325458985ce022a2b7c5af04ee1a6c16a869f09f20bec0f681a90ac25ad42c48dd1156a234c2298acb16ca138c23383f90ade527a2c4c5891e7e20022c4c58909f2200c5208a7b08a616c439a92c505ea5924a228aa10e96312a401c5af1596076c2718c8308a601645b2846707f215bc80680bb12b51a6eaa885d7186e165c61c8a2907c22e5c0b982d5186213e40f88c3287c3165c61c955107c21a6c40f8c308d370f8461995510d364f6461d86cf8a6604d234dc2712aa2175c61b88350b2e30e41f08c330b122f7c22985b10e6e08142c0851d0d364f6461d811724d20bec55287bc8d3709c42e18087026a308c5f984bf261d0f862eb8c3709f2165c61c95510bae30dc9ec8c3b0eaa1cdc3798587145209c413b8c31103a04d498f8bdf036e566c3bd8dc507c226bca2c4597906a1a6c13895510bae30dc36792cf0b2e07bea4681ef1b89165eaa8869b17be28a402c86cf259e30cc5cb81db03521ca42cb8c3b20a60c0c0454729865207b481a905901fe03e480493b920391b3e2eb8c3717be10ac34d8c3304e2554451480590d9e30c425d958917e615fc28e85bd2832158439485ce8d9f175c27f8c368d37175c27e8c368b2f1d2c2eb8c372aa213f46198a2917be4f645cb84ff1862165c2e08c15106220bc7978bf28baf04d4aa885d727b230ec294869b186212f4367880317e51b3eaa882710bae4f6461d869b100e30c234dc53f104e09c22ebc69b18722e5ca9887370e7a1b0c2fc8bdf10165d342eb8bf32c7e0d2c61d874b0d9d175e13885d7105a30c2405c5d7186209c434d8c39172e54c439e85f90a4258fc61d934b29611b3eba68c1510164a7234dc69b0d9e5d342eb8c31172e09c460d8c2314520efc27d8c33097e149c2cb8ee5011520e61d095c88d9f09c42eb8c310a421b3c5f980871ded1b3e13885d7186214847f98c23071a175c6188b9709f630cc73a8a288baf2e5c29f955102e630e42bf85d7182a166436783b904e21224ba78c3b01160c0c6d546cf982a20e45f98c152e9a09c460d8c2302d63a2441e86cf186a30ec5e294ac907b5d3413886c3106e4d944a04839ae9a12f474493ba8baf55440b98c39172e14fc1dc857f04e2306c611883909125d3cb038c3b01160d1c18185930bad20e65ef974d2912223241bc6c3140120ce172808a90635d341a88c1529fa2d0a417c4bb27ae1be4356834d06e62c740b5482d87be52b2415c2eb0115209e04594ab104b0f7c1dc481fa7b230ccb1c873d0bf2022ca5595ad036e16bc40e881f00f6542c3bd8c36903f13344f4481d98724f6461d87550e6e1bcc5f98c3917be0d3472984d690074f945ef47f783ea00423f2c58128291c9e2db974529ea2b5a334cb8515911976132826714e914462b78190893b207c3fb4385837e135c99a829481171444ba6838519d6022c69e8b410b6e1cdc3618bb105ea25d413883df19fe0d2c470886481170e1427f838509f62c8c66a8bb11a6e34ec52b86690a225d341c2858119d6219402c80bf093a) (q (ReplayFast.packedGroup 6 0x17f49428f4d25c23e2c3a096b30c5a0cdc40d80bb05d621a240dc9e113b21fb41e282a08c5b03042df80b90ada17f49708c190c5a3874b5987ff85ea273a316d2e10bfa030460c80bf1179030619b85fd25c24b3c060862d0ffe206c27f83370b7e02e42b685fd25c24b3c75f840328fe03ac0f680110e62076c3fd481ba5c217f405c85bf0ada4b3c19b80c10c5a1ffc7a68ebf07711ffe0f88a908c5b18b419b85bf017215b42fe92e1259e1ffc7a68ebf080607b400881db1036208c27f947f1b161fea411ca5f10560c1cba1481b866e4b3c2fe81ed0022076c94297370c591ffe31680c1066e4b3c2fe81ed0022076c3e9c2f5144518b62fe92cf03da18b43ff80c1066e16fc05c856d0bfa4b84967801103b623fc7a68f8b288a5c0c91e84390fa51ffe06083370b7e02e42b685fd259e578cb59974d092a07b400881db0ffe1b3e21c923c8c5b030419b85bf017215b4942862d2d6619d454e462d866e17f494292cf03e2243a060c62d01824a1419b8a350ceb076c0ebc5fd259e06a2060c3370b7e0304316867503ae064a33ad5e311e602f43fd462d866e17f496780bf03e21fea278c0bd02d5030619b92e10cea030451284f109fe2f6c60b8351182e1b3c31644f18cea03049708c1d0b2e0f6c94294c316da589c278870395b20ba45d644f198360ee2060c0bf018219d41ed92e111520cdc970870309e2273427f923f13a113c619b928525c222ec2788c4b11811c0e2fe92cf0ff6076c0df8011291a46e233ac675017e0f6c970978511521a0e1b992348ceb165c216c42d0c63125491e44f18ff6076c341830301490cde96783370cea13c406080bf0fb113c619b86310cea4b3caad43378c6213c441f85fd25c24b3caf18703192e5d344248439066d1c0eaf184f10e0619d441f92e1259e02fc4258823109d1c0e31886750bfa4b3c64f80bf10a518c633a80b90b7e15b42fe92cf2d66246c2df856d01724b3c7c58f4d2d6619d4278883f0b0a4b8431889630dc314b45b992a68ceb13c441f85bf017216142b685fd250a4b849678b9b173e14b433a8f4d1f1655f495346758e06206a278c83f0b7e02e42c285fd25c24b3c27f86e117262e6c50c8b8d17320dcc33a84f1172119d627f85bf0ada4b849678f4d1d7e100c33a947f1b151b8627f80b90b7e15b42fe92e1259e1b847a68ebf080651fc2c480eb0e62214c42588512f0a251c42346e18b7e15a496786e110aa5a64aad485589fe4b3c3708c9d18fe17f464f92e1192e32344a3974d2bc61c0c4aa46e189fe16fc2c285690bfa4b8496780bf0dc20d9c42584ff107e4b3cbc980c110aa257464995e30f4232ea42ac42f06a248b2370c0c12d3223d44af89570dc225441b984f1885e0d44278483fa50a4b3c5d18967250a16fc05c92cf174615b4b598e611949208e05f92cf10aa12542168b6c903716fc2b485fd250a4b849678b9312622e8c5cd95e30b2e1f7c5cf852d1c151f7e27f9699171a2e644a38b8e8e074b3c17f86d48dc32e64060895c8c9f447492780c106a20d2c3f59045113d14eea46850504ee3764272d02921161054842443f8ca2085c2bf8395183622e41ec908b00464b9c01c90d2882f1b8440b435d887220ea1a0cb3b02690c760dd8b5285a3147413b9419262235f4127c5611ded02deb0b80b710be0d040ae824e816f02dc6d3842b05a2279cb6a84830b8220fcb5a84e51f36459c1e6803d0196578c59742d18b5e5abcb0f82f305ea0b44381864e816f217c05b82ed05ca105c21f8bac816f369c05b853b2c2e0c742c592871b4e585c29d80b7063a162c21595e32f4d0c762e097c9090612f421585b324e61cdc39a81b70de61f7c505828f2bc628bc20b40b78a76085c6d39617090602dc25e8451052e0d74215881b0b0e1d5429496652c1e1cdc39a92690de608143ef816d063a068485e481ba6ee10fc2c58639119e16cc93983c5267d14ee29d80b71036086c1a0481b86ba02dc29d881b15b210fc40c96d11045206e1798b348a771334b9a40b7897a369c21580b711ae14ec2458dc9103655947348b630eaa532439b87350de61f7c147961e903702dc40d453b8a7602de25e85af1b4e10ac24180b727ee16cc93987370e6a1bcc3ef828f0b5102de22886bb016e4a542c38340816f0edc42e834d016d0d766d3885f085616bc7c58f93068e4cec05488c310ba3c1422983410b0e4a54602883f06ba38b43708b3490bf602c42ed785087e2f6a127c3b5049d216624889dc908721e413588de901b2034a07906a901b436c56247db901a2ac43ed80f5226d203e8a280f320d52036878930703ee07d487747db9562503a384c1f7236d1aa66618373195d1a86893903b01e643aa318c82b12b50c1e21a8b6e854310e459f429da63e04d20fcce311d3902964fb80a5030a21ac4a086a903f2219c496808b126a21c416188ea83f324e4052c9f710d20a8449a88710b1e0294215892d011607e44318493280107e614e885d10d207e4436851b27de0612150c93510e221a4299886a853b21a40fc886d125a022c0c2978509fe219c4a38861014a061422c885f125a022c49a88712f0a5b8c14e41f9925a022c49a887103f212542498861053b218cb8089f683f324d48768870814b24d44388185014a21b43508859259e210c2c981f910ce0a7427d8b6b10d1) (ReplayFast.packedGroup 6 0x4b3c0be8b9317462e340f88b89026907c605492e1259e2e4c9428ba300c22e3418385d706e62864164847b02d6045402c8e0682fb02a40b592cf25c24a140608061015205f408041d783e228920bec17d01be308451297fb21f1037e06d80de82fb2facba190f902b70c0c5d34101815201842fe92cf02fa2e7a06fc373087a456476491188153037c0548061259e297c0eb81db18dd037e0ad85bf0ada17f497092cf09fe0404216829f1152100c007872303da037a14fc29f020206fc27f815b018216fc2b4856d2bc63e6c25680cf039e43ca216c29f020206fc27f815b018216fc2b4856d250a4b8421695e31f3612b406781cf21e910b60df8f15232244448dc8f930827523c941410182b6040214fc4ff00c24b846eb829f085a2a8a14fc4ff1bae018497092cf053e32ac7098850853f19d4030427586321a7a0b2c2f313f9058e17a895682b7058c27f815b1bae4b8403085bf0ad2059425694192d924a840c64165839e059445d8aa32d362d4a0b2c1cf06e637d406291b682c7056c0548061018216fc2b492e1259e09d46608caf02c6137c54381652bc63bcc067941682cb16fc2b4816484eb02a403085fd259e05f60f88a5e82c7056c05485fd25c24b3c6608afb09c62a1c52f86a90c01056e0548163259e31bc0b184cd0b7e16142b4928525c24b3c13a84ad04ee147430b817d15960104010815a82fb28f4524817d148109d697085fd259e4a140b18061097613341a385bf0ad215fc0e7837709a61bc493281ed0a9e2b2c19a832f147a292417d93670a9249fc520416381820d1c14180610976133405485bf0b0a15a494282f505ce4bd4a0d86f10df64994962867d2a7206fc0b182fb053e09d46aa95b913d64a84b64427585f616fc2c292e10bb2104c52941638152297c19785bf0ad21a7c0b192a111e102a613a85fd0152018496781ed0022076cba1842d9c261fea13ac42d25c202a42fe853f225a01842df92cf05ea07b413a80110742076c1dc95e3120102a6054842d068e018432992cf25c216fc0608061085a15acbc995e3094615a417a862d12ba1f644ab85211e923bcc21e83731fa644622b5c0a9085a14fc03085bf25c24b3c31884df2f260bd413a96ef12ae0c1c4ad40a98a7e10b405485bf0ad20ee429783a11ab914be1d183b8815315acaf192e10bfa10b429780c10b7e15b494292cf222200fc76480cb015248d444b914f22e6036ca14923d247611ac72e456b885a14fc2bf92810b7e15a494292e109be42c4712452fa50a4b849678cb32f2614bc21e88568a5f01849709285259e32cc3419792885b10b49709285259e14bc65980610b7e15b4bc98373246a10d42178cbf1f363292297c42d259e5e4c2b580610a5a10b406085bf0b0a15b497092cf0a5e325c7cd83ff1f26122c3708ca88a5f5e4c2978c8f069648c2297c2f315e63d2460d8ca90a5e329a318c53f1cc518b617997dd2bc62bd22b5c42d00c20c1c96782e7129e578c045452f88823122216d2cf0bfa01840f8810088171b9c5604337a08a27fa17ecdb920aa0e041bf91e482033c54ba140618bfa10b408080611e2a3742030d2e1250a17f4080806109fe14bc17e862d081639ca17ed2cf25c24a142fe80c1066e0404030852f0b7e15ac2b68c8517b60bf41818cee85fb4d9c7d2874d1b5a19dc17e92c68c5b4b3c97092850bfa040429785bf0b0a18c4656862d1b5639c2318d2850bfa0404297840b881610d48ba452f9e2a3782205c4351075018619b82e700c217f452d417d892a506434f974302de0bec5e44061866e17f49678061085a0cdc2c4833702fa06fc06095390cf21bdc98f85fd250a102c318843911ce0cdc0be81bf018213443a695390cf21bdc98f863126ce3fbc17d86cf039e14ba367c57f0d3e4a02318c5fd25c239c2316c3031a39102e8dc948f0182444401e81010b7e15b408d417d885a17f494292e11d3239ac7578495247a39ac74c843911b9040608083370bfa5eca0b2c839077104062df85690afe18b408081652a5e0dbc82280ce82cb0404216862d018217f494292e1259e05940be80eb0e6222b447388d31f8a22f20b2c42d018217f494292e1183618c2080c62d259e17f40f68347085a030494292e109fe138c20581010772306c3a0816482031b3c3a081008d9f21d460d8fd28c5b17f421680c10b7e15a494292e10c5a1b3cb5a4101820246ec0f990788d9f11f41fe86318e82444a316c5fd085a14142df85690e220634a0c44ad8afe50c42599418885b578c19b85fd05ea249a19bc4ad066e17f460485bf0ada3d349678b9b085a4b845f18a2d0ff205aa256c5fd0b2e10b4256843517c512b62fe842d250a31343188596885b17f49708c18866f17f49708c19259e4b842fe85bf0ada03049428c4d17360cdc4a28b9b07b605ac06780db0f9e10cc870849509323f8c34d9429184d0cde1de80c12bc6165c24a8fb70d821b34956816a818317f494280c10c5a0cdc2168c4d18121b3c3d095e30b2e05ac40984ac8f4303042fe8337137d1b3e06085fd066e26fc2fe842d0b7e03045f1833718124a14626862d0ad2578cb4c85970f422fda216c337018217f44df95e30c5a4a1436788ad11ce10b446946cf817e3924ba684950d9d206e0b582f50fd90cde06085fd017216fc2b696b3134e02e42df856d0182)))) (q (q (ReplayFast.packedGroup 6 0x548c2cb80d502fa05ac967859d09f613f42bf81fd126e10440b5859d083e549c1e78bd909562f720fec059089e40548268651037a07f420f83c7123a097e1dc852301ce2a944e340d58b3a03520bec59d01aa13ec0b58dd700b205f412f901482fb113c224869b2662301a07fc455012a00cc07f859d061a05f412f84fb1bae033c1b68059202a11244de436d89f627d2186d2cf199e54a212fc59d09f642ac9f540ff812a167422a80332156097c44380ff06a2219405d82e712dd03fe019809508aa097c1b6859d09f60f4425690ab061a573c1739083207603fc052436d8b3a13ec967806107a212b485582ff061a573ca4781bf0652039c1b68f4520fa409432b829903f50db62ce90ab110e0d44a54430d80c206fc179891d110e4134186832d085a0d9c1b6803b1da10c3648e8887037e40cc07f842509ae412437c836706da00ec3648ff5026e0c3212fc033012a1154269859d037e12b4268865703fe097c13692cf09f642ac06783d1200e4054ae79011082e404c80185f5202d15ae62883b889a7167427e90ab150e5fac0df82f5268a270a256c59d095a42ac0df92cf110e5dd42694513837e144c26b83850df2156c14186c907d231fa289c2f51341134e14a86790dee392c2fb44ad80b227da186c7e3111a306c3f49327061911560199286885b4124212c37b20950a7e4e3832d053d105e78d842085ff4edc17f8955017e24c21b5c9c70fa90d5e5668acf06062ba20fec3d32dd1058e2708f91039d04964e397851996366204ac1430129035685580ce812b00cc04a873881533e2c0929263002e007c75f8f4d0fae0daa04acbdb012a00cc9678059015203540ed92cf03da416407a80ed203903565c980bb12ad02a65ed8059012a00cc03092cf0152035455f81eb03fa076c0b18b9283fb2afc0678bdb0afe0bf482c86370b765094227851320821a6ca5e8ed281ab016480a844f1952076c0fe40a9812a4b3c0548b9303b62f6c02c80d503fb07b480440d580c22f6c02c92cf012a2e4c0ed87290066035456c83b5183a09940fe86550dca5a0c09a40d5819e120c06a808d2d92141206ac08d2d6902a65ed8059012a00cc96782f512ae076c141942d036e06fc0dd89cd123e148405480cf297a20bc77940a9a02a186c2248ef31371025660c87ff006700cc04a84fd0286306445e83b317b602a402c82f316aa1c4406a431d837e0d4c14a86790cf61bdc5e340d597b637ec45e8c191c3a02fc224834b202a3ed4841409581aa0254967830707a654a2183c0e708410b2607380b11c2d0a7e3ed914c853706fc9f0409581aa5e2428280950ae63b1213ac395077109ce1738d1c81ab2f6cbc4827304ea148c28f81cf082e0164138844f209a0a6c06a8c16853706fc18e42758afe12347238d5d0b821944330957d1172113c2c44273af121234b3040e381f205aa019c4e901c61414019827301c615fc1ef852101525b641dc4033abc600cc2b980e309d2075e07d8504806709cc96780610066075c13a82f32d662f6c274857f15e62d140ed8449017e194487f85bb26ad09d61398bdb259e00cc07181d700b202e41798af30506076ca1681bf16a65e2476294330ca211245a2427381c613a428282732f120256762848d012909ce07184e90a0a15cc762978883e323a4296869883af0bcc40b40e381c6050e21092cf0b3e039c1e9841e81f30b9c05240e3876602a4071848109fe018427483b317b602a4071848b090e22a4967857f254216ec2a780ed14c20bf46ec81db210640a444c8caa81c715fc6cd40a980c24b3c2e1808d0ca203b419483251ec2115204ac0610ad202341948a8d084900ce27492cf02d6030407c95e30b2e00ccb4c86370ca2076c0f8403382d602a407c95e309fe13a40609527291204040198b6900c20cb40a5813f02920d5c8a6403380c205ac27480a9018203e427f95272bc65224080865106ce04b4967857f16d20cb48a6948f039e039c10b851d2d92203456290290686050c82c90831ffe40c40ed8033012a038c037410180c20ca4193914d291e4a0c31189c681f313a405492cf01f21414b6085c101f73b141dc40f9826a13a4060806102d6075c07d82fb06520c9c080827303b6403c8c2870501f20a6a139c16b259e578c2cb81f1889e2e3207dc1d709d2030496780fb0666096c0f891f104e6076c5d195e30f46165c38d92652a0e124cb808b9483e303ec199825b259e578c0eb816b0b2e113c2228beb150e150c38f86ef130e549c5c840fb80c2075c27480c1259e0cb40c480fb0201075e2748527294504068f8921b03ea423207dc597097e05ac274844501f6039c05992ff2d662eac6688c1117220c0c4e240fb8b2e111427481d719a22e440ed913d01f604020ebc59f02fb0f1c211410189d233445c881db20b5030696781ec81534b3c27481ed01524b3c5c981db09d214145ed86371d8a5c1c26f82fc81534b3c5c981db02d613a42bf84ff17b6305c02c949315b214740f790590c6e58a4b6c869a80c34b3c97085fd00c202a406081d717250306054806101824b84967810114325d0c06f816a8203040427f80a900c216fc2b485fd259e05ac0be869b095a073c0f68193171a2bdc728417d8bfa4b3c0f68101015201842df8569250a4b3c0c987df126209d4aa34101820202a4030928525c2) (q (ReplayFast.packedGroup 6 0xf6429181d3007205242ef83271e9d0526001802b005a043c29181050066102403080212b9e171c60d857f0b760f640e98039259e523c07588a9004e05240b2832d138e10fc45c864f10c9059612081ab1bb204ca0a4c4092116405481488b901b60bfa099d785110e2b1480a410f983600b4015800300661024967810f09f622a409981ed0287009c019840923de22e43a08c0b06e601648424133804e00cc2048061259e03b42ef81ed064e2d2a094c409078a26ac4dd410fa9f2009c0198409259e043c09481bf10fe22a488e41298066102487b90f5117210cc21c974c821f10249f582ff0fde06fc2cc8283097a4c7c17a86f1137617c2082c02d0056000c0138033259e572404381050c3618d40df93ea820b1024a4780eb01bf1984328840d0c3900b6015800300c2123406f802d1fbe306c03d832d2efa523cb39402d81f20184013800301be4b3c019802b081203b40168105039e02fcba684390ca244cc396969901b60cb457890e5194104160dd81bf16920312016c1cf081200b445490f48057000c06780df00aa12340198409259e3b2401388a9213e1944ae480ff209a4704015837d238903fe07f80c481bf00cc20488a904bd015606792831bd60f7ca4740038006037c55f8055099200f4a5e40558006037c0198409259e3b2424480270e46063402a867f2b92448c07fc1bb15ee4ad48bf40558006037c39180332f0a041406280ff00a9041624486352b922afc0198409259e3b24013810509fa153c0f58b4a820b09ec0f38b4a81bf3e2c001848908020f34094840706be15ccae481cf00661024967966f004e35741d680df00a22bdc87a9133209a45a486080f302661f6206fc0df256a03e206fc1cf08125e146eb97351816370c06d91348007000cb5995f525a20eb493c400389124b3c019840901da037c00180ff2f0a036c30e95c92ef503fe21e80f88007037c14192cf006610240768143004e01540e7800301fe4ad406240ffa266036c07c4003839e02e40138dd71b86000c1c240df80664b3c028805515d50146028843d1d450146bc28439190500b60df971080574704001c061006610249678ec9226604b4013831b209a00b4924917d06520cb40a4813f237e45348d890c122d206ac00191aa804f00cc3fd802b00a21fec0198409259e037c08280271d92015407f82f514320d04b0d40558ca25f22013c05f00a23e2c082821701be009c03087fb00660c6c11580db138e4384194832d017645548a287730eea289c1259743205201540b2810f25d9059606d912122ba165cb0e8f4c820b009cba540ff804e4bac02840df804e3cdc47940518ff6009c35a80cf00661024967805101be286406d80ed21c1037e013863a80df0bd447b405f8066102496780ec80a31fec013803308661f4c47f40278ff600cc013802b887a5d0a013c7fb00661024967802709f600ac24580ed2e861944776933914be014406d8a4506c2291a028d02922b20df426f91568057009c27d80ff0ff600cc9678051005628645168a2301b61024ba1834b06e6492c8ac929b01d500aebd780330ff60144967802709f6017c142802a80bf16542cc8a44805702fc33686cb0cfa0a5436482e7077a1334096855d033200ac06d8a3680570bcc05f866d0d9619f414a86330d8e1af40828107012e00ac0e286470c8a183c301806f22da017a028c02709f603fc3fd803308124b3c5108a3b15122a0c05f80df2e85009e01380ff02ca0d9c17092cf00c200cc20480ff01da3cc427e822b0ff60c6c38881cf1faa44cc05c97430812037c41380511571059601382e1259e00cc20480ff01da3cc42bf91572e5606ca013c03308124b3c07682e102ca04b403092cf063644a40138327228a026c0e1823b226608dc814830d046609bc8a0423b86364b3c03082e1064e451410b812d25c644ec814830d049208ec1b64237a16645140db874718da08f20e1c2e1039e44cc01382fb0ff600cc0e189e906ba53e41ba41c385c23cc407f857f0a4a5b62013c165066609ec17087fb02ca3cc419982372266009c10b912922aa04b48148097061a08e411790b3228201bc12881970c1e182c32385ef03850c360b287fb138e0b8479880ff1dda54bc1b7830c846f523c11b89c71dda4a0a013d0290056009c899823521650b8601987fb01b608ae967822a82cb018407f87fb00661024967857f06360ca419680ed02ca0b8406d822b84562862170c217025a3cc48aa914504960b848999029066e0db639990b2866f08ec1a142e184963cc409687fb0e8a42cc0a48141068608cc814912105c22a9a0b2c40901da04b43fd81cf02ca44cc8aa914504961d14859814d029229e4203830d8366455a0b2c0db02ca2862164c1cf21c243d406d837684bf194476241439d8a15cca1940338066050c0feca2505ce294a0bec34b11c103fe328857f066d03563eb8366812b5f241dc40338066025422a80ff01a903d6543826515a503562ce80d50aee107a06ac0d50b3a107a06ac0d503fa4cc4164859d02d64f4402c817d07a213ec2b9830d039e573c12f926f106a420c07a9024861b05ac02c94a5089202f41a8904d120e420c9378366859305ac9e8805901aa07f499890150892529212fd2cf0afe0b220fec0d5259e167427d84fd0afe07f40e7948f02d6107c2b9825e83fb) (ReplayFast.packedGroup 6 0x282c4bf4125856e0aa4644411592d62fc2087c27707710416505819105b203fc008918b22f640e48c790bb03e60e5c54741018d2e061207fc17502f503d607285ad04121992075d67502d5037e05f8184818310747bb40a987be5252048c17321ad01869d4833480a3053419a403390422b9a015c1a32af1000e07a8002804f06fc9f6400f882a455a001c09109fe003c0018367001e00ac013803308124b3c07688a903da0144a4781cf250609dc0308101158a37542ef866f2052416429d8299191501860e7800f259e00ac01984091152009c29d978480a34b3c019840901da07b4013854f1695003e2bf80510916018400785731b36024607a80910a09018602892cf00661024076806109be037c7764061a59e01840018d8103cd0186015800301d6018402892cf00661024076802701be2d2c776854b22590186028848b00c202a427183fe81530184028857309c23bb2030c1cf00c2000c028800f0ae61c4401583b880c300840018dc080a3014400180610082138c75e406180c20246001802b0fad01869678033081200ac02880610e462c8407f40618056063401580030fae0144391978502d65f2c0158003004e00cc96783b92b0613f40548ccb00c10146be5802b0006009c019840929f2014404888b901821f5c0b581bf13e9030682791c723860e04bc2409180a200ac0198409259e0244201966f01fd024601580030fae03040198409259e3b2401397cb29f202448918105037e00ac43f91ef0872277a082cabf259e079a060c02b03190246015803308124b3c34d957d0872457c06d893102ee043c8d040618fd61f9c3f697970fb1017e20489d7092a2162028c0f5259e018400180c129f25f2c019840900be01442dd809080bf000c030805f064e0234015857f1cae0ff413485cf09fe14ba028c02b004e00cc2048061259e0a7c0a188b92f0a014421a88d306e6076c8f540f5800600ac07540c183da079c27d8d8080bf00ac001805f018203ae27e83b880bf017c0138b4b00650246b378ec90c0e2c8426c971a805b10d421c97848057578c030802b090600cc20492cf2fde000c013857f01be12dc2e7832d005a27942b685771b3620c4282402d88125fbc27d81ed02c62d2a015d5e30066102496780ed0006009c01992cf005613ec1b38091005a221c17f8835087a5dba016d2cf0066009c001802b09f60244067802d1bae144c5c6965117b100b6013802d006502461b380cf02d65e140488865085e445cc028db2812305ac9f581bf1de22192015c0cf004e00cc01589bf10365d6c016c059087a4052015c061019e000c0138033259e00b4075978501220dcc1a3963d00564b540f581db0fc643f482b90c51d2e469409b832d230503ae01980df019e15fc4e3927f02c601840678027259e07b414f40918006009c01992cf2f0a0dcc01581db03da0bf2016c061019e000c0138033259e560cb22807f003207ac14f978506e60bf40ed802b908e35944244003a59e00cc204809101da00ac08a8061000605ac96780330812024407689c7065a009c075802d0afe041431a8ecd01ea39445c6411581d602440168061022a033ca5e92cf00661024076800302d6009c2bf8105224618d41968ecd01ea2e34566843d026503d606d92b501ea44ba08ad2cf0066102404880ed01d600b4001816b004e062433f91231ace041657b92b52f1a2b4a048c033000605ac34d843908124b3c09285c308fe0454082825f2d3204d4094809101d6000c0b58033259e05245678acd25ae2ba20a4c0eb039e00cc001816b0872009c967813322462bdc1ba81bd01b64af45d9413381d60184001816b004e4b3c19692e9229a06ac110412980c203ac0e7800302d6009c01992cf138e0b2414f8329065a10ec40781ab1aee2a9c1ab820304ca2ee2092c0eb0066000c0b5869b0872041412f81cf259e10240768027021e448c57b80db22be5cd4abe410f806601840b5869b0872009c204832d087655f4873410580660184001816b0d3610e4075802708124b3c0828ec9019e2afc38694bd021e0cb40f3914c821f10e4891890715ee05dcb4e41058066000c0b58409259e03b407fc18d138d03ae07f848d091203ac60d8003019e05ac0198409259e0414076843b138d0416067816b0d3610e4204957d223a0bfc09482a081ff00cc001816b01d61a6c21c8c1b081215fcba795c92afa3fa2075c52300661024967952d01da037a001c03308124b3c001848501da03ac06f95c881d73da496780330812000c076802d01d6062401380ff224619c2075d2cf006610240768003005600ca016c03308124b3c0e78deb01d600ae06f8d6680070414016802b0006009c01984091152043c0928133029243d44df888706e647120a4c1bb123a441c0fb9014826713f427d86d321ea46c448e826519790496015802d020a00cc2048061259e0cb4076836a821f073c28f810f09fe09ea087c0330812073c27d92cf291a22a43288deb01d6009c2bf8807026504160158523020a043c2e38c1b005a000c013803308120184967857f0b76052427d84e309b652340b2832d046a0494bc289c72cde181c2be412589c60bf40768127024905960198409004e4b3c2bf80ed026722a40998dd9202a40a48428aa50d6218120a4c10f020a171c0198409183615fc00180610b76))) (q (ReplayFast.packedGroup 6 0x5dc031878305d21eea031c20500ce01a47b6806302821e1c3be8e7f0265050617b82f30eca39fc3d4406382821abc034806305e652620bbc3230f0905d63ca84730f3104960638737024a049e1028f41024d05063bf82e70ef904960a0812482cb0ba43be4125824a04d20a0c73701ea0b9c3358779029a1dfc0dd8140829b0b9c357814702930bd43b3414787be3d0c3d94125824a4f64064414385ce1f120a0c06300ce08a2092c0bd00d2019c79e8754817b02f40924129817e5d32093d71f0f7d04963b8878f02370b943c540f58f760b9c3cd40c981ea1f12063c7b105ce1e3a05ec0c7019202f40348325023502f606380c9000610ac0928129024e0b8c0b587651aba02f423d8f650f31049e001842b024d04ce17a876282534c143c041278afe0e6ca0481270eae55b43b04127817e3d9417a876c824b031c064800308ba1dac3ca411b87365be2063c11b018e032409281290266049c094813307360bd4173800302821edc22c87b48283000c03484090ea611843d68767114a3bb2099c003085601a43ca84592aae1e5a094c39b000610ac032806900ce11cc7b286dd0e0e04a40b580bd0eca04cc3c9848d1aba04d42e08f410f521e6c28b84fb0f3904ce001842b00d2019436b834b0f2104a6034806508e61b6c362964b024f0b9c3ad41258f320b9c3dc411b8f9a16242cb40c7818e0322075ce4701d5043e0ed81058d6a1fea063c0c72add03d617387a881d70bac3b240c98f4a0b9c3e140c78afe0e6c7234095818e025448a40c79a96031c13c8217099a073a063c2f3042e09c406382e9175e124c2c392dd174d031e17980c72a3e087410d8134818f085c1388ad708861c9a04ac2111a95013e2c181a4809b11fcba74041809e0134ba1403daa4e00dc16a848b008200f40ab807b2662158409440418082031c01b83068087164c6d5404188ae010438880a31dda01063a580371d0d00f6021885b008200f406383b925ca5f22021c03d006e3c6c1fd8420808300f40639037025500f601b803d0082010c24595e50e9624ba021d331021d010601e848b2bca0f7c07f83c71ea601ec1ef8523277a59ca01ec0370916579408582d726623c6c3ac8141165603aa01dd799047d00de03c80c9006e06dc03c8043007616b41e38583012a2ab40d380f518a2010401e95dd1eea3bbc8b285cd020a0ee413b82152aa9041621584b92a32087c67640f5878e160c04a80790b5a3ae401b40cbabba074a04ac5710b5a158427b82ab011900de03c8043052e00dcb9985c5042e0c6c07f823f262a18dc31a856103c602340ee824906524d649a78b86806f01e4021819f019600ec1e3858320ca00dc03c804301ea090c11f80ff2f920254577916481ff09dc28540f580762ab497d80cb80f203260218506806f00dc28e85230b8a01e401d83c70b06032483288ed0771032603c80370086147428040a38a460ee201bc24701ca00dc06483c70196188c03c8043007602342c180a28197039403c804300760f1c2c18561014710642834037a562006401b40959416546201bc037272501e601d8079155a028c29080cb01ca051c2618c5b18a22d9c04a86230086063416c87bd284d032e01d8079155a4a2406583f72d69032e01d8079155a028c2908095098a010c16c864d284d028e01d8079155a1374261969f01463e0471681270e25028e01d8079155a3b5c94483f92d69025601d8079155a130c26283c70726010c2d6858322ee039404a84830912122c35981471c5a0d940f480a3006e0b4408240a3807601e455684c5078e0e4c02184c30b0616b48bb80e5012a120c35983651c5a051c24581b5031a506444a80ff1b050256b5a80798ac2010c204808d05560ab40438297064a01e430e96b90c6e044c034934d1afa078c1878d49269e0924051935480f3158404682ab0c6e0c9408981e304920ab430e8069052e186c04f82d9065235249a79354808711645da403f81ea032a01dc03b008600fc42d83b8808701e4021809528320a943de40958e9601fe625949480f301e401f803b05160a241e38459012a046c7ba4079807e01e401d857510b604a203cc28900fe06dc0e98095085604cc1e3807f0512074caee803b10b601e203fc03b10b60a241e3807f080a287c28e83b880ff00ec42d8a0b00f35db4021807900fe043c16c407f9b0603fca0c83b880f31734092403f80760a2c144857900f20d14011403b80760a24145803f004615d45e0835907721c4403f41298e220ee201fc03b00860a2c01f93311e0e4c94065403f807e0a24145814302520ee20a1c289188e138c1448c470076074a094c3c709120caa01fc5830aea0fdc01d845900860fec0ac8289007e04a42e74133921649c4a29412985124c6a01fd3930a4604a201dc043051201e401f8041007629cc04a85cd08b20564094404382660a240218079012a1164628857929a614745398143188e00f428882770249050e01b80750a22159c4ed41338512010c0998079878e148c03c8eef007a4e4a099c56b008502561e392450b9a122c5398f750d1a287a021c5ad0086115c8554043831e15d4be4828900860254776856703a6597204ac51d0aea0252092c2890aea16b41e3858323da5552021c5790a420a2c2ba814709ce5f24b4f9583051220042c1931104ee049402185088253) (q (ReplayFast.packedGroup 6 0x4640ce80df09f201bc03387370d861cfc24683df0a3e16042d782f301525dec56b8b091cfe4fd494e85eb01720d1c86382d3039a022a06fc06f0232019c39b86c30b5e0b9c06f8cf9030633ea06fc11900ce1cdc33b8007036e0b9c03786c304760a5406f84f903b1037e173823105ce16bc06f423180ce1cf42fc823084770464033873705ce01bc39e85f90d86156c27c81d905220f94118d4e327b207fe68a963f1a1d076668882311a410676037811900ce1cdc36185af05ce341ca54928703070ef4ae8818480df06747b4811905ce0674037848308fa022c17a92872b8625ca037c4c10ea207240ce81b7023216ac03387370cee31840c185c10aea170c029806705ce02dc39e865b00de07ec0ec806705ce1cd417a897112e60b2c4c0419d891616bc0ce916109821d440e4811900ce1cdc33b81b70e7a196c630818300a6094412d823b03fe297a128d313039231841ef848b03c615842718803056235f416c967f26d1060e26085810b565eb40c1857c8477019c39e85f92815067608c80670e6e19dc2608751036e16ac0ce848b2dd61c040c1419d80ce0464260875109c20b9c27c873524ca0bcc0998b0916262c54754934b0bd5060e2bd828126e610120b3d63f15d1046614f82510982060c3a881b70b02019c39e865b0e6e1a1439a826f0906097c29096b50a7a02dc09a940900a60a9461087a7146a2fac0938bbd17fe162c0fd81ff078a0e349358249033a09b408c86850d5e49641cc816706920d3c11d42a5a9b20bec046425f816e094412f8207026909be12884c103061d442d580670e7e1bb434d961f04de1a6cb0f80670e7e1bb425381830d3609442d7962704121c62137cb812c4e129a128d3d9053e170426081830ea2019c39e85f90b5e331c12882a504de5252152cad10c7a27ea137c1c92f5a31841584251998e170405b9495105a2b44b3889fa8307060c9ec826f015302a45974243895e1a6a0c1c2510b5e117ca388651098209bc28f818304a21a6c2d7845f28e216ac033873f0dda0aa415289c71d8a090a154c4c10b0216acb7d42a58b0205bc25480eb2c4d0a8650d863d17490a1630c8ba884df09bc2d585dc84df019c39b86c3050a09bc14fc4f9021909be39e85f912b10946128826f0bd609bc7b483b5021a17cc597426f87620ed4086825100ce1cd493287370d8609bc14282a117de0a7c5f842a180ce1cdc3618251076209bc14283b5021a1cd493282a11802304c84a874317b50a8614f8c032c9e2f7214fcea902690a166108c1117fe593c5f5426f88f6262a134c5c31acd097e4898ae884a34d842e08311292a20b4597424785da35ea033c067048e1d2c01b87550bd5091e3a58755048e16dc128844b2a7d09463aa8c110eaa54dc123c7551d6636d42db41cd83125b640a993a10399090e2c0835482b7056c5f5406380c632e2120c063164908f6031833e823b018c08e401580c6005211dc063261508de031946281c3018c070423380c617a2115c0630c3d048603181208453018c315422180c64c7210fc06325d908765958100843719a432e8b3104d6285a01fc21b099a5cd401f821d17d6161c10683b7141637240d2403f807e0884108821e84431334b9a8e430e6a499439b86f3043a2fac09a8be327b657341a3885b1b6e2f6c24c8bdc843b00fc108c1bf2e8500fe2669735042200fc10e421f97b2543c1db8bd6843b1cdc721421b84361334339421b836e00fe2d584cd2e6a084439b87550b6e02dc6da8e45117e4cc4628803e84231bcc14e931f2abd0826232803708cd080e77d8b4f158d014613b941900a215841a196c9009d07761a981bf063a15642ad84d529a228420e2d3d91391070e63c8214836b364c6b88d7883571ae478f94a0834b29f40d1c34d15f1067e2498499195106662e8817682f72e546138a2724ae2eba0bbd4f9024d05d622e800282e316f4001416580b20e2447e86a6829b550409a41498266245a0a3cc2b05ce34ba0a1d5492a85050605f951c82670bcc4d14127aa8a30ba092c80520d5046e07e87fa805f03f40b0813720da00bc177861481eb166ca8a40eb88fe179a064c59b12fd031e25f85270a1d02f603d8d5a80d31b24ab9406582e2125c254406380ca046c031406585da018e05e806300ca16343c482e70f59018e05e80630eaa031c03487a8818f4f640634069817a018c3aa814280cf02dc2db406580c616cc05e4063818e018c0328737024e03d2032c5810e6e1a14032806900ce03243e08519076a022c3c593d902661f12064c73705ce019c2c080bd0b5e16a41da93d90e6e0b9c1f082e30d0a019403487a908e203ac3cc40678d0a1a1c064812502820b9c3c480670f510506290858100ca01a43e087c50f160ed42b7813388e21ee47238148824b03242c0868500ca01a409987c10f8a14641da808b08e21ee4723956e81930324092813385ce0592092c77f05e61e2a064d56f0a421a140328069269621d406482e70f6a11cc3dc40c980ca01a40ba40638e6e1a1435780c7017a0194034812502e6018c10b80c90e1e04cc07a956f028e4d2c43a82e702e904ce39b80bd02e61a1c09987af0fa21eec033c06500ce1a8a099c0630e6e1a1c099806500ce1e243d486a30f1504ce0a687368193081403480671eda58ac3ce93e90191018e05e81730e6e) (ReplayFast.packedGroup 6 0x2a1c128974507be0b0c6eb4251a732028ea7c803e80d30c0487c9742804f558401f8003004e01a42908523026a36846eb9743014611746d782512f09028e01f85c50b9a01a4b6480a280d3009c0348b3884a302fc0ee406985e65d045d340278b9a171401f8251004e2a1cb649740804f09442e680272e6a1f94ba0402784a201a4ba1825d05d20b9c5f58ad3171a148c143802684bb09442e685c51bae5ad4ba04251807e094454384fd007e000c0348251150e5d0c2e685c52d9213fc0e785bd03da152c56542518b9a171412896b52e710946128973519ed09465d382511bae17142e696b52e9109460348c5d2e8609442948523168e4c7c379871d2cd62c0a128d7432d56009e2c985cd004e094425e85290a1d09465eb838d17ba11d46db83bb034a1f72034d7432e8a14846eb9735007e17142e696c90a4601a47418a87007e000c215821105ce2fac34d8e1b0e9206944008bda84232a1c5d3802719ed01a601f80030856116c22e8bdb1d0612f41088e4b05ce1be4672806919c5084601f800308562f5c9dd8bd8807f084401f93b2842333d4128845100ce1cdc37984cd2e6a10446f38211263d00fe12e825119ea114403387370de63a0c9ed83470b0e1cf42fc974513120694b1f803d007e2a1c15885730e2109761288cf51d0612f42c385372e8509467418cf52e8a375cab08075009a2a1c0ae9398807f019c39e85f92c7e2a1c01f978484970234416424990ca05aa08cc1ab0386046211dc0bf048108d603a96b084635a1c08640f58c965ac4a71855101bf0a14176889a819335cc1b396fd00f65df2048c5dd0462024478280c90b36169c0d585a3156603d406f85a51c5e1614080823b017e39e47368235211e3d246fe423b8356040433682e70d8256ac6384235996239e47368eab16b503262cd85a70356032207ac2350b3602441da85a91706166c1da85a90b8220b407a4235846a519c0484235846a02442cd85c1047604d45bf882d13e108ee2cd80911e0a08d42d28e2f0b462acc2d3858504762e846168bfd1be228ca11dc4bf1e0a08ec2e08afd105a259211ac0911e0a166c2d28e2f0b462acc2d3858505e62e846168135097e519c5fe838d0a2a2eea118c59b0462576c11880752b1908c6118807529c508c604885c1046220b42cd957a84630244782859b0b4e168c2d28231156638bc6078ca31c7e474454d42318b4e06aa048c5a7012206ae03a810a81bf12ec25f8eb08123166c04880c9981e03242d480df035601fc62141ab8b3628cc2d385a31566169460f8ba103562fa206fc59b15c103262cd85a30a7e1422048c5890b362b8406480df046a08c404888750b36491c2cd85a315661694a5f824918e638ea124c59b2aae0b9c29c423b85061bd4395870b0dfe4e94b418aae846b166c57080df07be0322118c59b2a9d037e06f859b1a89037e11880df0b36168c55991d1046a0ef4aa742358b361694a5f42318b36169c6bf40df8b365b6a048c5a50b3651c203ac075012201349f485e0812317747b4823500ea08c4003809101be121cbdc8081124108d63ae8090846301d4a3380919ed2169403a80910152169c2d180df1cfe2bacbe8827115ae08c409a8919046a0ba45d68cc5175d08d656d8ad9071a10da118c13305ce0a0c17983bf285e2c4a048c5a300625f4203ad3d902e65c449ec862504624f6403a80910b0a169411a817301be16c439a86cd0c964a9468d82e71732309460b965704b908d69ec817300ea08c42e0848d252601ec06f80910b6e1cdc39f86ed046a12bc0b78920846b39f441b974c812302dc01e8090840708d413c4075a7b21894118823b2bc6037c0c4932500ea01ec24385c10abe080c13c423b87622a2a118d3d901d705cc48540df81be4f640b985dd0ada5bd448540df8b0208ec06f84e11c8d037e1188f050b5e119c11880cf0b5e092406f96bd2221037e11880eb197a037c7b4424385ea04e412140eb8a7e03ac78283b884933c14b4940eb8b021704075423b8b02170407580068463170411890a9000d08c6aef847d0fca170427084e31dda54f47c041239bd6048c99d41ef8ac24e1404641d9a10e456c07b919c80bf017c4eb895313a90716173825c80ff01340e2810b0d7601fa0e2c4ff009a337a03fc04d00fd070ea4a804d809a312c13b8521038631e40e282152fa907160e18c7904ee14842c0808728b23d3a0e1c04d1896138c47d40df90ea14842c085c30b9e03ac11885c30b0203ac81b81c4809b01343a580de82f7092411040df81be160479185210b823bb429e8231261a1decb2281c281bf4f6413b81d901be16bc0bd87aa83b30ed42c08f2304ee148424783a1074e31e47a740df8b820be40e284f927b207bc13b83b51b8a13fc271947108be2acc06f8b5f1b4a1554685417b809a0bec1da93d90ade13e40ec817a809b1604791903710ea01340e2823184ee42dc6e241c5842a4c345ae417b89f24f642d781c505f60ed42b7881d2c3e16d439a92c50e7e1bb40bd84a683b316bc40e85b30e6a4b1417381d92b86060c52992b718c507666328a55256e34aa0bdc1d9092205ea0ecc183175a289492b8b92833b547405f80a4830709cc60c40d382be092c0698643024104669ec8b2e81bf5d0c54d8aa9151e10c46b240a98a324d2c7b4406f823201bc39d811905ce))))) (q (q (q (ReplayFast.packedGroup 6 0x56e0d7815b029a000c2158027037a289c5fc8c02837b053401380030856557414d81bc835f05340bb80b5109a029446688cb0606010a0a3c1330292051c6f74149829a000c03181132d31051e0a684ff1c022fc4001842b004e227414d8a84826704cc0a680630916000c0a481132b9104ce0a6800308b202d46488cfd1bfe22746fc92d702ed02d6031814d0286229409981471d8a596405a4147835e16240a68133035e13340a3825f04a21c94b02823684bf050c9ec812684a31bb40a68143000610ac2578143029a0b340b7833105f604cc0d784cd028e39dc11bc2e7023906be031814d028604cc27f8147000610ac1668c2b27b2049c73b960505f61c9437e83310dda3d2c2cb4133828e13a4031814d0286229416680270a0a5a640998c2517e2289c1a694cf0df21ab436481af18064a7c609935b02d6158c2cb41af804e04cc6128147029a018c0a188a509d21414b4c8bf1059a2c1c0d7864b128e304a099c14d00c6050c452814709d214141738d29046e34243888132846f05340a18a55000610ac013829b0149051e0a6814709fa09420a3c147029a08dc27d8251984e0b9c6954237846e056a11dce33004d08de031814d028608dc11d853f2f0e012c031814d028608dc11d853f114a0b3419a892b077108ee24688a52b9108de0a68177141204cc9f68134844b113c013414d82fe0534442417f85ca0bb45d7414d82fe053427484cd0a0d053611d8237156e05fc0b980670e6e1bcc031814d04f206dc98f8e911d1638146e488af1c5505361128ab702fe01d4093858700c626240a6423b844a08dc55b817f00ea049c2c38063184e30ac6e48c030c72543c5f889890269089655b817f044a05ca11bc53f15ba05fa112c0670e6e1bcc504931f2bf60a72108c5870b661cd439f86ed258a1cf42fc87370cee1134a9c854124864b7425785310ba6125440f809f01e208da0bfc15b029205fc11282e70421089655b80750c7e049a108cab700ea049c3aa873d0bf205fc2908063044a08444ac422580960624b6c8b371a59084655b8075024e1d5439e85f902fe0844b1f8e8084232adc03a81270eaa1cf42fc817f2c7e084474980b7254508460bf8ab700ea049c3aa873d0bf258fc3e5873f0dda018c1ef8007036e161c18d812d007a38ac75a823b2a3906f61738a5482ff01340a3415b9a520b9c612413d8136087a09dc351004d04e665a84ff196d047669484ff1a5d028e917907906fa48da04cc5212f9e3bca034c1bd055d018e03182e72a55018e4b982f5175d013e0bf84ae80974bf42e585810abe15fc2c185650096009c08e804f083e018c1a38367074a0e541db847528e23f5c7f08f03067a1774051887f1c9a025403387150e6e182c379869527b60e42031c99507020dfc7e5404f8b061604027857f2dee4bf2027c04f28de047402592fd013251b4031802706fa3d6a031c02706fa16042c183b700d237a40b0802709460df40228fdd049a1b54031406980d23e8a04cc57f0b06119c251946f1eb205840348fa1013201147e8824d04561b8c09c8f5902c2172c2c0857f0b06118c204849f0ba63f049dc82ad151a0aec78c411d804e012c97e85810afe160c09d8fe708ce04747ec413b804e012c1bf8fd8809f012c97e85810b06009c02783b706ce3ebc1be8fb2809f15fc027411d86fa0edc1b38fce8097157c2b2804b023a3b8c211813a823b15fc2c1846328d2012e773857f0b0604f477184630812119c76e804b00d23b3c97e85810afe160c1db84b506ce3b0c76c816106723bac08e933d14060de209ec0691d9e15fc2c185c9027610241ee8ebb014e59e49418eb7048a3b1c1128b33004d04ee2bf8583185104e62bf858328d2118a079c0f30ff5028e2c0857f1c9a114443f40698b0215fc4504051869601441f586c70d861af4374813a80a304e409e84af1ef60e7a01fd565022d009e051803f00a22f8c01384fb0821009e108803f004e2f6c22d800327f5009e01f8211004e2f6422e80032ac1009e1288b8d0ba200fc013857f02b62e9cbc2828727be47fc3408bdd0d86391c0344251807e08440138769177e2e9ca8d88a52df10846128826d0147097c6eb973501460b9c67882112e85028e05184fd007d09be05f8c4884db5d14051825f1bae00fc27e8ba7150e0ee41758937058604d212fc0511c0613ec01f425d8006044e2de8560814701447014069a6ca24da028d3b3014601a4ba2802702265584a0c8277031201449884113807e0b34ab040a389d25d140518ddd007e009c18596f9104a1412034c0a309d2044c6ee830b004e00fca9a803f004e5be412e8113150e094412f806904da00fc001842b014613a46ee8a8704a209bc6e38b711ba509be54384bf1a9a5d0a136cd631abe35847a38d5880d301a4128425f804e4fbc01f425d814613a40898ddd150e0944013803f0afe321c12e8c7d06165be46418f471c8e3202089c251004e00fc2bf93ef04da320408984930932320c5ed96d905460232089c03f004e5d149f7826d1902094412f853309fe375c25d858f27a6372c1c681132d3231f2136c25104be14cc01f84e92e8a5d0c27f8dd7004e07b49f781db1396183431b838f04ee357cb7c84931ac1097e01f84e92e8a5d0c27f8dd7004e07b49f78c871b8e076c31b87111b5e0efc8e8813484bb) (ReplayFast.packedGroup 6 0x2a603b8b9d2b9500fe86780e9079a101200dc04b0b861a4200ac0190036132a006c5af00a200fc00a8099001a009c16a8113022a02a408e856102161384271850909d2041c2338f14820f012c17a80912db21fc43fa85b70b0e1cdc35786c31ace199c08387e0823b012c2b0802700b202fc83b900d09b614244d98d748153044c00a800d0b5e0b542b08027013202a402841158226005400685af05aa1584013809900a20454054c0a902d504562d78099007e009c0068113002a0b542b081b700a20454054c05909c202a208ac091116222d4424821105e60924ba6882d1029044e013810b013210ac22984472b8a578c124400d804e003422987fa801b026400a81b7007e01442d7802702260454006811d15ad00361ef819b05aa1fec06786b500190476048811d0b0e1634527411d85ce067208aca5f012206dc2db87370cee045408e85870ff60504541411d992a37dca9d88a2822b06dc2db87370cee0b9c39e85f90d861abc04887fb022a2924a9d8a9c822b161cb1f960514a2041e1a594fb2c9e041c7c4937c822700fc04c810b0b5e16a42db873524ca024416a8a19146a163409a93b12cc9041e1a58398815b02fc5e7951c8153012c83b8efb08cd02660548f690b5e02b401f809900a102b60548015007e01442d7848900fa02b455f868d07e20b543868561033611941c985088187012c2e740a9815200fc02885af0186026604c83b88187009c0d580c3020e04d40b584530b6e1cf42fc8167040e599c51a4107818606ac575858d05ce16cc179873d0bf217acb1f8b12818700fcbe340a98096014428f8015036e00fc2d7802701525f3cb6c40a983560d7c1ef85eb15d609c4be38755089a224439b8063040e19dc7c08135017254e200ac051002a02a45ab875081530144003801507be00fc2d7802701521e3406140eb8bd65f1cb0297d0818757140d585b70e6e2b5c39f86ed0e7a17e435586c307c6154c2f582712f8e4b745e185410a8e0e0cb2684970a62026c11e40a98096042c003851f2db206242b985690ae215d45858b4c802b0144003801515c616bc01f8508802b014400380270152111c01f85af0a3e509c1a381ab002a16dc39b86c31e1e018c39f86ed01860fac9ae82430b6e1cf42fc85410a5224444a640c384d2001a054c02700a2001c05495c5033624ea054c03f0b5e02a4a8b85a881530144013803f035616bc003851f284e0d1c00a82072a06304200ac135138206ac66485b30e6a4b1439e86ab0e6e1b0c003844705ea27bc4b089f312120bcc14189290336278c470929d07c60fac10883c30782030c1c481b903e6005203fc47f00c500fe028807f00a216bc01f80911c6d00fe028803f015203262d78e36807f01442d7804d007e5252028c10b02e60324bde8050819303ac083805102e6032408a802700ea3a6c930873f0dda1cdc361811311010326013810702e601d42d7811505aa373c96585610e7e1bb4064803d0e22102c23283050c8103262d7802706ce119c916875f01920ee208ac04b0b5e0b542b090448227385401388e302fa390401e8db710fd013e25384af009e058410f410781d602f40c48075020e02e4792820306324da2083c0eb020e1d5439b8677017a01440b982e718d2394ca9c40bd8096121c0c48523017a411403d92971bda4e840e99392820f01440b980751c1d01460258173004e17ec02880eb026a2b7ca3b8abd0b8601ec0318325071a2fd2028c04b00ea311434d844d020e250c089851d1122018c2e190370b9e301c23f805117e9044e49281078d36113403a8c4515be0326025851d1122391c03140b58ff62d647fc40638286041c064839507720324013814d0006044c22c8063085602d429f84ff022a38a409c8c25069620a4a0682f3036e1b1c5b0877b0d7a5fd208ac14d0006044c22c80c9072a13fc1b38027069a04540e78a090b7a46d208ac14d0006044c2cf80b50b7a574c34f4113822606640a64113816a018c0a68107024e044c5ca859718264b5c5d74113820e1624089814d05ce045429f811c822b041c13a80c8822703240138063029a000c215834d02ca2a7c0648027029a000c2158063069a059409380b5092a129c37486eb0de61b4451f80c9004e018c956855727ad018e031810701920534001842b004e05ac45388c708b21fec08988c903320d340df88b91e8a3d9a089c14d0192041c1ca87d680c71fec0648107072a05343eb80c9004e0d2c083814d000610ac0bf8063025a05ac46388c903324f1c0ee81bf152a049c37482f3018612bc9d584a6820f0534001842b00c602d4013848708b61174083884d02d6229c45b82830b320ef4179881911963a7c46496b503de202a083c14d016a000c22d80ed08ba009c0838c991526044c70c4107822a0b9c52a80c9004e0d2c08a814d017e000c215940d0d960b9c31980b500b2041c09980db18c904ce0a6800308b6345a08ac14d016a000c22d80ed004e2e545138c130227016406d85bd204103260a68003085602d4089845b08ba03246488bf11bde37e444e80bf01b65044317823b020d03260a4814d00c602d40bb85d1022a06240648d6902661882064c00308ba121c291807b01920eba099c04b0312121c193892110165dfa08acec507be09ec4054113829a000c0318133028e04540ad81131d89)) (q (ReplayFast.packedGroup 6 0x297c17982ed009e09020dac1c9036a16bca7097d914be4f0c03a8a350eaa1cf42fc963f26e1072604a8a2a836b025451594dd012205cc25197f1146a23cc0da800713fe22440e481cb00c60f54b7a41b5a9ba23cc1ef89fe830f16241f04173a78605cc34d89ff143600643974173a7860b9c4ff863b0032022a07ac443040e17aa04ac17308a2019c39b86f3030e02540ef8a0a812b114403387370de605cc0e881e301ea06dc04a820d0a3a0f2422880670e6e08140318173099a16bc0da95c7097a4be4100852b0a06079492e420d83c615cc77680f483c71334028820d03c6019c39b86f302e6085409a96cd004d08560df93c2841b019c39b86f309ae0d1c07a931f03c60a7426888892939078e0c3827902e6019c39b86f303bf06dc0e8c4d7069a009a0b9c1e302e6019c39b86f3030e09e40db931f03a1068e030871081eb11440ef80f50346543c05241a38346078e0c380de836b061c13c40f583be03d4033873524ca1cdc102818703c606d42c3820d042a0b946b78f9705b6129210ac2e51ad90836033873706a622bc10641b583c602449b681e3030e024403387370de613349ed82e50369078eb8f80670e6e1bcc0c3862681eb019c39b86f301ea06dc98f81a32b8d077e0d194e281eb02540c38a0b034616bc07a9733037103d60c381a3099a03d20e8d71f1a01068e01380670e6e061c13c81b71e8a068c1739800830f009c0c3845100ce1cdc04a81df03c608541738d1f007a074468783511e89085610a81e32712061a0f1c18705ea11440338737012a1bcc9ed83472392009c9ee81df03c625bc01b897083c70b9c0c341df830e114403387370de6025410a822703be4f6c176834723920b9c4c0807512d1077e0c3845100ce1cdc146845100ce1cdc36180272942078c0c380b903bd089e22880670e6e1b0c01394a103c6061c379822701720e1c0efc2e71a1e07440ef8f80844f085422880670e6e1b0c01394a10b16078c0c3873d0bf2025426882e703a22624b1f897d206e529a10ac2f5030d078e0c382e7030e1144033873703c602e426881bf012a085401b8a53044e078c05c8451030e019c39b84bd09a2018c39a858b078a08ba113c18708a2019c39b81e30172074426841e388a2019c39b81870de6078c0df8227030e078c0df821528d6297425e8187037e114404a803714a60eec0c3845100ce1cd42c5822f851e17c20f1c09508a2019c39b8187042a08bc37981e2845f1224291807b045e5df41d7801d068e4e4c0db8f44845f01ec24486f30a4602e426883af068e4f6c0e84227868e4f6c52e421588a2019c39b86c3004e018c4818187012a02446878d150b0e2624a5341e3a63e514a0efc3471e89055e246807b02ae148c06193a1272907460df8a5c830f0ecc0c38451026a0254291810d300e01d40338135012a1cdc37993db068e472446a418788a2019c39b86f3026a02549ed83472392525204ac0950646025477a417ba96e018a04acb2f02e6019c39b86f300ea133498f8375165e05cc03387370de64c7c0db8ad504f205ec1db809482f705ec0318b2f02e6019c39b86f3263e2b5439a92650d0a01d426695c105d6241c0c3864b05ce507ca7889fb26520b746e4846f1011061e56a8b2f02e6019c39b86f310dd05ee56a8b2f02e6019c39b86f3263e06dc13c851b296e3da20adc573044d055623a806281ff4cec03140d184f60c6419740bd8b36574c2ef40a38696009a049c5c70b8a4e4c9d0815480c315840468329064e35242f240258772006624380192d6a092c2b0832710150066030801902e20092030c487003200940c4821706360b5407f936900c22a3404982110a15024e285862903a2078c31b838b0a7e026c0bd4025890e4d042b082390185006655e801902ea142a00cc0bd0312356cb788027094604b418d836701a20064148800308b603a4023802503ce08541668c9b1352360c051939d04a6024c0b081870241009605e80250366121c148800308b60624b7880e9008e009c1b381df02b6085c14d9341112626a46c180a3273a0044117809302c207cc12b819519365e8c83a429b82e20a42012c0bd03125bc4148800308b603a46ad802706ce03440128217025a0c6c2de918b135248bcb86964285232af42854285885e009a141c51b018509d6b8880670e7a17e413a963f1a8d09d601b82e72fce0b9c1038c44846b39b405b8235040e39ba11ac2351cd909ce2918485018509be0a0852f018509b61d180c284d313cc27a812684bf153c13e80030a150946917922b08d645ba124c4df0185090e41681b90a0908ce119869c847b000ca4a41998796131c0cc404f8a82151c126804e839b1114137404b8096073201dc04b0075030602580c08113012c044423b80960af20efc04b03bd08de0258ce8844f012c57f421f809651ca108c04b2861080e025940883df012c20e41bd80965bea0dcc04b28ed06be025974e835b012c15f41a7809651620cec04b2ec9066602582b482ff012c799417d809641120bbc04b0685059e0258ec082cb012c627415b8096089a055c04b0155053602596d88293012c77d4147809606b2002c04b0009050e025854c8283012c6cd41398096069a099c04b24fd049e025857c823b2604ae68978822b26c44b780bf1265044e20295ed07ad041e60f80bb13a5) (q (ReplayFast.packedGroup 6 0x124b5a840503be0d1c70d406f80ea02ec037411d84020552056c1df037e006c0da4099823a026424880ac804f0e24013423586fa009a118c37f004d015e02b8026845f0e04013405980b2009a113c449004d08561bd8026841b10f4013420b86e6009a104c441004d04ae234812a80c711dc031420788f2018a101c48100c5080623e806283ff11ec03141fb879e018a0f2c5c300c5071e11d81ec80cb01940e341e3ad9200da044c089043d066e1e38608810f13344f6401b803601942d4401b80ea006c0318185035600640f1869a8037021c00d810c810f021c0ef81e5004d03d6ad092c1280d021e0438065030a00940d54087833603d42d480750d36078c03180871ebd03d601b80f505ca03aa0f1c05b1e8e04340fd83df03c6019a0fdc1df1e8e043407582eb0586019a0f2c075069a386c02d41c9a31a16f48cd41c5811604642368094834713fc03240cb8272032a0b9d4f900c90576173810c80cb06ac02fc037030d013602684fd030d013602684fd006d013627e81aa806f0ed401b8027009a077c28e810108ce58dc32880c302ba048c067901500b2019402f934506a206dc88b877b07560d9a0aec51d006e58dc233865101860404013804d02fa4a840b9908300b2071201bd0370346079401b81fb27b2057401381010412230c0e48059211507ee0d1903700c66024982849a83cb272418c804d2e61078e17580ea80030004b8e41df8002515a0e8c0012db5041e000810683970004b9d4033800200ca0e4c0011219071e0008cf2838b000470441c380022aca0dac001142906ae0008cde830f00045704185800225fa0bcc0011be505ce00088d882bb0004726413d800242fa097c0012b4d048e00088b2824300043e3411d800257c208cc0011a45045e0008c1e821b00045fe410b800226da07ac00117a503ae0008bba81bf00045d040d38002303a05bc0011aad02b60008e7a8133000475640958002340a048c0011aa501e60008d1280eb000462c406f800227e2033c001129501960008a3280bf000454d405b8002184a028cd8500c501261e480628063026c069400d801a2dec1358b28801b09841328d948013098463d400795f609ac576400180ea014404a8009000213043a8800d00de01e42d58b81030e018c2f58027089a2242000c0950012000447c80950002012402d40018012025400085af2fb2018c0068009012a01440c380752b86042c17382f3000e01e40188b10800f060c69082df1a4900060008095001223e4000800900be082c003405f82460252000c09900c6017c00680670e7e1bb439a9265052e0254048831b00a2002408b8f69042e01e405b818729e2507c7c6806504b2000202fcf69001a019c39a9265012a0244028800900ea013403c805f0e9e204c173811d12f502560068075015a29a404a80ad00ce1cf42fc935d2c7e514a056c07500a20254004811701be03ac56b80ad01ea1a6a056c009022e01d4028809501be03ac0338ad7015a06dc00385eb0e7e1bb40dd827105260b9c58d8de31612098c03140ad80ce1cdc0c380f505ce02b405240f58b5e16a407a813481d716bc033873d0bf21cdc1ef8007036e061c075810d0b5204d408c89830d56158c0134119ac7e50fa086c2e7015a07fcbfe410b80ce1cf42fc85af0b5204d42a0963f2d1503ae2d781c50309037e02896928193007458b409581220024026807501910246048810b0b5e01d40288009012a2cbc1ef91cd01be061cae397d929c64acc0978062812b024400481c3165d024603a979d0216019c39e85f9012204d4b1f91cc8123042c033873d0bf24734b1f938680a302440288095013301d4534409580a201d400c91cc8123014402dc0750bd501460288f6900a20ed4048805b28a502469a4810c80b700241da80510a42066c02d852906163bcca54405b8eaa1cdc1018063040a161c9ae94532cca14a412d97d513ee0804a75927500b501461da805100325e7400c815d2b8d014602887550e7a17e408b80912c7e3bd2048d63b064501461da948302190126024820b0011012623e85c300125ad400480070eaa1cf42fc80750b5e0124bec8b81013216ac07540498012048c003400980a20254485400182f21d5439e865b012a0bd417583090d164efc3238121009201140008009038e07ea028c09500a204d41738d4080a3045c048811902e6014409e87550e6a499403a80950b5e06d41738d430356022a0dac7550e6a499404a85af0b521a6c0d5d7f704ea08d209ec0950312006409e971f166e36ea0b9c075012a3a9a09ec0951a82350cb1d8b0e823301d404a9695022e024408c8095046220f436c41198122042c033873d0bf202546c7963f1b21024604a96b1012a024400c9710812301440488075027a147404a81a3296e061c03190d711223a9a048c0952e2101d60d580670e7a17e403a8091036a0b9417682a12f3902460b980912d7e04620dac74b00ea06ac0b9806f2f3a06ac033873d0bf201d432c81b505ce58c45e641b5ac6233620b9c075027b0254b58404f9eba013a08bc095036a29640da863b039202440b984a30b5e009c08b95c514be02440b981b50b6e1cf439f85f90dda0b9c3bb8a6305e615042a384af094e125c29882ed0279072609681b502e616bc0138099089a019c39e873f0bf21bb417387772fb2) (ReplayFast.packedGroup 6 0x1a6c01a8a1b0ee601dc511816b085613ec27e8a2b14be04ec7c382e90dd21c740274083800200d404e8a2b010613ec5164083800204d4001845b0d3600d404e8a2b09fe297c0418f1b00ee288c20d816b085658c438e86c3040e4c0c78780d5020902760418f1b026a000403b8035144604ec0018083083605ac21595d927b60efc37c80630d92080ca0388f2806b0004001845b02d6020c03080d300b2106c2cf80770b7a231483983b901be039c97f80b1201a049c01a84fb0a3e07b495489bf03260bfa01ac001013a000c2de840900ee14146b9948f04d241c4823907b00220ce4b978035032a08ca06fc0010006020c0b585bd00b241e403080d3083601dc21593d90202141406f907b020e41bc2e98c110276009c7c386a6820f06b497d905f026a143483a41018002000c9ec85bd09f641ec4098c57189a03ae293813481bf310462281350a5241ea069c00109fe05cc0b580590006020c20d85bd09fa41e40698c45187a41ec2e98131038e41ba069c001000616f422d807701a641c41d9807881a701dc1d981a4810705ac04180590002000c2cf85bd085241d40fd83d3025636c2041c00101a6000c22d80830b7a158419a854f04f605f41dc40d580ee288c09d80a314563b14510408381aa02e4069813f029600040b780771446000c22d869b08561d2c51a8be101050356000816b0006116c34d859f016e1d2c51a8429280a124c0fd40d3800201dc067816b0006116c05b818d165502de0b8800080fb04a434d4077800205d405b818d0002000c2de856102ea01dc9ea850521520ee202fc50500fa017a068d4f9000102de000800302ea16f403b85611dda15240eb406580ca0942056c39d279d02a627d80008133220c13588ee80ff01fc0314095a04241cc098840f030500261328008812351e40a4408ba0de488c118921e810341bc8d981f7240901e606a800080cb36fc11a811480bf1f5c000405b8002122c11e401b8002120c0ba845d11b500060d5800100be006c02d405f830e020402f83b900f20192043d077245a08d491a407980020d7c01e8465118650cc02480990122493c11a908a80cb017c285401b891206bc0c34001830e000400d805b035e12340c24001830a00042e0805b02fa061a000c00105ce021c03c400183a206ac0c3801905ce000404580b700ca05e40e5811925863eda032c18700ca14fc17380b7000202a428581ab0032022c030806507be025405681c30a5a163c95384930406019a056c209014631241f581070d960a0485240a9830e019429f81ab0032209405640918132494a02dc091025e061c05480df0812034425180910b8251c4173810d01a603ac05d961100b503ae29081df233e016a06fc0910e96037a068c091007a034406fc2e7022d0346048815d01a21a04080809105ce06ac04893d901be0a1c70f92b881a3044c34280a909224c2402d40a98356061c05480810d3502a61738091830e06ac04080eb012a05cc048805b011606149f481c3015212fc29386c70202034403c803d038a044e024811c81a302fc222964b199a080c3f281de815317e4b1881c280ef023427e84fb0b3a000c0ba85bd07721224ae4827b039e0cd413d83b90912063477680770bba0cbc1d180d10332044c0ce80a8811b09742b085710b3a023497984f6822b48dc8b8846b2465042e019910a820f07ec1c940f1a43a08d490f403daa4e0614a93803d030d02ee10180c2810f02fc080408383f6018a040c019030901d6810914f0462452a037d07b246208d491c4037810e223a019d00d046a4432014c037006600a409184b50005010e173804a80530ed401b8033197a048ca7c945f00520bfc025830300861fba025c115014900a6019803702460b341988033006e048c166806f00060bec03a84b1009609cc10b825b006e00cc0828cbd024653e4a2f84a304025ad43f783670a52176c01490d1232a41ec0b0813700b23c2203ac0371ed101be19a8037006605c4091404b806e00cc12e8122806f02e42438d5b031200640a9803725ca005c1d88080806f02e401b8189090e356caf182010b7a02e401b804b00660da2025c0190312121c0a98d5b1556578c22d804b029a0ea404080170256019e0fd81548097006424385c50096509a01bc487017206240a980191ab6447c00b803725ca050a01bc4870172356c00c83b723f21a3c0a040338172120c0ba8033006e019c6ad818902a62aac08f975c80cf00cc0ba8037027900ce1d8810b017203c40da8175266204040838121017607640378075010600cc05c821d002642d4179806683b3042c05c80f102ea4cc49ec80ed0439042e05c810b096a459a085c175020202e4078933102164f6407684b50e61042e0ba8101017203c40da9331020e0834241810b096a100205dc0bb0219042e02483ef03b248f205dc0bb0215080619a80c304722c120dac1752662120c0c4815300260872078c0f102ea06240c240f182ea04040da82d5047603c41f7850b0a1208042d584f705560a9c0468fec81e34f64241817501724cc4bae804901e2076408f815283b3041c24c806e81e30764120902b01e240fa120c0b9046a03f4350423b817205d416a93310c0e004c15980ff093602e4998848302ea06d401f83ef024e080626c850a836b120c25b407582ea016c24186df03ca)))) (q (q (ReplayFast.packedGroup 6 0x34c023809500b2027c0189208813f08d40189206812b408483c906320e60c8420a81c8810f021c03a812d0472034425a8095013e09f406c80592576408420a9072813f034407d80f120dd025603a84b501a203ec2b084a3012a2cac06c906f228e4894884921f2312015c04f84150bda1c5a04ac0ab00e9021e0da807501a212d405a4075810e08cc04a8074810f021c9c84095810e4e4415e80f5012a050c10583b5029b0034507814d04ce297a0a1c0870466050c1544095812a482a0a1c08727220af414381a3039e0b2c4ff40f5810e4e4415e8233050e050c90482a90346073c16580f5236d050e1199237246a050c2b68287045e10340ff8499229612cc7f18062839707e42968ea4833f0044250808b04b1055604582b0810f08cc043854f076a01d2043c101057a08cc04382b50ac21414416964509c644b412241458522489a043c215010d03beb8481ca812b08c4831408b8022051409884eb210101d615d82410592068c02681430ada081c10a82cd03da01e46c0947f002203ec02d924501de074c045815500ea02545658299046202ec0cf9236859b0b2415d821507420a0e2b08282859707b456542c9857a0ad615d83b905960ad416481831b7a149c91c823120f50b2e10a835f0a090b2615a8e210412399215fc70924110aee15d82bd83f6050a15dd23d0576060c12082bd0d360bb40ef42bd892a3134176812685775b7c14381ec845f090405e41ff893207fc25b4215842a41cc1179228842b08541189070856f070416042b5850a00b4ba642a5856a0adc092823505490ade10a822f20d10ad683392110462484a153c49109324b6a134c2a704d1092602d8248838b006409d80a3038902660df89048007000c04c400980060022048c00301210236001879e8003023400040078006001a006c003001902d600180b48567000c6f242b180060cea157cc750001049609280008553000c53542a59d1e0002151c00310850a8600183f28437000c10d429f8006127214ec0031c9d0a6e00187fc8527000c58f429180062d62147c0031a650a361b88000850f34340004281949a000213fc003127d06c600181b084fb000c63b427980063f1a13bc0032d6109d6001979c84e7000c597427180062632131d5f90001098600188da84bb3d34000425980062c0206cc00301b1095e00187c884a3000cb76424b8006376a123c0031b1909069428000831f000c0c7423daace000211dc00326a508e69ad800084674b84000421d88b60002103c5a1000108062cf800083f7167400041e3800628e20efc0031b1107660018d8e83af000c4c741d18006265a0e5c00314dd072600197a6838f000c4c241c5800635aa0e1c003132507060018316836f000c6c341b580060c4a0c5c003031506460018190835f000c43941ad800621da0d5c00310f906660018bcc832b000c5e84193800628720c6c003179506260018bd4830f000c66d4185800626420bdc00310f505e60018d9482ef000c422417580062e2a0b8c00318f505be001827e82bb000c536414d800629c20a5c5bd0001050e2df8000827b000c568413780062c9a097c003102104ae0018b288253000c6ce41278006365a091c45d000104860018968823f000c525411d8006335a08cc00319b9045e0018cd8822b000c1738a1c8223000c9e1410d8006091a083c4e32d210406001827c804f089c09d802681f7000c18a40f5944a2a8c0e08a0681bf0eb40bb40abac5e427400085b909b202aa06ac003111605aa069c001085616f40e48c75046a462a05ec003239902ee0019722816f000c000827f240e16f490940af8932044a041c003292901de00182ce80c30004001935b1ca90066a7180038002000c2de8018809f14840a4404b817e03e2014c0bd000100968db91b5046a411a00cc01905ea01dc01280cf0052029402580d311ed00a61738018804b0004012818900ee000c23080290b720ee42468067006a013c0888ec51aba1fcc032403582560f4c0578428804b01840148025006901860278035866a09ec014c00100521584b4c4029800213f427f807706ce00a401a80b70ac2020c0e7948f02c6078c995817b1b7e0184128408386ce020a05bc00109fe01dc1b39419039e020e8da8061208d00d6000802909fe01dc0b981b7006a0dd405b83350ac202ec041849313d2121c0a140bb816e0cd42b0854b017502de00084ff02e600a40db803506ea01dc0c489e90ac2020c24985490175020e1b3922f20f2018602c81b2806b147403080348053000427f807706ce00dc3fd8fb1005246d4062851d006b50640bb877a8053000427e84ff039e2df483882772841006600080030b7a000403b8019019e00d40018461005205ac05b910b0106034e02c900c8107020c03b8662816f000403b8019019e00d40018461005205ac0418367201a13ec02c8a2d144a0276105910c8033000401a80770006118400c8487016e4d042b0814304f5020e000803500ee000c1d88460809f01840be40358002000c22d869b006a013c2e081e5146a124c2de8fbc809f0004001845b0d3600d404180770856013c1668a2302d6027406788f3020a00cc07a409d800213fc07d404f800200d4027800308b61a6c03b8a2302d610ac5158505027603d447981352bb20efc4ff82032d91013e000800308b6) (q (ReplayFast.packedGroup 6 0x15242a780330476106c00a9283039e008409c80232aaa2a5c01c808b0011005603a8053007a00141038acb057e0ae411a81ef008a00540b340338a9e15240d18053007a10240438041006501160308024808300141038051039e04e403e95548067015c02c8005052e01d42778acb22862a5c29a825301c2034cb4081e8805f00bc02087fa805f001c01e8005005e08d404387fb006603dc07e80452292042c07280cf250659e48da80670772068c2a4854f048a0aca033c23704e501160438075007a001403c83a5074201140728103006a019c88791132a0a438a022c05300ea02ac5954035800a081c03a810300ce00d40a84033810e01d401e8005040e034c03c83a1231e464c033846b006a458a017d2390066001c00294f7246e00f40178079000a01d4b17910d00a60d6c1b18f510ff607bc8f4402f834600f491480a1005e0ee2019c007000a53dc91b803d2472021c8c680ad245206cc017c02f010a59e408d810a805f058404b803d005e00cc067965f025a014c022839502fa01c4305822904a6083c8fd40ad810e463403a803d213a0d9c1d2910d005e4332043c23b00e902168658235219901f60028207262a159c1634065800a0a5c8a4910b21963cac8c54061a0e207dc903403980721842028c00516fa2eda004c191137e0022003c00700a201d4230856107ee0502028c07508c20144009806501fd014602880050ac2081c10f82b680a3014400281e902b50146002800700ea15842308207003a0a248fb814707da0502003c007007f1334282400780ea01440d1807d08c2001c2b0823b07724354244803f1d42018404282470a5a0ac2042c005040e02147aa83df16fa17fc0cd962d1ea6516a030d18d23261054892400780ea118403080510346021c0038129077206041af80a0800f021c030807d00a2068c24a800714bd021e030807d00a2068c472808711dd029e0e0828080c301440d18061106606b40ae805920f501f6028842703925cf40d18183039201f40c093f300ea14b411d919480fb01f40c181a311820ee4296835f00dd01f6230807480a3014403e88bb11c6021c468407d817a014403e81c9036e021e1058495246d01f603a846100a210ac03e80871546397c02c8181031e0aba043c2a7022501f60c791930302397c105923680a3060c74c8eaf11ba125455c800780b241e2002c00701ce0014065854f000e01d402681ed043a00f411d81a302e6029ca478d731596042c06987fb0176041407e807d20860142002c07501961584043800708360874100803d031e0ee408080e7000a35cca4780a11596009412887fb046e0aca043c0cb000e01d410e80e7016215840f7841b0726040400e81e70772063c01e84db1596021c11b81b50a0a37ac05640cb81da001a056c0a90bc607b45658a5f017601740a240a180ea063c06940478bd60f7c53440438e060bc41088203127900a6101821080130ac48744007801201340238043000e0444014803d077202841358101031e02a48318059046e0232050c04d07721234080818f0152338405040298012013402183b900ea010c004811108c2013405480290142148c12740a182de073c046897700b2411a014c0750086011c004800702221184054804d03f609ac2b081010052001483183ef239201640464055846a4822014c0430012013408083b90222001c0238075085609ac7ce817d036a073c9b58af704c5001e0048047008600a40f1804d02e205dc08083b900b21584831817d04ca001a014c009008e010c02a8019007a0724014809901b60164810402980ea011c245803d001201340fd80430ff60ee414780a91e52063c59583f1019605f401440558012011c02180550131027e0be8272813301342b083b9020202a40be808c80ab0f6c004804d008e010c2b083b9031e2cac054817d00aa00a612580a08013011c0218009077200a44ff81a30ac204b403a82170e2208441b381b320e20264c08814f284641b48654099a29241c4079910a8053010c00483b903da153c0b980fb033d00260048047091a0a0a004c0470ac200a40048101063207b4008817d05224abc0a692048013011c0f6856102fa004407d8075085605bc2508acb04b2095c28284e303b60024092805fa41208d49034047815a01d402380430322017c0d18099157e0fec39181eb01a600940088251056207cc098405f815a010c023805f00ea06441fd809f01a604040aa8250815b01d402380430322013405680a901aa2cac1fd872302022b2c12880d281ab1584054804d03f60ee424480d5019615dc11e40d58ff602d60808aca815b026404fcabf03cd026602181911656038a046c1cf018a0a7c8d6406183964b6a023c043008e1dbc0c88061019e02a480681a3020244140f687f6810f033c0c8810504a243a2023c0430322011c030c16901a9011e03a8461019e0644215806104a209c400c813b07d61b1c37b8169015a05aa021c07501a2048c04380cf008e02a4021808d045a1fec04a809921e50256083810a808701d40918087008602340b5404780ea048c043804705fe26fc08781a8811b01d40918087031605a2023c0750246021c0678047036a4422023c0d100ea048c0438047019e08e486e910d096a444c5958415021a08b2023d45f05fe0c0413c808d09e20062018c23900ea) (ReplayFast.packedGroup 6 0x640c48007005705ac012c059044e4232011c4e9007d008609e819304ca0164092401f80060062002c0032bce02fc2c8400381a2003402d800507fe1004001801e800b003402d800504c215cc01080050002090c1394021801a007e02d84b7000b192c006801f094600f402d80210ca20014024826f07fd00162518005004602ec02c903d2116060415381c88047124c84591a100b206040054021844a00b4052803d05ca072200fc4a3031d006e5dc82e50329001e006853326e2006c00f8021007a029468f8059041a001a010c1352702068c09a86d903b2006409d82272b76561a00fc52d0a661a4a00dc5332e3d004e09d8018801f0b9c08c400581f208b2001c00306be35f4b5c82490007000c1fa805b07463c0403f849b0185000e1fa805b0002279409f80630936063c09985490a0900060028003007a052c0078001009a03440c7801322ce433c00d817d25320a9410d82a9053e083405784e524a608d4927401b8006006c0c74013800a003c00180010296016c136400f800a000c000814b00b601341dc807704c20674ada823d04d22dd414e8407002629e2001c005009a02a400f814b04be0d9c15280210032001403b80d1009a052c011800f004a089c0b58003274e0bb470d81aa804b0014841805903ea000c8f382ab19a5003e0028077052e03443fd80bb044e492c669924d24a20aac15691e7001e30fa011c00501a202a4026814b004a008c56087fb1576089c29492508047008c151402594be237c011c059044e420a010c1b3038a09ac3908e11014638f200fc001013e007a007c2852496003c927401f800a063c242814b04c10076179812e802f016480a900b044e0a4a00ac2270031004e054825d22ce0f2c00097c915de0a72006c14b0009002e08a811e801301dc002400784164212002c0d100ea001c00285610a920522002c00d001202e400580070ac200542828013000a040400b801d0762007a002cb190009007e002828d00ea0d9c022823b165600da00ec075000a0a340e796910056085c11d83b1165600dc0324017800a081c0038239038206f41604015800e02a4002856100120a3400a84e3002e20b4506810109de002a00bc005000e0054271800b01520024146816f09de334400b80bf00b2204c10d9062802f002c0b78007047205ac14f88e9241246b444b81bb0a522de200ac0070152158400480b900ea10ac11d80151656005c416816f053e418c02a80b6802f001c0048005051a28340374015800e0034009c23901d1003600480b900160014003828d047201d42b0800d0152005c03680150026283411d84b102a5005e00e8005040e07a40b24015800e002c004800d09b201ba006d48f016a001414680751ae6523c28280170ac2007c05c820709e6022401280b3047604040308b2b002a00da004c075000e0014146800b0012003420980cf0ac204b484e8239219e08ec048803103820202006c005051a0254080808e801300240058005000e0a3403a8561105a033c08584e30122023a004c00b000a001c146816f0012003405480212cbe1c340f48aca801305bc26681cf00120164823824b037e284c831401182fa0d9a005c005000e0a343fd800b0a0a15840088105105a5dcc05f80cc8023001c03a80bb14be002c2b0850500220084055805d00dd00860b78239220a053404e82a880231584003804f00e9002e054800b01dd003603a816f05363e7488280ab00be418a005c005051a006400583bd001a01d409d842b2bb204d2006c07502761fec21580bf07ce1b1c37b93db26dd002e11c81fc800f020c0e080050ac2001c005800d057213cc002820700ea03040de400d800a081c0f084f68017070400380750476001410382c505161adc03a8099165658bc0028561009a081c03a80a902fe034c01283b902fa0aca004c16f0119001e0108009000e00f4019900d005e00240028033201a00840038297010e0ee481c8395091a002c83883a5006a3fec06e90208017002400380872072008401983b91fbe09ec831809b20f60934839802308122df4008813103825cbc006906f02be002a019c007000a008c01e80c92505008e0049047118a15840108075000e00f401180cf2cbe02ac05083b902fa083c13d81c120be418c83d906f1e4e065c10c809b02be0c8432f822102561434063402380420024003803d201a1414011802f941a41ea011c009201a008401183b90202055c14f9062804700840048007007a008c02383b8804741ec40980bf19a1008601080050346002403a80070812081c0118163039e1584462907320e2153c043907b20c6010481c809b049a106c83c803b02c22a5c11580110d4a5cba011c021034600240038023005e0314823402f834600f42b09071042200dc2a781a72f1d008e01081a30012001c01e802320e2411c0d985490a9e021c5659039152e08fc15940238012146c0d18561208e153c04390390566069c1224021800e001406481a30a7e002403a803d2c5e0d9cb4896810ac240341ca9047002a008415982132072037c0e0939103d2083c7fd9063159641bc12a8072804300f40d185611e3a084200ac841018a055c9f54009805e014c003800500120404053805300ea00f400282070836087c0088acb03ea041c02f4009800e001401780c900a601d401e82070346))) (q (ReplayFast.packedGroup 5 0x360018277000e0064068813b001204440df84d70df21afc54a806b05ea0b9cb5c80c3030e367cafe820303a1002e00b8007800a0024003800b02f2003400082f50386121c25b400b80060d9c13b80090026002c17a81c68017000c13b8019001209e40ee800a8027000c00c813b04e619240dc400787720014003804d03bd001e068804d000600640028009024e0bd40eb817b039a00a4be840058012004c00a8005000d005e29f8504800f0b9c08e400583460034002808307be005406880070ca220b41dc4007800600641138209000e06b200ac2ed0011001e0d184e9105a07c41854005801200140688922800b27fc00482ed003600540038009000a003400480170376009409740178012007400181a3001a05bc1138059002e4134b2f8deb03a9006e009800905e604da00ac00315ad004e00180190012012c0048111037e55dc37c86fb0d9219f414a855b02760fa2004c1110012004c008c0a90541002600680d10022002400a81a30036311200ac01501a2004462b801b800e05ac02c908c802b03ac29f800d004209ac27480110a0a486c075853f001a008413580150d360344008816f1fd620b42a1871b05e249944a696e71265005600a80eb0026068c00d40158026068c00f8011004205ac068801518ad007e00981a300220084003816b05ca2ee400ac26b0a8a3d72009c00929ce0082008c003002a05aa004c273001209d4008813500260b0c0414013800606940088021026a14a49ed937504450046001801301a205ac0018c11001a133402c822714d2194400890828013000c0b9804d00123044626813b0976007c0b582272736000c0b98c111e1e501c011401f800605cc0048c1102760084574802d26be52440344009809a0a84013858f001205ac02c820700420c7c00f813b044e506c0158f870df218bc36481091e1e0f8c06b81e528ca010a013c003000e12ec964874d0de6004c267402380522532010c0030046009c0c681a3032a05bc00c816b044e0082016c05902d5009e0018193003204ec011827f09ae1be4356816b00b2009a015c4bb000e082c2678fab09d9008e0688193042e0624011802b0346065400680a90332163c0038135097e150c38e871f0e3617e410286ef24ca42f4b1a9301299a17540ba820b02da07240d093ad07761a22015c189005e01340cc8007000600340c9802b003100a60f28028804700b40118199009a00b4017c189032a04d40018019031a04ec70d4023831a096c0118195000605ac28e818d03260064006813b00b2089c328908301865a441b383ab2f1d00b60c980a9005a0662011c53f004500b60688003001a) (q (ReplayFast.packedGroup 2 0xb9c08b4001800614fc0038505000209cc005817d00f63f7c20980928017002417a82e70241001e0018277003204ec0048111037e135c37c86c9000e002cabf83848017000c0048019017e06ba003c00304ee001c00c80d1027600240058111037e2a5403581dd01720bd4000800d0b9a05640c28d9f0361) (ReplayFast.packedGroup 0 0x14008800905da00240008003009a003a001c0050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37215 : (runProg 6 (evenMask 217) (s37215,get4 s37215 0) p37215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have good : Claims4 f s37215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4761 u76 76) u84 84),(R Z6731 u68 68),(R u1 Z3 1)⟩,⟨Z1023,(R Z5060 u84 84),(R Z7682 u111 111),Z1023⟩,⟨Z2185,(R Z5373 u90 90),Z2185,Z2185⟩,⟨Z3351,Z5726,Z3351,Z3351⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4836 u76 76),(R (R Z6855 u68 68) u119 119),(R (R Z296 u69 69) u72 72)⟩,⟨Z1235,(R (R Z5136 u84 84) u100 100),Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z5446 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3574,(R Z5819 u117 117),Z3574,Z3574⟩⟩,⟨⟨Z561,(R Z4912 u84 84),(R Z7104 u111 111),Z561⟩,⟨Z1560,(R Z5222 u93 93),Z1560,Z1560⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z5538 u93 93) u117 117),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3787,(R Z6080 u101 101),Z3787,Z3787⟩⟩,⟨⟨Z777,(R Z4978 u93 93),(R Z7413 u28 28),Z777⟩,⟨Z1833,(R Z5309 u117 117),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5623,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4211,Z6416,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4782 u76 76),(R (R Z6754 u28 28) u68 68),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5077 u84 84) u90 90),(R (R Z7735 u28 28) u101 101),Z1082⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z5389 u90 90),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3413,Z5758,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),(R Z4857 u76 76),Z6893,(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5158 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2427 u39 39),Z5470,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3647,Z5845,Z3647,Z3647⟩⟩,⟨⟨Z625,Z4929,Z7184,Z625⟩,⟨Z1614,Z5238,Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z5556 u93 93),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3829,Z6176,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z828 1),(R Z4996 u100 100),(R Z7483 u111 111),(R u1 Z828 1)⟩,⟨(R u104 Z1961 104),(R Z5325 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3048 121),(R (R Z5659 u100 100) u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4301 u90 90),Z6502,(R Z4301 u90 90),(R Z4301 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4798 u76 76) u90 90),(R Z6793 u68 68),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R Z5095 u84 84),(R (R (R Z7767 u28 28) u111 111) u119 119),(R Z1126 u94 94)⟩,⟨Z2253,(R Z5405 u90 90),Z2253,Z2253⟩,⟨Z3471,Z5778,Z3471,Z3471⟩⟩,⟨⟨Z459,(R Z4873 u76 76),Z6955,Z459⟩,⟨Z1388,(R Z5182 u84 84),Z1388,Z1388⟩,⟨(R u121 Z2535 121),Z5496,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,(R Z5968 u68 68),Z3707,Z3707⟩⟩,⟨⟨Z680,(R Z4945 u90 90),Z7234,Z680⟩,⟨(R u65 Z1694 65),Z5261,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z5573 u93 93) u117 117),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3864,(R Z6256 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z882,(R Z5017 u117 117),Z7542,Z882⟩,⟨(R u57 Z2091 57),(R Z5341 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z5678 u100 100),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4411 u93 93),Z6570,(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4817 u76 76) u93 93),(R Z6825 u68 68),Z165⟩,⟨Z1193,(R (R Z5113 u84 84) u93 93),Z1193,Z1193⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5421 u93 93),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3519,Z5797,Z3519,Z3519⟩⟩,⟨⟨Z518,(R Z4892 u76 76),Z7049,Z518⟩,⟨Z1461,(R Z5203 u90 90),Z1461,Z1461⟩,⟨(R u116 Z2599 116),(R Z5520 u93 93),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3754,(R (R Z6008 u68 68) u101 101),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z714 7),(R Z4962 u117 117),(R Z7289 u119 119),(R u7 Z714 7)⟩,⟨Z1756,Z5286,Z1756,Z1756⟩,⟨(R u121 Z2950 121),(R Z5591 u100 100),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4019 u76 76),Z6336,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z942,Z5037,(R (R Z7596 u28 28) u119 119),Z942⟩,⟨Z2151,(R (R Z5357 u90 90) u100 100),Z2151,Z2151⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z5701 u100 100),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,⟨(R Z4740 u76 76),(R Z6658 u101 101),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4766 u76 76) u84 84),(R Z6735 u68 68),(R u1 Z10 1)⟩,⟨Z1046,(R Z5065 u84 84),(R (R Z7690 u28 28) u99 99),Z1046⟩,⟨Z2189,(R Z5377 u90 90),Z2189,Z2189⟩,⟨Z3359,Z5731,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4840 u76 76) u100 100),(R (R Z6870 u68 68) u101 101),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R Z5143 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z5452 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3603,Z5827,Z3603,Z3603⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4917 u84 84) u117 117),(R Z7128 u28 28),(R Z571 u28 28)⟩,⟨Z1574,(R Z5226 u93 93),Z1574,Z1574⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z5543 u93 93),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3803,Z6104,Z3803,Z3803⟩⟩,⟨⟨Z800,Z4982,(R Z7444 u28 28),Z800⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5313 u90 90) u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z3020 57),Z5633,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4255 u90 90),Z6436,(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4786 u76 76) u90 90),(R Z6760 u68 68),(R u1 Z37 1)⟩,⟨(R Z1099 u54 54),(R (R Z5081 u84 84) u90 90),(R (R Z7741 u28 28) u99 99),(R Z1099 u54 54)⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R Z5393 u90 90) u117 117),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3425,Z5762,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R Z4861 u76 76),(R Z6898 u111 111),(R u65 Z418 65)⟩,⟨Z1370,(R Z5163 u84 84),Z1370,Z1370⟩,⟨(R (R Z2477 u46 46) u64 64),Z5474,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3654,(R Z5849 u117 117),Z3654,Z3654⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4933 u117 117),Z7198,(R (R Z650 u69 69) u93 93)⟩,⟨Z1638,Z5242,Z1638,Z1638⟩,⟨Z2827,(R Z5560 u93 93),Z2827,Z2827⟩,⟨Z3833,(R Z6196 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R Z5000 u100 100),(R Z7502 u28 28),(R u65 Z847 65)⟩,⟨(R u104 Z1966 104),(R (R Z5329 u90 90) u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3058 121),(R Z5664 u100 100),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4311 u90 90),(R Z6524 u111 111),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4803 u76 76),(R Z6798 u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5101 u84 84),(R Z7791 u111 111),(R u7 Z1135 7)⟩,⟨Z2257,(R Z5409 u90 90),Z2257,Z2257⟩,⟨Z3498,Z5782,Z3498,Z3498⟩⟩,⟨⟨Z484,(R Z4877 u76 76),Z6988,Z484⟩,⟨Z1392,(R Z5191 u84 84),Z1392,Z1392⟩,⟨(R u121 Z2548 121),(R Z5505 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z5976 u68 68),Z3713,Z3713⟩⟩,⟨⟨Z689,(R Z4949 u90 90),(R Z7249 u28 28),Z689⟩,⟨Z1713,Z5271,Z1713,Z1713⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z5579 u93 93),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨Z3880,Z6280,Z3880,Z3880⟩⟩,⟨⟨Z897,Z5021,(R Z7563 u119 119),Z897⟩,⟨(R u121 Z2115 121),(R Z5345 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),(R Z5684 u100 100),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4539 u117 117),(R Z6600 u119 119),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4821 u76 76) u93 93),(R (R Z6832 u68 68) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1198,(R Z5117 u84 84),Z1198,Z1198⟩,⟨Z2295,(R Z5425 u93 93),Z2295,Z2295⟩,⟨Z3525,Z5801,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4898 u76 76) u117 117),(R Z7072 u28 28),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5207 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2613,(R (R Z5524 u93 93) u100 100),Z2613,Z2613⟩,⟨Z3759,(R (R Z6020 u68 68) u111 111),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),(R Z4966 u93 93),Z7316,(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5291,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2954 121),(R Z5597 u100 100),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4071,Z6356,Z4071,Z4071⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5041,(R Z7614 u99 99),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5361 u90 90) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,(R Z5706 u100 100),Z3319,Z3319⟩,⟨(R Z4744 u76 76),(R Z6692 u111 111),(R Z4744 u76 76),(R Z4744 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4771 u76 76),(R Z6740 u68 68),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5069 u84 84) u117 117),(R Z7705 u99 99),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2200,(R Z5381 u90 90),Z2200,Z2200⟩,⟨Z3376,Z5740,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4845 u76 76) u100 100) u117 117),Z6885,(R u7 Z335 7)⟩,⟨(R u30 Z1294 30),(R Z5148 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2402,Z5456,Z2402,Z2402⟩,⟨Z3613,(R Z5832 u117 117),Z3613,Z3613⟩⟩,⟨⟨Z605,(R Z4921 u90 90),(R Z7133 u28 28),Z605⟩,⟨Z1586,(R Z5230 u93 93),Z1586,Z1586⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5548 u93 93),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3809,Z6120,Z3809,Z3809⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4987 u117 117),(R Z7449 u28 28),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1894 u39 39),(R Z5317 u90 90),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u57 Z3030 57),Z5640,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4267 u90 90) u100 100),(R Z6456 u28 28),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4790 u76 76) u90 90),(R Z6775 u68 68),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5085 u84 84) u90 90),(R (R Z7747 u28 28) u119 119),Z1108⟩,⟨Z2245,(R Z5397 u90 90),Z2245,Z2245⟩,⟨Z3437,Z5767,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z427 65),(R Z4865 u76 76),Z6906,(R u65 Z427 65)⟩,⟨Z1375,(R Z5171 u84 84),Z1375,Z1375⟩,⟨(R u104 Z2491 104),Z5479,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3663,(R Z5858 u117 117),Z3663,Z3663⟩⟩,⟨⟨Z654,(R Z4937 u90 90),(R Z7205 u28 28),Z654⟩,⟨(R (R Z1655 u94 94) u128 128),Z5246,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2834,(R Z5564 u93 93),Z2834,Z2834⟩,⟨Z3840,Z6220,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z854 65),Z5007,Z7518,(R u65 Z854 65)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5333 u90 90) u93 93),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5669 u100 100),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4371 u93 93),(R Z6540 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨Z157,(R Z4807 u76 76),(R (R Z6808 u28 28) u68 68),Z157⟩,⟨(R u7 Z1143 7),(R (R Z5105 u84 84) u93 93),(R Z7814 u119 119),(R u7 Z1143 7)⟩,⟨Z2261,(R (R Z5413 u90 90) u117 117),Z2261,Z2261⟩,⟨Z3505,Z5787,Z3505,Z3505⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4883 u76 76),(R (R Z7000 u28 28) u119 119),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5195 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5512 u93 93),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3719,(R Z5988 u68 68),Z3719,Z3719⟩⟩,⟨⟨(R Z699 u94 94),(R Z4954 u100 100),(R (R Z7254 u28 28) u111 111),(R Z699 u94 94)⟩,⟨Z1726,Z5278,Z1726,Z1726⟩,⟨(R u57 Z2939 57),(R (R Z5583 u93 93) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3884,Z6304,Z3884,Z3884⟩⟩,⟨⟨(R Z913 u84 84),Z5026,(R Z7581 u99 99),(R Z913 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5349 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,(R Z5688 u100 100),Z3211,Z3211⟩,⟨Z4691,(R Z6626 u119 119),Z4691,Z4691⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4825 u76 76) u93 93),(R (R Z6840 u28 28) u68 68),Z269⟩,⟨Z1205,(R Z5122 u84 84),Z1205,Z1205⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5429 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,(R Z5807 u117 117),Z3546,Z3546⟩⟩,⟨⟨Z547,(R Z4904 u84 84),Z7084,Z547⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5212,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2637 u52 52),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z6032,Z3775,Z3775⟩⟩,⟨⟨Z762,(R Z4970 u93 93),(R (R Z7355 u28 28) u99 99),Z762⟩,⟨(R Z1764 u100 100),Z5297,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2958 121),Z5607,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4123 u84 84),(R Z6376 u99 99),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z971,(R Z5052 u117 117),(R Z7629 u119 119),Z971⟩,⟨Z2166,(R Z5365 u90 90),Z2166,Z2166⟩,⟨Z3323,Z5710,Z3323,Z3323⟩,⟨(R Z4748 u76 76),(R Z6715 u68 68),(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4776 u76 76),(R Z6749 u68 68),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5073 u84 84) u90 90),(R Z7727 u111 111),Z1077⟩,⟨Z2212,(R Z5385 u90 90),Z2212,Z2212⟩,⟨Z3385,Z5753,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z340 7),(R Z4849 u76 76),Z6889,(R u7 Z340 7)⟩,⟨Z1358,(R Z5152 u84 84),Z1358,Z1358⟩,⟨Z2413,Z5465,Z2413,Z2413⟩,⟨Z3641,Z5838,Z3641,Z3641⟩⟩,⟨⟨Z618,(R Z4925 u100 100),(R Z7154 u99 99),Z618⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R Z5234 u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R u126 Z2809 126),(R Z5552 u93 93),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3825,Z6138,Z3825,Z3825⟩⟩,⟨⟨(R u1 Z821 1),(R Z4991 u100 100),Z7464,(R u1 Z821 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5321 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R Z5648 u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4283 u90 90),(R Z6484 u111 111),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4794 u76 76) u90 90),(R (R Z6783 u28 28) u68 68),(R u65 Z67 65)⟩,⟨Z1118,(R Z5089 u84 84),(R (R (R Z7753 u28 28) u99 99) u119 119),Z1118⟩,⟨Z2249,(R Z5401 u90 90),Z2249,Z2249⟩,⟨Z3446,Z5772,Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z4869 u76 76),Z6928,Z440⟩,⟨Z1381,(R Z5178 u84 84),Z1381,Z1381⟩,⟨Z2507,Z5487,Z2507,Z2507⟩,⟨Z3671,(R Z5956 u68 68),Z3671,Z3671⟩⟩,⟨⟨(R u30 Z664 30),(R Z4941 u90 90),(R Z7217 u28 28),(R u30 Z664 30)⟩,⟨(R u1 Z1663 1),(R (R Z5254 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2848 u39 39),(R (R Z5568 u93 93) u117 117),(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3860,Z6240,Z3860,Z3860⟩⟩,⟨⟨Z866,Z5012,(R Z7527 u28 28),Z866⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R (R Z5337 u90 90) u93 93),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u116 Z3105 116),(R Z5673 u100 100),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4391 u93 93),(R Z6554 u28 28),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4813 u76 76) u93 93),(R Z6814 u68 68),Z161⟩,⟨(R u7 Z1149 7),(R (R Z5109 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2271,(R Z5417 u90 90),Z2271,Z2271⟩,⟨Z3510,(R Z5792 u117 117),Z3510,Z3510⟩⟩,⟨⟨Z500,(R Z4887 u76 76),Z7040,Z500⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5199 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z2589 116),(R Z5516 u93 93),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3735,(R Z5998 u68 68),Z3735,Z3735⟩⟩,⟨⟨(R Z704 u94 94),Z4958,(R Z7274 u99 99),(R Z704 u94 94)⟩,⟨Z1743,Z5282,Z1743,Z1743⟩,⟨(R u57 Z2946 57),(R Z5587 u100 100),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3979 u76 76) u84 84),Z6318,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨Z917,Z5031,(R (R Z7590 u28 28) u99 99),Z917⟩,⟨Z2131,(R (R Z5353 u90 90) u100 100),Z2131,Z2131⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5692 u100 100),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4736 u76 76),(R (R Z6642 u99 99) u111 111),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨Z292,(R Z4832 u76 76),(R (R (R Z6845 u28 28) u68 68) u111 111),Z292⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5128 u84 84) u100 100),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2347 u101 101) u111 111),Z5438,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3568,(R Z5812 u117 117),Z3568,Z3568⟩⟩,⟨⟨Z553,(R Z4908 u84 84),Z7096,Z553⟩,⟨(R u30 Z1521 30),(R Z5218 u117 117),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u116 Z2693 116),(R Z5532 u93 93),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3782,Z6056,Z3782,Z3782⟩⟩,⟨⟨Z773,(R Z4974 u93 93),Z7400,Z773⟩,⟨(R Z1791 u39 39),(R Z5303 u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2962 121),Z5616,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4135 u84 84) u93 93),Z6404,(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5056,(R Z7644 u28 28),(R (R Z992 u28 28) u52 52)⟩,⟨Z2175,(R (R Z5369 u90 90) u117 117),Z2175,Z2175⟩,⟨Z3335,Z5717,Z3335,Z3335⟩,⟨(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z6720 u68 68),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4762 u76 76) u84 84),(R Z6732 u68 68),(R u1 Z5 1)⟩,⟨Z1032,(R (R Z5061 u84 84) u100 100),(R Z7684 u119 119),Z1032⟩,⟨Z2186,(R Z5374 u90 90),Z2186,Z2186⟩,⟨Z3352,Z5727,Z3352,Z3352⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4837 u76 76),(R Z6859 u68 68),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R Z5138 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2386 126),(R Z5447 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,Z5820,Z3575,Z3575⟩⟩,⟨⟨Z564,(R Z4913 u84 84),Z7114,Z564⟩,⟨Z1566,(R (R Z5223 u93 93) u100 100),Z1566,Z1566⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z5540 u93 93),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3789,Z6086,Z3789,Z3789⟩⟩,⟨⟨Z779,(R Z4979 u100 100),(R Z7416 u99 99),Z779⟩,⟨(R (R Z1839 u40 40) u52 52),Z5310,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5624,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4231,Z6420,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4783 u76 76),(R Z6755 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u30 Z1087 30),(R (R Z5078 u84 84) u90 90),(R Z7737 u28 28),(R u30 Z1087 30)⟩,⟨(R Z2238 u111 111),(R Z5390 u90 90),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3415,Z5759,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R Z4858 u76 76),(R Z6894 u99 99),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z5159 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2454,Z5471,Z2454,Z2454⟩,⟨Z3649,Z5846,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z4930,Z7188,(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u30 Z1620 30),Z5239,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2818 126),(R Z5557 u93 93),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3830,Z6180,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z840 65),(R Z4997 u100 100),(R Z7491 u28 28),(R u65 Z840 65)⟩,⟨(R u104 Z1962 104),(R Z5326 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3055 121),(R Z5660 u100 100),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4303 u90 90),(R Z6506 u99 99),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4799 u76 76) u93 93),(R Z6794 u68 68),(R Z87 u68 68)⟩,⟨(R Z1127 u94 94),(R Z5096 u84 84),Z7772,(R Z1127 u94 94)⟩,⟨Z2254,(R Z5406 u90 90),Z2254,Z2254⟩,⟨Z3472,(R Z5779 u117 117),Z3472,Z3472⟩⟩,⟨⟨Z460,(R Z4874 u76 76),(R Z6961 u28 28),Z460⟩,⟨Z1389,(R (R Z5183 u84 84) u117 117),Z1389,Z1389⟩,⟨(R u121 Z2541 121),Z5500,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z5970 u68 68),Z3708,Z3708⟩⟩,⟨⟨Z682,(R Z4946 u90 90),(R Z7238 u28 28),Z682⟩,⟨(R u65 Z1695 65),Z5266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5574 u93 93),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3866,Z6260,Z3866,Z3866⟩⟩,⟨⟨Z885,Z5018,(R Z7543 u111 111),Z885⟩,⟨(R u57 Z2093 57),(R Z5342 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5679 u100 100),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4415 u93 93),(R Z6576 u99 99),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4818 u76 76) u93 93),(R (R Z6829 u28 28) u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,(R (R Z5114 u84 84) u93 93),Z1194,Z1194⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5422 u93 93),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3521,(R Z5798 u117 117),Z3521,Z3521⟩⟩,⟨⟨Z519,(R Z4893 u76 76),(R Z7058 u28 28),Z519⟩,⟨(R Z1473 u61 61),(R (R Z5204 u90 90) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u116 Z2602 116),(R (R Z5521 u93 93) u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3756,(R Z6014 u68 68),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),Z4963,(R Z7297 u28 28),(R u7 Z716 7)⟩,⟨Z1757,Z5287,Z1757,Z1757⟩,⟨(R u121 Z2951 121),(R (R Z5594 u100 100) u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4055,(R Z6340 u111 111),Z4055,Z4055⟩⟩,⟨⟨Z943,(R Z5038 u117 117),Z7601,Z943⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5358 u90 90) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R Z5702 u100 100) u117 117),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,⟨(R Z4741 u76 76),(R (R Z6664 u101 101) u111 111),(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4767 u76 76) u84 84),(R Z6737 u68 68),(R u1 Z13 1)⟩,⟨Z1047,(R Z5066 u84 84),(R Z7693 u28 28),Z1047⟩,⟨Z2194,(R (R Z5378 u90 90) u117 117),Z2194,Z2194⟩,⟨Z3372,Z5732,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4841 u76 76) u100 100),(R (R Z6878 u68 68) u111 111),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R (R Z5144 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),(R Z5453 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R Z5828 u117 117),Z3609,Z3609⟩⟩,⟨⟨(R Z572 u28 28),(R Z4918 u84 84),(R Z7129 u28 28),(R Z572 u28 28)⟩,⟨Z1577,(R Z5227 u93 93),Z1577,Z1577⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z5544 u93 93),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3805,Z6108,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z4984,(R Z7445 u28 28),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1876,(R Z5314 u90 90),Z1876,Z1876⟩,⟨(R u57 Z3021 57),Z5636,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z6440 u111 111),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4787 u76 76) u90 90) u100 100),(R (R Z6761 u68 68) u111 111),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5082 u84 84) u90 90),(R (R Z7742 u28 28) u101 101),Z1103⟩,⟨Z2242,(R Z5394 u90 90),Z2242,Z2242⟩,⟨Z3427,(R Z5764 u117 117),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R Z4862 u76 76),(R Z6900 u119 119),(R u65 Z421 65)⟩,⟨Z1372,(R Z5167 u84 84),Z1372,Z1372⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5475,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3656,Z5851,Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z4934,Z7202,(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1640,(R Z5243 u117 117),Z1640,Z1640⟩,⟨Z2829,(R Z5561 u93 93),Z2829,Z2829⟩,⟨Z3835,Z6200,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R Z5001 u100 100),Z7508,(R u65 Z849 65)⟩,⟨Z1968,(R (R Z5330 u90 90) u93 93),Z1968,Z1968⟩,⟨(R u121 Z3059 121),(R Z5665 u100 100),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4313 u93 93),(R Z6532 u119 119),(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4804 u76 76),(R (R Z6799 u68 68) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5102 u84 84) u93 93),(R Z7799 u99 99),(R u7 Z1137 7)⟩,⟨Z2258,(R Z5410 u90 90),Z2258,Z2258⟩,⟨Z3500,(R Z5783 u117 117),Z3500,Z3500⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4879 u76 76) u117 117),(R Z6993 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,(R Z5192 u84 84),Z1393,Z1393⟩,⟨(R Z2556 u117 117),(R (R Z5509 u93 93) u100 100),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,(R Z5980 u68 68),Z3715,Z3715⟩⟩,⟨⟨Z691,(R Z4950 u90 90),(R (R Z7250 u28 28) u99 99),Z691⟩,⟨Z1723,Z5274,Z1723,Z1723⟩,⟨(R u116 Z2917 116),(R Z5580 u93 93),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z3881,(R Z6284 u111 111),Z3881,Z3881⟩⟩,⟨⟨Z909,Z5022,(R Z7568 u28 28),Z909⟩,⟨(R u121 Z2117 121),(R Z5346 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z5685 u100 100),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4633 u117 117),(R Z6602 u99 99),(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z6835 u68 68),Z247⟩,⟨Z1200,(R Z5118 u84 84),Z1200,Z1200⟩,⟨Z2310,(R Z5426 u93 93),Z2310,Z2310⟩,⟨Z3528,Z5802,Z3528,Z3528⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4900 u76 76) u117 117),Z7074,(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5208 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2632,(R (R Z5525 u93 93) u100 100),Z2632,Z2632⟩,⟨Z3760,(R (R Z6026 u68 68) u119 119),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4967 u93 93) u100 100),(R Z7322 u28 28),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),Z5292,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2955 121),Z5602,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4083,Z6360,Z4083,Z4083⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5046,(R (R Z7615 u99 99) u111 111),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5362 u90 90) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3320,(R Z5707 u100 100),Z3320,Z3320⟩,⟨(R Z4745 u76 76),(R Z6700 u119 119),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4772 u76 76) u100 100),(R (R Z6741 u68 68) u99 99),(R u1 Z17 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5070 u84 84),Z7708,(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2202,(R Z5382 u90 90),Z2202,Z2202⟩,⟨Z3378,Z5741,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4846 u76 76) u100 100),Z6886,(R u7 Z336 7)⟩,⟨(R u30 Z1305 30),(R Z5149 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2404,Z5458,Z2404,Z2404⟩,⟨Z3616,(R Z5834 u117 117),Z3616,Z3616⟩⟩,⟨⟨Z606,Z4922,(R (R Z7134 u28 28) u111 111),Z606⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5231 u93 93) u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5549 u93 93),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3821,Z6124,Z3821,Z3821⟩⟩,⟨⟨Z811,Z4988,(R (R Z7450 u28 28) u111 111),Z811⟩,⟨(R Z1897 u39 39),(R Z5318 u90 90),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z3031 57),Z5642,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4271 u90 90),Z6460,(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4791 u76 76) u90 90),(R Z6779 u68 68),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5086 u84 84) u90 90),(R (R (R Z7748 u28 28) u99 99) u101 101),Z1112⟩,⟨Z2246,(R Z5398 u90 90),Z2246,Z2246⟩,⟨Z3439,Z5768,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z428 65),(R Z4866 u76 76),Z6913,(R u65 Z428 65)⟩,⟨Z1377,(R Z5172 u84 84),Z1377,Z1377⟩,⟨(R u104 Z2495 104),Z5480,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3666,Z5868,Z3666,Z3666⟩⟩,⟨⟨Z657,(R (R Z4938 u90 90) u93 93),Z7211,Z657⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5248 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2836,(R Z5565 u93 93),Z2836,Z2836⟩,⟨Z3854,(R Z6224 u111 111),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),(R Z5008 u117 117),(R Z7522 u28 28),(R u65 Z856 65)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5334 u90 90) u93 93),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5670 u100 100),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4379 u93 93),(R (R Z6542 u28 28) u99 99),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨Z158,(R Z4808 u76 76),(R Z6809 u68 68),Z158⟩,⟨(R u7 Z1145 7),(R (R Z5106 u84 84) u93 93),(R (R Z7827 u99 99) u111 111),(R u7 Z1145 7)⟩,⟨Z2262,(R (R Z5414 u90 90) u117 117),Z2262,Z2262⟩,⟨Z3506,Z5788,Z3506,Z3506⟩⟩,⟨⟨(R Z491 u90 90),(R Z4884 u76 76),(R Z7031 u111 111),(R Z491 u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5196 u90 90) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5513 u93 93),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3722,(R (R Z5990 u28 28) u68 68),Z3722,Z3722⟩⟩,⟨⟨(R Z701 u94 94),Z4955,(R (R Z7256 u28 28) u119 119),(R Z701 u94 94)⟩,⟨Z1729,Z5279,Z1729,Z1729⟩,⟨(R u57 Z2940 57),(R Z5584 u93 93),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,Z6308,Z3885,Z3885⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5027,Z7584,(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2125 121),(R Z5350 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R (R Z5689 u100 100) u117 117),Z3231,Z3231⟩,⟨(R (R Z4733 u76 76) u84 84),(R Z6628 u119 119),(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z270,(R Z4827 u76 76),(R (R (R Z6841 u28 28) u68 68) u99 99),Z270⟩,⟨Z1206,(R (R Z5123 u84 84) u117 117),Z1206,Z1206⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5431 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z5808,Z3547,Z3547⟩⟩,⟨⟨Z548,(R (R Z4905 u84 84) u90 90),(R Z7085 u28 28),Z548⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5213,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 Z2643 116),(R (R Z5529 u93 93) u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3776,Z6040,Z3776,Z3776⟩⟩,⟨⟨Z765,(R Z4971 u93 93),(R Z7358 u28 28),Z765⟩,⟨Z1773,Z5300,Z1773,Z1773⟩,⟨(R u121 Z2959 121),Z5610,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4125 u84 84) u90 90),(R Z6380 u101 101),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨Z973,(R Z5053 u117 117),(R Z7633 u28 28),Z973⟩,⟨Z2167,(R Z5366 u90 90),Z2167,Z2167⟩,⟨Z3326,Z5714,Z3326,Z3326⟩,⟨(R Z4749 u76 76),(R Z6716 u68 68),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4777 u76 76),(R Z6750 u68 68),(R u65 Z23 65)⟩,⟨(R u30 Z1078 30),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z7729 u119 119),(R u30 Z1078 30)⟩,⟨Z2219,(R (R Z5386 u90 90) u117 117),Z2219,Z2219⟩,⟨Z3386,Z5754,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z342 7),(R Z4850 u76 76),Z6890,(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),(R Z5155 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2417,Z5466,Z2417,Z2417⟩,⟨Z3642,Z5842,Z3642,Z3642⟩⟩,⟨⟨Z620,Z4926,(R Z7159 u101 101),Z620⟩,⟨Z1606,(R Z5235 u100 100),Z1606,Z1606⟩,⟨(R u126 Z2812 126),(R Z5553 u93 93),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3826,(R Z6148 u101 101),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z823 1),(R Z4992 u100 100),(R Z7470 u99 99),(R u1 Z823 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5322 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3045 121),(R Z5649 u117 117),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4291 u90 90),(R Z6492 u119 119),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z6785 u68 68),(R u65 Z68 65)⟩,⟨Z1121,(R Z5091 u84 84),(R (R Z7755 u28 28) u101 101),Z1121⟩,⟨Z2250,(R Z5402 u90 90),Z2250,Z2250⟩,⟨Z3447,Z5773,Z3447,Z3447⟩⟩,⟨⟨Z452,(R Z4870 u76 76),(R Z6936 u28 28),Z452⟩,⟨Z1384,(R (R Z5179 u84 84) u117 117),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z5488,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3672,(R Z5958 u68 68),Z3672,Z3672⟩⟩,⟨⟨(R u30 Z666 30),(R Z4942 u90 90),Z7223,(R u30 Z666 30)⟩,⟨(R u1 Z1666 1),(R Z5255 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2849 u39 39),(R Z5569 u93 93),(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3861,Z6244,Z3861,Z3861⟩⟩,⟨⟨Z875,Z5013,(R (R Z7528 u28 28) u111 111),Z875⟩,⟨Z2083,(R (R Z5338 u90 90) u93 93),Z2083,Z2083⟩,⟨(R u116 Z3106 116),(R Z5674 u100 100),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4399 u93 93),(R Z6556 u28 28),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4814 u76 76) u93 93) u100 100),(R (R Z6817 u68 68) u119 119),Z162⟩,⟨Z1182,(R (R Z5110 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2274,(R Z5418 u93 93),Z2274,Z2274⟩,⟨Z3512,Z5794,Z3512,Z3512⟩⟩,⟨⟨Z503,(R Z4888 u76 76),Z7042,Z503⟩,⟨(R u30 Z1449 30),(R Z5200 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u116 Z2590 116),(R (R Z5517 u93 93) u117 117),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3737,(R Z6000 u68 68),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z707 7),Z4959,(R (R Z7275 u99 99) u111 111),(R u7 Z707 7)⟩,⟨Z1744,Z5283,Z1744,Z1744⟩,⟨(R u57 Z2947 57),(R Z5588 u100 100),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z6322 u99 99),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨Z926,Z5033,(R (R Z7591 u28 28) u101 101),Z926⟩,⟨Z2136,(R (R Z5354 u90 90) u100 100),Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z5696 u100 100),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R (R Z4737 u76 76) u93 93),(R (R Z6644 u99 99) u111 111),(R (R Z4737 u76 76) u93 93),(R (R Z4737 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z293,(R Z4833 u76 76),(R (R (R Z6847 u28 28) u68 68) u119 119),Z293⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5131 u84 84) u100 100),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2377 126),Z5440,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3569,Z5816,Z3569,Z3569⟩⟩,⟨⟨Z555,(R (R Z4909 u84 84) u100 100),(R Z7097 u28 28),Z555⟩,⟨Z1553,Z5219,Z1553,Z1553⟩,⟨(R u116 Z2694 116),(R Z5533 u93 93),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3783,Z6060,Z3783,Z3783⟩⟩,⟨⟨Z774,(R (R Z4975 u93 93) u117 117),(R Z7401 u28 28),Z774⟩,⟨Z1820,Z5304,Z1820,Z1820⟩,⟨(R u121 Z2963 121),Z5617,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4147 u84 84),Z6408,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5057 u84 84) u90 90),(R (R Z7645 u28 28) u99 99),(R (R Z994 u28 28) u52 52)⟩,⟨Z2177,(R Z5370 u90 90),Z2177,Z2177⟩,⟨Z3337,Z5720,Z3337,Z3337⟩,⟨(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z6721 u28 28) u68 68),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z6733 u68 68),(R u1 Z6 1)⟩,⟨Z1038,(R Z5063 u84 84),(R Z7688 u28 28),Z1038⟩,⟨Z2187,(R Z5375 u90 90),Z2187,Z2187⟩,⟨Z3353,(R Z5728 u117 117),Z3353,Z3353⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4838 u76 76) u100 100),(R (R Z6865 u68 68) u99 99),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),(R Z5140 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2388 126),(R Z5449 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,Z5821,Z3579,Z3579⟩⟩,⟨⟨(R Z569 u28 28),(R Z4914 u84 84),(R Z7118 u28 28),(R Z569 u28 28)⟩,⟨Z1571,(R Z5224 u93 93),Z1571,Z1571⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z5541 u93 93),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3792,(R Z6092 u111 111),Z3792,Z3792⟩⟩,⟨⟨Z780,Z4980,(R Z7422 u119 119),Z780⟩,⟨(R Z1842 u52 52),Z5311,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3018,Z5631,Z3018,Z3018⟩,⟨(R Z4239 u117 117),(R Z6424 u99 99),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4784 u76 76) u90 90),(R Z6756 u68 68),Z35⟩,⟨Z1088,(R (R Z5079 u84 84) u90 90),(R (R Z7738 u28 28) u111 111),Z1088⟩,⟨(R Z2239 u99 99),(R Z5391 u90 90),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3422,Z5760,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R Z4859 u76 76),(R Z6895 u101 101),(R u1 Z402 1)⟩,⟨Z1368,(R Z5160 u84 84),Z1368,Z1368⟩,⟨Z2461,Z5472,Z2461,Z2461⟩,⟨Z3651,(R Z5847 u117 117),Z3651,Z3651⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4931,(R Z7192 u28 28),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5240,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2821 u117 117),(R Z5558 u93 93),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3831,Z6184,Z3831,Z3831⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4998 u100 100) u117 117),(R Z7494 u99 99),(R u65 Z843 65)⟩,⟨(R u104 Z1963 104),(R (R Z5327 u90 90) u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3056 121),(R Z5661 u100 100),(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R Z4307 u90 90),(R Z6508 u99 99),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4800 u76 76),(R Z6795 u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5097 u84 84),(R Z7778 u99 99),(R Z1128 u94 94)⟩,⟨Z2255,(R Z5407 u90 90),Z2255,Z2255⟩,⟨Z3489,Z5780,Z3489,Z3489⟩⟩,⟨⟨Z461,(R Z4875 u76 76),(R Z6964 u99 99),Z461⟩,⟨Z1390,(R Z5186 u84 84),Z1390,Z1390⟩,⟨(R u121 Z2542 121),Z5501,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z5972 u68 68),Z3710,Z3710⟩⟩,⟨⟨Z683,(R Z4947 u90 90),Z7244,Z683⟩,⟨(R (R Z1706 u99 99) u101 101),Z5268,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z5575 u93 93),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,⟨Z3868,(R Z6268 u99 99),Z3868,Z3868⟩⟩,⟨⟨Z887,Z5019,(R Z7548 u99 99),Z887⟩,⟨(R u57 Z2095 57),(R Z5343 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R Z5680 u100 100),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4419 u93 93),(R Z6580 u101 101),(R Z4419 u93 93),(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4819 u76 76) u93 93),(R Z6830 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z5115 u84 84) u100 100),Z1195,Z1195⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5423 u93 93),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3522,Z5799,Z3522,Z3522⟩⟩,⟨⟨Z535,(R Z4895 u76 76),Z7060,Z535⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5205 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2605,(R (R Z5522 u93 93) u100 100),Z2605,Z2605⟩,⟨Z3757,(R Z6016 u68 68),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z719 7),Z4964,Z7299,(R u7 Z719 7)⟩,⟨Z1758,(R Z5288 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2952 121),(R Z5595 u100 100),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4059 u90 90),(R Z6348 u119 119),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z958,Z5039,(R Z7605 u99 99),Z958⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5359 u90 90) u100 100) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,(R (R Z5703 u100 100) u117 117),Z3317,Z3317⟩,⟨(R Z4742 u76 76),(R (R Z6672 u101 101) u119 119),(R Z4742 u76 76),(R Z4742 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4768 u76 76) u90 90),(R (R Z6738 u28 28) u68 68),(R u1 Z14 1)⟩,⟨Z1049,(R Z5067 u84 84),(R (R Z7696 u28 28) u119 119),Z1049⟩,⟨Z2196,(R Z5379 u90 90),Z2196,Z2196⟩,⟨Z3373,Z5736,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4842 u76 76) u100 100),(R (R Z6880 u68 68) u119 119),(R u7 Z314 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5145 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2394 126),Z5454,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,Z5829,Z3610,Z3610⟩⟩,⟨⟨Z599,(R Z4919 u84 84),(R (R Z7130 u28 28) u99 99),Z599⟩,⟨Z1578,(R Z5228 u93 93),Z1578,Z1578⟩,⟨Z2735,(R Z5546 u93 93),Z2735,Z2735⟩,⟨Z3806,Z6112,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z4985,(R (R Z7446 u28 28) u99 99),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1879,(R (R Z5315 u90 90) u100 100),Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z5637,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4261 u90 90),(R Z6448 u119 119),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4788 u76 76) u90 90),(R Z6764 u68 68),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5083 u84 84) u90 90),(R Z7744 u28 28),Z1105⟩,⟨Z2243,(R Z5395 u90 90),Z2243,Z2243⟩,⟨Z3430,Z5765,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R Z4863 u76 76),Z6903,(R u65 Z422 65)⟩,⟨Z1373,(R (R Z5168 u84 84) u117 117),Z1373,Z1373⟩,⟨(R (R Z2479 u40 40) u64 64),Z5476,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3658,Z5852,Z3658,Z3658⟩⟩,⟨⟨Z652,Z4935,Z7203,Z652⟩,⟨Z1649,Z5244,Z1649,Z1649⟩,⟨Z2830,(R (R Z5562 u93 93) u117 117),Z2830,Z2830⟩,⟨Z3837,(R Z6208 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),Z5002,(R Z7512 u28 28),(R u65 Z851 65)⟩,⟨Z1969,(R (R Z5331 u90 90) u93 93),Z1969,Z1969⟩,⟨(R u121 Z3060 121),(R Z5667 u100 100),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4315 u93 93),(R Z6536 u28 28),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨Z155,(R Z4805 u76 76),(R Z6802 u68 68),Z155⟩,⟨(R u7 Z1139 7),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z7804 u101 101),(R u7 Z1139 7)⟩,⟨Z2259,(R Z5411 u90 90),Z2259,Z2259⟩,⟨Z3501,(R Z5784 u117 117),Z3501,Z3501⟩⟩,⟨⟨(R Z488 u76 76),(R Z4880 u76 76),(R (R Z6994 u28 28) u99 99),(R Z488 u76 76)⟩,⟨Z1427,(R Z5193 u90 90),Z1427,Z1427⟩,⟨Z2560,(R Z5510 u93 93),Z2560,Z2560⟩,⟨Z3716,(R Z5984 u68 68),Z3716,Z3716⟩⟩,⟨⟨Z693,(R Z4951 u90 90),(R (R Z7251 u28 28) u101 101),Z693⟩,⟨Z1724,Z5275,Z1724,Z1724⟩,⟨(R u104 Z2920 104),(R (R Z5581 u93 93) u117 117),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z3882,(R Z6292 u119 119),Z3882,Z3882⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5023,Z7574,(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z5347 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R Z5686 u100 100),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4667,Z6614,Z4667,Z4667⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4823 u76 76) u93 93),(R (R Z6838 u68 68) u119 119),Z267⟩,⟨Z1201,(R Z5120 u84 84),Z1201,Z1201⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z5805,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4901 u76 76),Z7078,(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5209,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2634 u52 52),(R (R Z5526 u93 93) u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,(R (R Z6028 u68 68) u119 119),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z725 7),(R Z4968 u93 93),Z7339,(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),(R Z5294 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2956 121),(R Z5604 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4091,(R Z6364 u28 28),Z4091,Z4091⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5048,(R Z7619 u101 101),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2163,(R Z5363 u90 90),Z2163,Z2163⟩,⟨Z3321,Z5708,Z3321,Z3321⟩,⟨(R Z4746 u76 76),(R (R Z6708 u111 111) u119 119),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4774 u76 76),(R Z6744 u68 68),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5071 u84 84),(R Z7714 u99 99),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2207,(R Z5383 u90 90),Z2207,Z2207⟩,⟨Z3382,Z5742,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4847 u76 76) u100 100),Z6887,(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5150 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,Z5463,Z2407,Z2407⟩,⟨Z3620,Z5836,Z3620,Z3620⟩⟩,⟨⟨Z609,(R Z4923 u93 93),Z7141,Z609⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5232 u93 93),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5550 u93 93),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R Z6132 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R (R Z7452 u28 28) u119 119),(R u1 Z814 1)⟩,⟨Z1924,(R Z5319 u90 90),Z1924,Z1924⟩,⟨(R u57 Z3032 57),Z5644,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4275 u90 90),(R Z6468 u99 99),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4792 u76 76) u90 90),(R Z6780 u68 68),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5087 u84 84) u90 90),(R (R Z7750 u28 28) u99 99),Z1114⟩,⟨Z2247,(R (R Z5399 u90 90) u117 117),Z2247,Z2247⟩,⟨Z3441,(R Z5770 u117 117),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R Z4867 u76 76),(R Z6922 u28 28),(R u65 Z431 65)⟩,⟨Z1378,(R Z5173 u84 84),Z1378,Z1378⟩,⟨(R u104 Z2498 104),Z5482,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3668,(R Z5871 u117 117),Z3668,Z3668⟩⟩,⟨⟨(R u30 Z658 30),(R Z4939 u90 90),(R Z7212 u111 111),(R u30 Z658 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5249 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2838,(R Z5566 u93 93),Z2838,Z2838⟩,⟨Z3858,(R Z6232 u119 119),Z3858,Z3858⟩⟩,⟨⟨Z859,Z5009,(R Z7523 u28 28),Z859⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5335 u90 90) u93 93),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5671 u100 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4383 u93 93),(R (R Z6544 u28 28) u99 99),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨Z159,(R Z4810 u76 76),(R Z6810 u68 68),Z159⟩,⟨(R u7 Z1146 7),(R (R Z5107 u84 84) u93 93),(R (R Z7829 u99 99) u119 119),(R u7 Z1146 7)⟩,⟨Z2264,(R Z5415 u90 90),Z2264,Z2264⟩,⟨Z3508,Z5790,Z3508,Z3508⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4885 u76 76) u117 117),(R Z7033 u119 119),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5197 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5514 u93 93),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3725,(R (R Z5992 u28 28) u68 68),Z3725,Z3725⟩⟩,⟨⟨(R Z702 u94 94),Z4956,Z7261,(R Z702 u94 94)⟩,⟨Z1730,Z5280,Z1730,Z1730⟩,⟨(R u57 Z2941 57),(R Z5585 u93 93),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,(R Z6312 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R Z915 u90 90),Z5028,(R Z7588 u28 28),(R Z915 u90 90)⟩,⟨(R u121 Z2126 121),(R Z5351 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5690 u100 100),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4734 u76 76),(R (R Z6632 u99 99) u101 101),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨Z290,(R Z4829 u76 76),(R (R (R Z6842 u28 28) u68 68) u101 101),Z290⟩,⟨Z1207,(R Z5126 u84 84),Z1207,Z1207⟩,⟨(R (R Z2342 u101 101) u111 111),Z5433,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3550,Z5809,Z3550,Z3550⟩⟩,⟨⟨Z550,(R Z4906 u84 84),Z7091,Z550⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5215,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2648 116),(R (R Z5530 u93 93) u100 100),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3778,Z6048,Z3778,Z3778⟩⟩,⟨⟨Z770,(R Z4972 u93 93),Z7366,Z770⟩,⟨(R Z1787 u39 39),Z5301,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2960 121),Z5614,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z6392 u111 111),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨Z976,Z5054,Z7639,Z976⟩,⟨Z2171,(R Z5367 u90 90),Z2171,Z2171⟩,⟨Z3328,Z5715,Z3328,Z3328⟩,⟨(R Z4750 u76 76),(R Z6717 u68 68),(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4778 u76 76),(R Z6751 u68 68),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5075 u84 84) u90 90),(R Z7733 u28 28),Z1079⟩,⟨Z2225,(R Z5387 u90 90),Z2225,Z2225⟩,⟨Z3388,Z5756,Z3388,Z3388⟩⟩,⟨⟨Z387,(R Z4851 u76 76),(R Z6891 u28 28),Z387⟩,⟨(R Z1363 u28 28),(R Z5156 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u39 39),Z5467,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3644,(R Z5843 u117 117),Z3644,Z3644⟩⟩,⟨⟨Z621,Z4927,(R Z7167 u111 111),Z621⟩,⟨(R u30 Z1608 30),Z5236,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2813 126),(R Z5554 u93 93),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3827,(R Z6168 u119 119),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z825 1),(R Z4993 u100 100),(R (R Z7471 u99 99) u111 111),(R u1 Z825 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5323 u90 90) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z5651,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4295 u90 90),(R Z6496 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4796 u76 76) u90 90),(R Z6789 u68 68),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R Z5093 u84 84),(R (R Z7763 u28 28) u111 111),(R Z1123 u94 94)⟩,⟨Z2251,(R Z5403 u90 90),Z2251,Z2251⟩,⟨Z3469,Z5776,Z3469,Z3469⟩⟩,⟨⟨Z453,(R Z4871 u76 76),Z6938,Z453⟩,⟨Z1385,(R Z5180 u84 84),Z1385,Z1385⟩,⟨(R u57 Z2512 57),Z5492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,(R Z5960 u68 68),Z3675,Z3675⟩⟩,⟨⟨(R u30 Z669 30),(R Z4943 u90 90),(R Z7226 u119 119),(R u30 Z669 30)⟩,⟨(R u1 Z1672 1),(R Z5256 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2850 u39 39),(R Z5570 u93 93),(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3862,Z6248,Z3862,Z3862⟩⟩,⟨⟨Z877,Z5015,(R (R Z7530 u28 28) u119 119),Z877⟩,⟨(R u57 Z2086 57),(R (R Z5339 u90 90) u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),(R (R Z5676 u100 100) u117 117),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4403 u93 93),(R (R Z6560 u28 28) u111 111),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4815 u76 76) u93 93),(R Z6818 u68 68),Z163⟩,⟨Z1187,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1187,Z1187⟩,⟨Z2280,(R (R Z5419 u93 93) u100 100),Z2280,Z2280⟩,⟨Z3515,Z5795,Z3515,Z3515⟩⟩,⟨⟨Z514,(R Z4889 u76 76),(R Z7043 u28 28),Z514⟩,⟨(R u30 Z1450 30),(R Z5201 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2596,(R Z5518 u93 93),Z2596,Z2596⟩,⟨Z3738,(R (R Z6002 u68 68) u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z710 7),Z4960,(R Z7279 u101 101),(R u7 Z710 7)⟩,⟨Z1746,Z5284,Z1746,Z1746⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5589 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z3997 u76 76),(R Z6324 u99 99),(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩,⟨⟨Z938,Z5035,(R Z7593 u28 28),Z938⟩,⟨Z2140,(R (R Z5355 u90 90) u100 100),Z2140,Z2140⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R Z5698 u100 100) u117 117),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,⟨(R Z4738 u76 76),(R (R Z6650 u99 99) u119 119),(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4834 u76 76) u117 117),(R Z6848 u68 68),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R Z5132 u84 84) u100 100),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2380 126),(R Z5443 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,Z5817,Z3570,Z3570⟩⟩,⟨⟨Z557,(R Z4910 u84 84),(R Z7100 u99 99),Z557⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨(R u116 Z2697 116),(R Z5534 u93 93),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3784,(R Z6064 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z775,(R Z4976 u93 93),Z7407,Z775⟩,⟨Z1822,Z5305,Z1822,Z1822⟩,⟨(R u121 Z2964 121),Z5618,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4191 u90 90),(R Z6410 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5058 u84 84),(R Z7648 u28 28),(R (R Z995 u28 28) u52 52)⟩,⟨Z2180,(R Z5371 u90 90),Z2180,Z2180⟩,⟨Z3339,Z5723,Z3339,Z3339⟩,⟨(R (R Z4755 u76 76) u84 84),(R Z6723 u68 68),(R (R Z4755 u76 76) u84 84),(R (R Z4755 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4765 u76 76) u84 84),(R Z6734 u68 68),(R u1 Z7 1)⟩,⟨Z1044,(R Z5064 u84 84),(R Z7689 u28 28),Z1044⟩,⟨Z2188,(R Z5376 u90 90),Z2188,Z2188⟩,⟨Z3355,Z5729,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4839 u76 76) u100 100),(R (R (R Z6866 u68 68) u99 99) u111 111),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5142 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),(R (R Z5450 u100 100) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3591,Z5822,Z3591,Z3591⟩⟩,⟨⟨(R Z570 u28 28),(R Z4915 u84 84),Z7124,(R Z570 u28 28)⟩,⟨Z1572,(R Z5225 u93 93),Z1572,Z1572⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5542 u93 93),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3801,(R Z6100 u119 119),Z3801,Z3801⟩⟩,⟨⟨Z782,Z4981,Z7430,Z782⟩,⟨(R (R Z1843 u40 40) u52 52),Z5312,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z3019 57),Z5632,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4251,(R Z6428 u101 101),Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4785 u76 76) u90 90) u93 93),(R (R Z6757 u68 68) u99 99),(R u1 Z36 1)⟩,⟨(R u30 Z1093 30),(R (R Z5080 u84 84) u90 90),(R (R Z7740 u28 28) u119 119),(R u30 Z1093 30)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5392 u90 90),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3424,Z5761,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),(R Z4860 u76 76),Z6897,(R u65 Z415 65)⟩,⟨Z1369,(R Z5162 u84 84),Z1369,Z1369⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5473,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3653,(R Z5848 u117 117),Z3653,Z3653⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z4932,Z7194,(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1637,Z5241,Z1637,Z1637⟩,⟨Z2826,(R Z5559 u93 93),Z2826,Z2826⟩,⟨Z3832,Z6188,Z3832,Z3832⟩⟩,⟨⟨(R u65 Z845 65),(R Z4999 u100 100),Z7497,(R u65 Z845 65)⟩,⟨(R u104 Z1965 104),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3057 121),(R Z5663 u100 100),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4309 u90 90),(R Z6512 u101 101),(R Z4309 u90 90),(R Z4309 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4802 u76 76),(R (R Z6796 u28 28) u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5098 u84 84) u117 117),(R Z7783 u101 101),(R u7 Z1132 7)⟩,⟨Z2256,(R (R Z5408 u90 90) u117 117),Z2256,Z2256⟩,⟨Z3491,Z5781,Z3491,Z3491⟩⟩,⟨⟨Z473,(R Z4876 u76 76),Z6978,Z473⟩,⟨Z1391,(R (R Z5189 u84 84) u117 117),Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z5502,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R Z5974 u68 68),Z3712,Z3712⟩⟩,⟨⟨Z687,(R (R Z4948 u90 90) u117 117),(R Z7248 u28 28),Z687⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z5576 u93 93),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3875,(R Z6272 u101 101),Z3875,Z3875⟩⟩,⟨⟨Z889,Z5020,(R Z7561 u111 111),Z889⟩,⟨(R u121 Z2112 121),(R Z5344 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),(R (R Z5683 u100 100) u117 117),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4531,(R Z6592 u111 111),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4820 u76 76) u93 93),(R Z6831 u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z5116 u84 84),Z1197,Z1197⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5424 u93 93),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3524,Z5800,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4897 u76 76),Z7064,(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5206 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2611,(R (R Z5523 u93 93) u100 100),Z2611,Z2611⟩,⟨Z3758,(R (R Z6018 u68 68) u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z720 7),Z4965,Z7303,(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),Z5290,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2953 121),(R Z5596 u100 100),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4067 u93 93),Z6352,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5040,Z7608,(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z2160 u58 58),(R (R Z5360 u90 90) u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3318,(R (R Z5704 u100 100) u117 117),Z3318,Z3318⟩,⟨(R Z4743 u76 76),(R Z6690 u111 111),(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4770 u76 76) u93 93),(R Z6739 u68 68),(R u1 Z15 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5068 u84 84),Z7701,(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2198,(R Z5380 u90 90),Z2198,Z2198⟩,⟨Z3375,Z5737,Z3375,Z3375⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4843 u76 76) u100 100),Z6884,(R (R u7 Z317 7) u39 39)⟩,⟨(R u30 Z1293 30),(R Z5146 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2396,Z5455,Z2396,Z2396⟩,⟨Z3611,Z5831,Z3611,Z3611⟩⟩,⟨⟨Z603,(R Z4920 u84 84),(R (R Z7131 u28 28) u101 101),Z603⟩,⟨Z1579,(R Z5229 u93 93),Z1579,Z1579⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5547 u93 93) u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3808,Z6116,Z3808,Z3808⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z4986,(R (R Z7447 u28 28) u101 101),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R Z1893 u39 39),(R Z5316 u90 90),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z3029 57),(R Z5639 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4263 u90 90),Z6452,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4789 u76 76) u90 90),(R (R Z6769 u28 28) u68 68),(R u1 Z40 1)⟩,⟨Z1106,(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z7745 u28 28) u111 111),Z1106⟩,⟨Z2244,(R Z5396 u90 90),Z2244,Z2244⟩,⟨Z3433,Z5766,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4864 u76 76) u117 117),Z6905,(R u65 Z424 65)⟩,⟨Z1374,(R Z5170 u84 84),Z1374,Z1374⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5478,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3661,Z5856,Z3661,Z3661⟩⟩,⟨⟨Z653,Z4936,Z7204,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),Z5245,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2832,(R Z5563 u93 93),Z2832,Z2832⟩,⟨Z3839,(R Z6212 u101 101),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z853 65),Z5004,(R Z7515 u99 99),(R u65 Z853 65)⟩,⟨(R Z1975 u101 101),(R (R Z5332 u90 90) u93 93),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z3071,(R (R Z5668 u100 100) u117 117),Z3071,Z3071⟩,⟨Z4347,(R Z6538 u28 28),Z4347,Z4347⟩⟩⟩,⟨⟨⟨Z156,(R Z4806 u76 76),(R (R Z6803 u68 68) u111 111),Z156⟩,⟨(R u7 Z1141 7),(R (R Z5104 u84 84) u93 93),(R Z7812 u111 111),(R u7 Z1141 7)⟩,⟨Z2260,(R (R Z5412 u90 90) u117 117),Z2260,Z2260⟩,⟨Z3503,(R Z5785 u117 117),Z3503,Z3503⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4882 u76 76),(R Z6997 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5194 u90 90) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5511 u93 93),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3718,(R Z5986 u68 68),Z3718,Z3718⟩⟩,⟨⟨Z696,(R Z4952 u93 93),(R Z7253 u28 28),Z696⟩,⟨Z1725,Z5277,Z1725,Z1725⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z5582 u93 93) u117 117),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,⟨Z3883,Z6300,Z3883,Z3883⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5024,(R Z7578 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2121 121),(R (R Z5348 u90 90) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5687 u100 100),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4679 u117 117),(R Z6618 u111 111),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4824 u76 76) u93 93),(R (R Z6839 u28 28) u68 68),Z268⟩,⟨Z1203,(R Z5121 u84 84),Z1203,Z1203⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5428 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z5806,Z3545,Z3545⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4902 u76 76),Z7082,(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5210 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2635 u52 52),(R (R Z5527 u93 93) u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z6030,Z3763,Z3763⟩⟩,⟨⟨Z758,(R Z4969 u93 93),(R Z7354 u28 28),Z758⟩,⟨Z1763,Z5296,Z1763,Z1763⟩,⟨(R u121 Z2957 121),Z5605,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4121 u84 84),Z6368,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5051 u117 117),(R Z7627 u111 111),(R (R Z969 u67 67) u87 87)⟩,⟨Z2164,(R Z5364 u90 90),Z2164,Z2164⟩,⟨Z3322,Z5709,Z3322,Z3322⟩,⟨(R (R Z4747 u76 76) u117 117),(R Z6713 u68 68),(R (R Z4747 u76 76) u117 117),(R (R Z4747 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4775 u76 76),(R (R Z6745 u68 68) u111 111),(R u65 Z21 65)⟩,⟨Z1076,(R Z5072 u84 84),(R Z7719 u101 101),Z1076⟩,⟨Z2210,(R Z5384 u90 90),Z2210,Z2210⟩,⟨Z3384,Z5752,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4848 u76 76) u100 100),Z6888,(R u7 Z339 7)⟩,⟨Z1341,(R Z5151 u84 84),Z1341,Z1341⟩,⟨Z2411,Z5464,Z2411,Z2411⟩,⟨Z3633,Z5837,Z3633,Z3633⟩⟩,⟨⟨Z615,Z4924,Z7148,Z615⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z5233 u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R Z2745 u61 61),(R Z5551 u93 93),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3824,Z6136,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z817 1),Z4990,Z7457,(R u1 Z817 1)⟩,⟨Z1931,(R Z5320 u90 90),Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z5646,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4279 u90 90),(R Z6472 u101 101),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4793 u76 76) u90 90),(R Z6782 u68 68),(R u65 Z66 65)⟩,⟨Z1115,(R (R Z5088 u84 84) u93 93),(R (R (R Z7751 u28 28) u99 99) u111 111),Z1115⟩,⟨Z2248,(R Z5400 u90 90),Z2248,Z2248⟩,⟨Z3443,Z5771,Z3443,Z3443⟩⟩,⟨⟨Z436,(R Z4868 u76 76),Z6924,Z436⟩,⟨Z1379,(R Z5177 u84 84),Z1379,Z1379⟩,⟨(R (R Z2503 u111 111) u128 128),Z5485,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3670,(R Z5954 u68 68),Z3670,Z3670⟩⟩,⟨⟨Z663,(R (R Z4940 u90 90) u100 100),Z7216,Z663⟩,⟨Z1659,(R Z5251 u100 100),Z1659,Z1659⟩,⟨Z2840,(R Z5567 u93 93),Z2840,Z2840⟩,⟨Z3859,Z6236,Z3859,Z3859⟩⟩,⟨⟨Z864,Z5010,(R (R Z7524 u28 28) u99 99),Z864⟩,⟨(R u104 Z2070 104),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5672 u100 100),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4387 u93 93),(R (R Z6548 u28 28) u101 101),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨Z160,(R Z4812 u76 76),(R (R Z6811 u68 68) u99 99),Z160⟩,⟨(R u7 Z1148 7),(R (R Z5108 u84 84) u93 93),(R (R Z7839 u101 101) u119 119),(R u7 Z1148 7)⟩,⟨Z2269,(R Z5416 u90 90),Z2269,Z2269⟩,⟨Z3509,Z5791,Z3509,Z3509⟩⟩,⟨⟨Z493,(R Z4886 u76 76),Z7038,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5198 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5515 u93 93),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3733,(R Z5996 u68 68),Z3733,Z3733⟩⟩,⟨⟨(R Z703 u94 94),Z4957,Z7268,(R Z703 u94 94)⟩,⟨Z1734,(R Z5281 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2945 57),(R Z5586 u93 93),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3975 u76 76),Z6316,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5029,(R Z7589 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R (R Z5352 u90 90) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5691 u100 100),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R (R Z4735 u76 76) u90 90),(R Z6638 u99 99),(R (R Z4735 u76 76) u90 90),(R (R Z4735 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z291,(R Z4831 u76 76),(R (R Z6844 u28 28) u68 68),Z291⟩,⟨Z1223,(R (R Z5127 u84 84) u100 100),Z1223,Z1223⟩,⟨(R Z2346 u101 101),Z5434,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3564,Z5810,Z3564,Z3564⟩⟩,⟨⟨Z551,(R (R Z4907 u84 84) u93 93),(R Z7092 u111 111),Z551⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5216,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z5531 u93 93) u100 100),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3780,Z6052,Z3780,Z3780⟩⟩,⟨⟨Z771,(R Z4973 u93 93),Z7398,Z771⟩,⟨(R Z1788 u39 39),Z5302,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2961 121),Z5615,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4133 u84 84) u93 93),(R Z6400 u119 119),(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩,⟨⟨Z982,Z5055,(R Z7643 u28 28),Z982⟩,⟨Z2173,(R Z5368 u90 90),Z2173,Z2173⟩,⟨Z3333,Z5716,Z3333,Z3333⟩,⟨(R (R Z4751 u76 76) u84 84),(R Z6719 u68 68),(R (R Z4751 u76 76) u84 84),(R (R Z4751 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4781 u76 76),(R Z6753 u68 68),(R u65 Z32 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z7734 u28 28) u99 99),(R u30 Z1081 30)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5388 u90 90),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3390,(R Z5757 u117 117),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R Z4853 u76 76),Z6892,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5157 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u39 39),Z5468,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3645,Z5844,Z3645,Z3645⟩⟩,⟨⟨Z623,Z4928,(R Z7169 u119 119),Z623⟩,⟨(R u30 Z1609 30),Z5237,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2815 126),(R (R Z5555 u93 93) u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3828,Z6172,Z3828,Z3828⟩⟩,⟨⟨(R u1 Z827 1),(R Z4995 u100 100),(R Z7475 u101 101),(R u1 Z827 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5324 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3047 121),(R Z5654 u100 100),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4299 u90 90) u117 117),Z6500,(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4797 u76 76) u90 90),(R (R Z6790 u68 68) u111 111),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),(R Z5094 u84 84),(R (R Z7765 u28 28) u119 119),(R Z1124 u94 94)⟩,⟨Z2252,(R (R Z5404 u90 90) u117 117),Z2252,Z2252⟩,⟨Z3470,Z5777,Z3470,Z3470⟩⟩,⟨⟨Z456,(R (R Z4872 u76 76) u117 117),Z6942,Z456⟩,⟨Z1386,(R Z5181 u84 84),Z1386,Z1386⟩,⟨(R u57 Z2518 57),Z5493,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,(R Z5964 u68 68),Z3677,Z3677⟩⟩,⟨⟨Z679,(R Z4944 u90 90),Z7227,Z679⟩,⟨(R u1 Z1674 1),(R Z5257 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2878,(R Z5571 u93 93),Z2878,Z2878⟩,⟨Z3863,Z6252,Z3863,Z3863⟩⟩,⟨⟨Z879,Z5016,Z7535,Z879⟩,⟨(R u57 Z2089 57),(R (R Z5340 u90 90) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),(R Z5677 u100 100),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4407 u93 93) u117 117),(R (R Z6568 u28 28) u119 119),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4816 u76 76) u93 93),(R (R Z6819 u28 28) u68 68),Z164⟩,⟨Z1189,(R (R Z5112 u84 84) u93 93),Z1189,Z1189⟩,⟨(R Z2289 u100 100),(R Z5420 u93 93),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3517,Z5796,Z3517,Z3517⟩⟩,⟨⟨Z515,(R Z4891 u76 76),Z7044,Z515⟩,⟨Z1458,(R Z5202 u90 90),Z1458,Z1458⟩,⟨(R u116 Z2598 116),(R Z5519 u93 93),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3739,(R (R Z6004 u68 68) u99 99),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z713 7),Z4961,(R Z7287 u111 111),(R u7 Z713 7)⟩,⟨Z1755,Z5285,Z1755,Z1755⟩,⟨(R u121 Z2949 121),(R Z5590 u100 100),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3999 u76 76),(R Z6328 u101 101),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨Z940,Z5036,(R (R Z7594 u28 28) u111 111),Z940⟩,⟨Z2145,(R (R Z5356 u90 90) u100 100),Z2145,Z2145⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z5699 u100 100),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,⟨(R (R Z4739 u76 76) u100 100),(R (R Z6652 u99 99) u119 119),(R (R Z4739 u76 76) u100 100),(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4835 u76 76),(R Z6852 u68 68),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5133 u84 84) u100 100),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u126 Z2382 126),(R Z5444 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,Z5818,Z3572,Z3572⟩⟩,⟨⟨Z559,(R Z4911 u84 84),Z7103,Z559⟩,⟨Z1557,Z5221,Z1557,Z1557⟩,⟨(R u116 Z2703 116),(R Z5535 u93 93),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3786,Z6068,Z3786,Z3786⟩⟩,⟨⟨Z776,(R Z4977 u93 93),Z7412,Z776⟩,⟨Z1827,(R Z5308 u117 117),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5622,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4199 u93 93),(R Z6412 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5059 u84 84) u93 93),Z7656,(R (R Z996 u28 28) u52 52)⟩,⟨Z2183,(R Z5372 u90 90),Z2183,Z2183⟩,⟨Z3341,Z5725,Z3341,Z3341⟩,⟨(R (R Z4758 u76 76) u84 84),(R Z6727 u68 68),(R (R Z4758 u76 76) u84 84),(R (R Z4758 u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37215 ok37215)
