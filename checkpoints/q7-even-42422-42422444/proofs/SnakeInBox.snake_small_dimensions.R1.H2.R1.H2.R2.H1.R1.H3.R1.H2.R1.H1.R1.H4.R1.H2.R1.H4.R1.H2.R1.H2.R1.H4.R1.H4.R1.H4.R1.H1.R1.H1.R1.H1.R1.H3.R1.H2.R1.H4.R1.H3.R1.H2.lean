import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s38162 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8191327257303536304202) (lf 90117)) (node (lf 88255274414891845003001860) (lf 102258474024984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564253893) (lf 981886979388424244) (lf 14564253893) (lf 14564253893)) (node (lf 1585320401457315872) (lf 134705074077790) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1035945568885194776) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 9150449853951027707962) (lf 13893198023) (lf 13893198023)) (node (lf 135805726941351) (lf 8191029990041315360788) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7748434236364146507923) (lf 112159246352408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405095) (lf 1144016568389681180) (lf 16577405095) (lf 16577405095)) (node (lf 9003002018649834291348) (lf 9371927891819419615318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 202317723467824) (lf 7674638250666331865110) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214846491) (lf 136348502523956) (lf 2214846491) (lf 2214846491)) (node (lf 4362592289) (lf 954875276826345512) (lf 4362592289) (lf 4362592289)) (node (lf 122610379350171) (lf 1103503964563554326) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884026638398) (lf 7674701308757696561188) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 1324114368627269666) (lf 1116987273641295896) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 120410416455883) (lf 1144019866924613684) (lf 120410416455883) (lf 120410416455883)) (node (lf 1013430876934635680) (lf 1103496271471706186) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1144040757645852696) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 9371972912422530613306) (lf 132505178595533) (lf 132505178595533)) (node (lf 15235375275) (lf 7231862348601457147924) (lf 15235375275) (lf 15235375275))) (node (node (lf 1237015) (lf 9328558108) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 1035944469373550620) (lf 16644571321) (lf 16644571321)) (node (lf 119311441649815) (lf 9371981937213971415130) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 7969714100451206758426) (lf 2023669) (lf 2023669))) (node (node (lf 14966579355) (lf 1026932874287022156) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 1035953265466703912) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 1103500666699710496) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 7969786164642314584102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 954865381221548056) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 981902372551442484) (lf 121510062301387) (lf 121510062301387)) (node (lf 195719848542276) (lf 7010429357724455305228) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7600842271574581133446) (lf 3359091) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 918828887084204060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 8855446067257749012544) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 972878684514615316) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233367) (lf 105562176487464) (lf 48930482233367) (lf 48930482233367)) (node (lf 483357) (lf 1144039658134208540) (lf 483357) (lf 483357)) (node (lf 53332287348821) (lf 1103486371706159116) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 7305703374689027883040) (lf 8121147495) (lf 8121147495))) (node (node (lf 87046201075363972919787536) (lf 1144031962157006934) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940561512599404548) (lf 1144008871808237612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 105785658228184424664186958) (lf 1103478676869480486) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211535) (lf 8781650069469870669862) (lf 3211535) (lf 3211535)))) (node (node (node (lf 145137145610244) (lf 3391829) (lf 145137145610244) (lf 145137145610244)) (node (lf 3020201997) (lf 963882476215304216) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 1117015860944044084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61029808136231) (lf 7969714092754625363980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 123151745187868) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 8412679184486756958292) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203907735759) (lf 8191075027137100775446) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073868947) (lf 102263641554996) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117051) (lf 117653515960360) (lf 140200686117051) (lf 140200686117051)) (node (lf 136903762043093) (lf 1103492969312894996) (lf 136903762043093) (lf 136903762043093)) (node (lf 25233924214) (lf 6494019616045590200356) (lf 25233924214) (lf 25233924214))) (node (node (lf 11476967587) (lf 94560953008152) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 8412679162496524402732) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699612367) (lf 1103512761998884906) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 936856486981271620) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 123151745089560) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777863) (lf 1080966172666970164) (lf 1777863) (lf 1777863)) (node (lf 123710025212113) (lf 1103496270666399806) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 3342687) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 1008926169741606936) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 8855392020763685584954) (lf 16040714439) (lf 16040714439)) (node (lf 1892581) (lf 7674539170375017906196) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 117653515730955) (lf 46731190542357) (lf 46731190542357)) (node (lf 12013854871) (lf 981890277923356700) (lf 12013854871) (lf 12013854871)) (node (lf 65426915254343) (lf 8486529212276024311894) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194289) (lf 936849887629803542) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080595991) (lf 918836587893719098) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 1008922871206674472) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245066955) (lf 1103478676064174106) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243271902) (lf 8191246171619522560036) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335435) (lf 3244351) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 112155286732824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 1026932871938015284) (lf 14698520779) (lf 14698520779)) (node (lf 6778806307) (lf 1103503968455868496) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302673) (lf 3162479) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 94560953106460) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 8265096213702441074752) (lf 15101206733) (lf 15101206733)) (node (lf 129757540335786) (lf 7969732111551181389844) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10256777031044749778962) (lf 105562176487452) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 105015911276715) (lf 981902372551442460) (lf 105015911276715) (lf 105015911276715)) (node (lf 118211661586583) (lf 9150612004428334268512) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 6125057710773940551712) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 1008922871206674443) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1144050653250650152) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1103475378200330276) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 1035930175722176536) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 1080981565829988404) (lf 121509793849485) (lf 121509793849485)) (node (lf 195719848296484) (lf 7674512144379207122956) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1008900880973791260) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 9371972915721065496640) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574799) (lf 7674737328758622568468) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5972893717) (lf 123154362794024) (lf 5972893717) (lf 5972893717)) (node (lf 434221) (lf 918828887084204072) (lf 434221) (lf 434221)) (node (lf 53332287348761) (lf 1103500665357533196) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 1071957877122252832) (lf 7986798679) (lf 7986798679))) (node (node (lf 123156108132496) (lf 1026943869403299936) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369543875) (lf 9150422824656682041388) (lf 15369543875) (lf 15369543875)) (node (lf 105785658223678075989245982) (lf 1103490771497566246) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1144026463994478616) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1117018059967332404) (lf 6376005711) (lf 6376005711)) (node (lf 15504007367) (lf 7674638245168773726220) (lf 15504007367) (lf 15504007367))) (node (node (lf 1543675923) (lf 9060024331) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 136347495333916) (lf 1466515) (lf 1466515)) (node (lf 1531270608053633044) (lf 9371927890719907987540) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16040911023) (lf 828752501456273430) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983751221386) (lf 105557411659787) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117039) (lf 126450682724392) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101272277) (lf 1103512760522489876) (lf 15101272277) (lf 15101272277)) (node (lf 16712130745) (lf 7010555471708161441828) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013854883) (lf 112155286536216) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 8855419034664868462636) (lf 56630687948871) (lf 56630687948871)) (node (lf 9371954918371161194702) (lf 1103490772168654896) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326235) (lf 999907981276201030) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 94561490010136) (lf 125355869642884) (lf 125355869642884)) (node (lf 1777873) (lf 954868679756480564) (lf 1777873) (lf 1777873)) (node (lf 123710025113761) (lf 1103496271069052996) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828891648401546) (lf 3490145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468967) (lf 1026943867054456856) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 8265105217603160948794) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040037) (lf 828750302298767380) (lf 2040037) (lf 2040037))) (node (node (lf 83418980732527781374738436) (lf 126452897726488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577257623) (lf 1080969471201902620) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038939215151174) (lf 9371981935014948159574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919390896) (lf 8191246163922941165590) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6375596055) (lf 1008908580172857402) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272032) (lf 1144030862041055272) (lf 106115624272032) (lf 106115624272032)) (node (lf 999920078253867210) (lf 1103473178908606496) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1148553160883421374) (lf 8781587017975575740452) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 123151745187864) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 963886874261880884) (lf 1679437) (lf 1679437)) (node (lf 1876195) (lf 5534689831825006821388) (lf 1876195) (lf 1876195))) (node (node (lf 1433739) (lf 3309935) (lf 1433739) (lf 1433739)) (node (lf 62126769446959) (lf 116553870016540) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 8265105220901695832128) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941709) (lf 828753600833699860) (lf 1941709) (lf 1941709))) (node (node (lf 10671546515) (lf 117656804573212) (lf 10671546515) (lf 10671546515)) (node (lf 104466155454634) (lf 1117010363385823260) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804116066455) (lf 9372026978707803340900) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 7674584212968361459744) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777241) (lf 1117009265149542484) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 954857684640104492) (lf 14161633475) (lf 14161633475)) (node (lf 53332690001951) (lf 1103489671851704356) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 954868679756480536) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1026940568519524404) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676933) (lf 7231799293808627335180) (lf 15906676933) (lf 15906676933))) (node (node (lf 663569) (lf 3473785) (lf 663569) (lf 663569)) (node (lf 132504104607889) (lf 1116987273641295900) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143398363182) (lf 8191291198819703324692) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738724379) (lf 126453166161960) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1026915279751708712) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426865689) (lf 1103472078591655956) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783975) (lf 8191327234213792120864) (lf 17114783975) (lf 17114783975))) (node (node (lf 123158188531856) (lf 1117015862219309152) (lf 123158188531856) (lf 123158188531856)) (node (lf 15369609413) (lf 8412580083304722071596) (lf 15369609413) (lf 15369609413)) (node (lf 123710025195679) (lf 1103503965637296166) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 8191246178216592326704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155211) (lf 3227993) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 1026937269984591896) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 1144040757645852724) (lf 7449731147) (lf 7449731147)) (node (lf 16040911015) (lf 8191327223218675843084) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 9059926040) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 954865381221548060) (lf 3557072917) (lf 3557072917)) (node (lf 121510330785941) (lf 8855464092651374805076) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773452463) (lf 8191093041535610290198) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214830107) (lf 117656804573236) (lf 2214830107) (lf 2214830107)) (node (lf 17114325179) (lf 918836583665713192) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 1103478675795738646) (lf 1794139) (lf 1794139)) (node (lf 2007261) (lf 8191147092427720228900) (lf 2007261) (lf 2007261))) (node (node (lf 8338730055520019054755) (lf 123151744991256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229559387799623) (lf 8855464070661142249516) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9371954918370892693662) (lf 1103503966308384816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277089) (lf 999913478834339920) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 1324083581899038754) (lf 963864884028997656) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 99739700883462732043010058) (lf 1026926274868150324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1013431976714764496) (lf 1103496271203270726) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 1144037459110920216) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540220432) (lf 8486484160886587736122) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906463915) (lf 6125057704176870785044) (lf 15906463915) (lf 15906463915))) (node (node (lf 14228299922) (lf 9060024348) (lf 14228299922) (lf 14228299922)) (node (lf 1107986675349635222) (lf 963886874261880860) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441748119) (lf 8486511200076538052698) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 12819112095) (lf 1144016568994218042) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1117012562409111592) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 1103486373048336416) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 7674611237864660615206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 172037) (lf 3227973) (lf 172037) (lf 172037)) (node (lf 10994466657705893576714) (lf 136347495333912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 1035944469373550644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 3441009) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 136347495235612) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948497) (lf 8486484164185122619456) (lf 16174948497) (lf 16174948497)) (node (lf 16175177901) (lf 7674638249566820237332) (lf 16175177901) (lf 16175177901))) (node (node (lf 18143619768341) (lf 139647037456412) (lf 18143619768341) (lf 18143619768341)) (node (lf 855786745484361882) (lf 1026943867054456860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076770979996205891734) (lf 1103472078054785036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 6494001599448057430048) (lf 2007269) (lf 2007269))) (node (node (lf 53330676293657) (lf 1008923973604081750) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021443) (lf 1026915279751774252) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451415) (lf 1103500666968145956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 7674755353052736733222) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 1026926274868150296) (lf 3020251149) (lf 3020251149)) (node (lf 8117504253868195217548) (lf 1144034160575987764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 112155286732828) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 9150593979034708475980) (lf 14698569923) (lf 14698569923)) (node (lf 16175194343) (lf 6493974572352735019030) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590957989897477251082) (lf 94567328546860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719070832476190) (lf 102258474123304) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12691900407449987498008) (lf 134702523645972) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2023655) (lf 7305658340891777351716) (lf 2023655) (lf 2023655))) (node (node (lf 2886000675) (lf 1117019160485757030) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 7896161321232462676012) (lf 15369543813) (lf 15369543813)) (node (lf 140202833862863) (lf 1103489672254357546) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 8191327243009885143088) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 1144030862041055256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 7896071256936496496698) (lf 14027448523) (lf 14027448523)) (node (lf 131407143526599) (lf 6493929535256949604372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013723795) (lf 9060122648) (lf 12013723795) (lf 12013723795)) (node (lf 12819308711) (lf 1026922976333217820) (lf 12819308711) (lf 12819308711)) (node (lf 9003002018649834406084) (lf 9150666041026793046100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 202317723713616) (lf 7674593214670058078230) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214830101) (lf 125353654517812) (lf 2214830101) (lf 2214830101)) (node (lf 17114325151) (lf 1008911876090232872) (lf 17114325151) (lf 17114325151)) (node (lf 1558297154224209946) (lf 1103490770423824406) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 69826438225983) (lf 936849888569327652) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528894308389) (lf 136347495137304) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430101703) (lf 864793387331960884) (lf 14430101703) (lf 14430101703)) (node (lf 53332690018337) (lf 134703463465030) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309861) (lf 7969930296323065118788) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8191327260602071187536) (lf 155653)) (node (lf 125905692565667) (lf 105557411561496) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630405) (lf 1008908577555300404) (lf 1630405) (lf 1630405)) (node (lf 12986944728738332016672) (lf 134706147819630) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 1080981565829988376) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7896161328929044070458) (lf 14966972619) (lf 14966972619)) (node (lf 131407143297191) (lf 6051225691885624573972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 116557292929048) (lf 1220629) (lf 1220629)) (node (lf 16577405079) (lf 918839882200645660) (lf 16577405079) (lf 16577405079)) (node (lf 1761367) (lf 8412724221582542372950) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 7969786155846221561878) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214846487) (lf 139647037456436) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 981896874993221672) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733439179) (lf 1103512760656707606) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388959) (lf 8191210142822503530532) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1144008871808172056) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 954875276826345524) (lf 13893214411) (lf 13893214411)) (node (lf 1859683) (lf 1103500669518282826) (lf 1859683) (lf 1859683))) (node (node (lf 9961593105864873607178) (lf 3408231) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12819226791) (lf 1117024657037197336) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 9150620990736868098106) (lf 15101206735) (lf 15101206735)) (node (lf 130857723248842) (lf 7305649324896429572116) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 47830433718291) (lf 102263641554972) (lf 47830433718291) (lf 47830433718291)) (node (lf 1531963) (lf 1080980466318344220) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 9372063002007264231514) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 7674584209669826576410) (lf 2007267) (lf 2007267))) (node (node (lf 12819095703) (lf 963886877550231636) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1080989262411497512) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 1103503965234642976) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 8781442903887011250214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 963872580610506776) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1008923970718318644) (lf 114912724082829) (lf 114912724082829)) (node (lf 195719848542244) (lf 7231790286609372577804) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 954857684640038940) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 9371954901322555981888) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574823) (lf 999900282278887444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5972893719) (lf 112159246352424) (lf 5972893719) (lf 5972893719)) (node (lf 532533) (lf 94561490010152) (lf 532533) (lf 532533)) (node (lf 66526426882133) (lf 1103490769752735756) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 7969786161343779700768) (lf 8121147479) (lf 8121147479))) (node (node (lf 123708011454623) (lf 1144031961552699403) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 7084387488397454164012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 105784551419033653416149022) (lf 134702523793446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 145138219352068) (lf 3424597) (lf 145138219352068) (lf 145138219352068)) (node (lf 97318390292645) (lf 981896874993221656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1144037459110920244) (lf 1695823) (lf 1695823)) (node (lf 13208400242012121219142) (lf 8781388846397831544844) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 125351036878876) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 8855401042256591503444) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 8781370837496880168982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 837756402512576650) (lf 102258474123275) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575599) (lf 119852807651368) (lf 12953575599) (lf 12953575599)) (node (lf 15101272279) (lf 1103496267847827476) (lf 15101272279) (lf 15101272279)) (node (lf 206716307161176) (lf 7010528450110397169700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013838499) (lf 3489890328) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8486466138791496826924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699612319) (lf 134702523875376) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 999906881764573252) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 125351036780568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335813) (lf 1116994970222805044) (lf 14564335813) (lf 14564335813)) (node (lf 123710025212065) (lf 1103500668712976446) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 774698310208405636) (lf 3375457) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 1035947767908483096) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 9150539925943575281722) (lf 16040845519) (lf 16040845519)) (node (lf 1974503) (lf 7969687075554907602964) (lf 1974503) (lf 1974503))) (node (node (lf 46732801155093) (lf 119855827861528) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 1008911876090232860) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 8855464093750886432854) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 972878684648833046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228112411) (lf 954865384644313146) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 1026937269984591912) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245066907) (lf 134702523695130) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243271870) (lf 8781541981979301953572) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597579) (lf 3277119) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 116553870114840) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698537163) (lf 1035940071326974004) (lf 14698537163) (lf 14698537163)) (node (lf 6913024067) (lf 1103512764549021776) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 3489988636) (lf 26941189365801) (lf 26941189365801)) (node (lf 16174948557) (lf 8412670166292385923136) (lf 16174948557) (lf 16174948557)) (node (lf 130857051963562) (lf 8191093040436098662420) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1252047977019793426) (lf 105557411463179) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 105015911276699) (lf 1008923970718318620) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068487) (lf 9371972933313251541088) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 6493992592248802672672) (lf 2023635) (lf 2023635))) (node (node (lf 35736342749213) (lf 1008922874092453972) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 837764092583641132) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 1103478676735262756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 1080966172666970136) (lf 12550758563) (lf 12550758563)) (node (lf 130305886871693) (lf 1117010363385823284) (lf 130305886871693) (lf 130305886871693)) (node (lf 15369789637) (lf 7969660049559096819724) (lf 15369789637) (lf 15369789637))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1026915279751708700) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 9150620994035402981440) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 8191246162823429537812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972959257) (lf 125353386082344) (lf 5972959257) (lf 5972959257)) (node (lf 434205) (lf 954857684640038952) (lf 434205) (lf 434205)) (node (lf 66526426882073) (lf 1103512759985618956) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114800375) (lf 7969885240535582031904) (lf 17114800375) (lf 17114800375))) (node (node (lf 123158188531870) (lf 1035951068658057312) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111747289283) (lf 9371783753541599313964) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195735) (lf 1103492970520854566) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178773) (lf 7305793455477668479024) (lf 3178773) (lf 3178773)))) (node (node (node (lf 221195) (lf 3424599) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 963886874261880856) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1144039658134208564) (lf 7449747535) (lf 7449747535)) (node (lf 15504007335) (lf 882806691430170636) (lf 15504007335) (lf 15504007335))) (node (node (lf 1812111379) (lf 117656804573195) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 139646432870428) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 8412724220483030745172) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114718415) (lf 7010501420816051503126) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 105562444922932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 131948911951912) (lf 140200686117023) (lf 140200686117023)) (node (lf 16711885013) (lf 1103469879702585366) (lf 16711885013) (lf 16711885013)) (node (lf 16711884985) (lf 7305703376888051138596) (lf 16711884985) (lf 16711884985))) (node (node (lf 15235080355) (lf 116553869918232) (lf 15235080355) (lf 15235080355)) (node (lf 1468220762757849154) (lf 8412724198492798189612) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8265145767599913156766) (lf 1103492971191943216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178785) (lf 936859785516154954) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 837764092583575576) (lf 1368103) (lf 1368103)) (node (lf 118761216065732) (lf 963875879145439284) (lf 118761216065732) (lf 118761216065732)) (node (lf 123709890961569) (lf 1103500669115629636) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600047) (lf 1035951066443415576) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 8412679170193105797178) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040049) (lf 7674566191972782178324) (lf 2040049) (lf 2040049))) (node (node (lf 83418980840614172431630340) (lf 131950455947288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855785096216887446) (lf 1116998268757737500) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 7674755344256643710998) (lf 974947) (lf 974947))) (node (node (lf 6375858207) (lf 1035930177937129530) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 1008923970718318632) (lf 106115624206496) (lf 106115624206496)) (node (lf 999920078253867162) (lf 1103475377931894816) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 8191327236412815376420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508196) (lf 125351036878872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921925) (lf 981901273039798324) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 3342703) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 117653515862044) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 8412679173491640680512) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941677) (lf 7674593213570546450452) (lf 1941677) (lf 1941677))) (node (node (lf 14429642899) (lf 119855827861532) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454618) (lf 1144031961552699420) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798002144061571270) (lf 9372063008604333998182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 7969732118148251156512) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777233) (lf 1144030862645379156) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 963864884029063212) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701903) (lf 1103490771363348516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765)))) (node (node (node (lf 882795696851353733) (lf 3178833) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288703019) (lf 963875879145439256) (lf 3288703019) (lf 3288703019)) (node (lf 121509793800333) (lf 1035947767908483124) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676901) (lf 7453160222693544607756) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288604689) (lf 3506553) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1144008871808172060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 8043744298613848326220) (lf 14698602707) (lf 14698602707)) (node (lf 13503584177088541343790) (lf 8781587009179482718228) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 50031738740763) (lf 131950455947304) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 1080958476085461032) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526963769369) (lf 1103473178103300116) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783959) (lf 8781623044573571514400) (lf 17114783959) (lf 17114783959))) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 8855301941074556616748) (lf 13758931077) (lf 13758931077)) (node (lf 123710025162959) (lf 1103512761730449446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 8781541988576371720240) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1269899) (lf 3277145) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 1035944469373550616) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1117024657037197364) (lf 6375989319) (lf 6375989319)) (node (lf 16577781959) (lf 5903633724897170210836) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 9328361496) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 963872580610506780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 9150611997831264501844) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762097385646) (lf 8781388851895389683734) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 15944730714125) (lf 119856096297012) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 1008908577555300392) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909840411) (lf 134702523662358) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 855785095276511268) (lf 1941725) (lf 1941725))) (node (node (lf 1351717) (lf 125351036682264) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 9150611975841031946284) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9371950412022486253726) (lf 1103512762401538096) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326241) (lf 999917876880851032) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253730) (lf 1008900880973791256) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12175202411205714526218) (lf 1035933474257109044) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1013431976714764448) (lf 1103500669249847366) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 253963) (lf 3457381) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 1035953265466703896) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771728) (lf 8855419042361449857082) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040878283) (lf 6493992585651732906004) (lf 16040878283) (lf 16040878283))) (node (node (lf 116558232961156) (lf 94567060045852) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974287171734) (lf 981901273039798300) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610110881991) (lf 9150593986731289870426) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 8781650060673777647638) (lf 811059) (lf 811059))) (node (node (lf 14966595743) (lf 963875882433953856) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1144034160575987752) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 1103489671583268896) (lf 15101305051) (lf 15101305051)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 10994520702001000833034) (lf 139646432870424) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1495239061920104516) (lf 1080980466318344244) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859779) (lf 6272559594774731063308) (lf 1859779) (lf 1859779))) (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (node (lf 62125695639569) (lf 94561490010140) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353681) (lf 8855419045659984740416) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676941) (lf 882806691967041556) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 9060122664) (lf 1677910037) (lf 1677910037)) (node (lf 532539) (lf 1035951066443415580) (lf 532539) (lf 532539)) (node (lf 9076798002144061472918) (lf 1103473177566429196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007253) (lf 828753601639006240) (lf 2007253) (lf 2007253))) (node (node (lf 87045020344130017658339344) (lf 1026938371845161046) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 1035922479140732972) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938719) (lf 1103503965503078436) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293453) (lf 7969930279830390702118) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751668229) (lf 3293521) (lf 2751668229) (lf 2751668229)) (node (lf 3288703013) (lf 1035933474257109016) (lf 3288703013) (lf 3288703013)) (node (lf 8707800064226900869260) (lf 1026943867054456884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61029808365639) (lf 7969687071156861091852) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 116553870114844) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569875) (lf 9371972922318135263308) (lf 14698569875) (lf 14698569875)) (node (lf 17114734831) (lf 828750302432985110) (lf 17114734831) (lf 17114734831))) (node (node (lf 85232590957989897410068490) (lf 837764098019508268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575611) (lf 105557411659816) (lf 12953575611) (lf 12953575611)) (node (lf 12691900407449987481624) (lf 1103486372243030036) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2023639) (lf 7674593222366639472676) (lf 2023639) (lf 2023639))) (node (node (lf 3422871587) (lf 1117024658043895920) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202833862815) (lf 1103490771766001706) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 8781650074967428808752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 981902372551442456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 8043645209526441345082) (lf 14027448519) (lf 14027448519)) (node (lf 131407143526567) (lf 828744804740546580) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161207443) (lf 9328558104) (lf 14161207443) (lf 14161207443)) (node (lf 12819308695) (lf 1035930175722176540) (lf 12819308695) (lf 12819308695)) (node (lf 9003002018649834406036) (lf 8412697199984778100822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 202317723713584) (lf 7969741119849947774998) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214830093) (lf 126452897726516) (lf 2214830093) (lf 2214830093)) (node (lf 9371810785588751483038) (lf 1026926274868150312) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1558295504352788506) (lf 1103492969447112726) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640414) (lf 972878685588357156) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 55528894341157) (lf 139646432673816) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 918836583665713204) (lf 15503909063) (lf 15503909063)) (node (lf 53332689952801) (lf 134703731900490) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 8191291226307494019142) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 116553870016536) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335815) (lf 1026922976333217844) (lf 14564335815) (lf 14564335815)) (node (lf 1585320401054597152) (lf 1103489673596534846) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112709673787525) (lf 3293535) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 1117010363385823256) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8265096210403906191418) (lf 16040714443) (lf 16040714443)) (node (lf 135805189808295) (lf 6125012668180596998164) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29138736029715) (lf 116557561364504) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819259559) (lf 954868679756480540) (lf 12819259559) (lf 12819259559)) (node (lf 52232775721031) (lf 9150593984532266614870) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192107185) (lf 8191147084731138834454) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228128799) (lf 864793392096739386) (lf 4228128799) (lf 4228128799)) (node (lf 4362477601) (lf 1117004865827602472) (lf 4362477601) (lf 4362477601)) (node (lf 121510733439131) (lf 1103472078994309146) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204310388927) (lf 7674728330355460833316) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597575) (lf 3162431) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 102258474123288) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 963882476215304244) (lf 120410282221763) (lf 120410282221763)) (node (lf 6913040483) (lf 1103512764146368586) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3424615) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1144046255204073496) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 7896125303430559924288) (lf 16174948559) (lf 16174948559)) (node (lf 130857723248810) (lf 7453223277486374420500) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 47830836387863) (lf 102258473926667) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341787) (lf 1117009263874179100) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631495) (lf 8486529217773582450784) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 828753601236353050) (lf 2007251) (lf 2007251))) (node (node (lf 14966579351) (lf 963886877818667092) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1117018059967332392) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 1103512761327796256) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 981886979388424216) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1026938369496236084) (lf 121509793849541) (lf 121509793849541)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 139277) (lf 3424627) (lf 139277) (lf 139277)) (node (lf 106114751783085) (lf 963864884028997660) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 8486529200181396406336) (lf 5704933395) (lf 5704933395)) (node (lf 62129856897103) (lf 7453367392674450538516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214797333) (lf 116557292929064) (lf 2214797333) (lf 2214797333)) (node (lf 532525) (lf 837764092583575592) (lf 532525) (lf 532525)) (node (lf 48934106603545) (lf 1103492968776024076) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800679) (lf 936849888300892192) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454609) (lf 1080983766665396314) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931139) (lf 7822257251347178405932) (lf 13758931139) (lf 13758931139)) (node (lf 105785658228184424664121374) (lf 1103486373450989606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 972878686393663536) (lf 3260687) (lf 3260687)))) (node (node (node (lf 145138219417604) (lf 3490133) (lf 145138219417604) (lf 145138219417604)) (node (lf 97318390292621) (lf 1035940071326973976) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1035953265466703924) (lf 5436465227) (lf 5436465227)) (node (lf 13208400242012121219110) (lf 828753600296828940) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 936845490254913676) (lf 3506559) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1532083) (lf 126450682724380) (lf 1532083) (lf 1532083)) (node (lf 1531272257522516036) (lf 9150548947436481200212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114718439) (lf 6125057705276382412822) (lf 17114718439) (lf 17114718439))) (node (node (lf 981871590588432522) (lf 102263909990452) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575583) (lf 123151745187880) (lf 12953575583) (lf 12953575583)) (node (lf 136904298930391) (lf 1103500665894404116) (lf 136904298930391) (lf 136904298930391)) (node (lf 25233924184) (lf 7674611236765148987428) (lf 25233924184) (lf 25233924184))) (node (node (lf 15235063971) (lf 102258473926680) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9150548925446248644652) (lf 1630279) (lf 1630279)) (node (lf 140202699579599) (lf 1103486374122078256) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277083) (lf 1071964475802632260) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 136347495235608) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712325) (lf 1144016568389681204) (lf 1712325) (lf 1712325)) (node (lf 123710025179345) (lf 1103490773510832196) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918813498284261508) (lf 3408225) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 1117012562409111576) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 9371900854828492554298) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040039) (lf 6051252713483388846100) (lf 2040039) (lf 2040039))) (node (node (lf 46732801187861) (lf 123154362794008) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454247) (lf 1026926274868150300) (lf 16577454247) (lf 16577454247)) (node (lf 47834326425623) (lf 9150611998930776129622) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177905) (lf 7453367393773962166294) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375596059) (lf 963872583899070522) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 1035944469373550632) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245001371) (lf 1103500666297057306) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243140798) (lf 7969930278730879074340) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 117653515960344) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1080976068271767604) (lf 14698504387) (lf 14698504387)) (node (lf 6913024035) (lf 1103503968992739416) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 3260783) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 102258474024988) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 9371900858127027437632) (lf 14027432081) (lf 14027432081)) (node (lf 1974509) (lf 8781388850795878055956) (lf 1974509) (lf 1974509))) (node (node (lf 1252047977422454807) (lf 116557292929052) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015911211163) (lf 1026938369496236060) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 9372063005305799114848) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 828752502127362080) (lf 2023603) (lf 2023603))) (node (node (lf 53328528793625) (lf 1026937272333533268) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161600707) (lf 864785690750517292) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 134702523777060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1144016568389681176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 1144031961552699444) (lf 130306155323589) (lf 130306155323589)) (node (lf 15369789605) (lf 8191020978444014092300) (lf 15369789605) (lf 15369789605))) (node (node (lf 270353) (lf 3424633) (lf 270353) (lf 270353)) (node (lf 132504104607917) (lf 1035922479140667420) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 7896161338824648720460) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291535) (lf 7674755343157132083220) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330573015638421454868) (lf 125353654517800) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 368669) (lf 963864884028997672) (lf 368669) (lf 368669)) (node (lf 66526963769429) (lf 1103464382010146836) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 8191246169420499304480) (lf 16712130775) (lf 16712130775))) (node (node (lf 1008911880453079184) (lf 1080987064931844192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182403) (lf 7896071249239915102252) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195727) (lf 1103496269055787046) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 7674737344151785357360) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3490135) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 981901273039798296) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1080990361923141684) (lf 5302214727) (lf 5302214727)) (node (lf 16577847527) (lf 909828289194442764) (lf 16577847527) (lf 16577847527))) (node (node (lf 1812127763) (lf 123154362793995) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 864793387331960860) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718383) (lf 7674584207470803320854) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 116557292929076) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 136347495333928) (lf 12819325103) (lf 12819325103)) (node (lf 16711950553) (lf 1103472078725873686) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 7674638258362913259556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013887651) (lf 117653515763736) (lf 12013887651) (lf 12013887651)) (node (lf 1468229558850871362) (lf 9150593961442522431532) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9371954918371161194654) (lf 1103496269726875696) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211553) (lf 999910180299456586) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 9518817198302440800260) (lf 3244337) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 56627600613411) (lf 864785690750451736) (lf 56627600613411) (lf 56627600613411)) (node (lf 1663051) (lf 981890277923356724) (lf 1663051) (lf 1663051)) (node (lf 123709890896033) (lf 1103503967650562116) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 253969) (lf 3375461) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1080987063388209176) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 8486466146488078221370) (lf 62128917192721) (lf 62128917192721)) (node (lf 136355549855972) (lf 7969714097152671875092) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10000416900) (lf 136348502523928) (lf 10000416900) (lf 10000416900)) (node (lf 1107989974287270054) (lf 1144019866924613660) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110882003) (lf 9372062999808240975958) (lf 122610110882003) (lf 122610110882003)) (node (lf 974931) (lf 8191291199919214952470) (lf 974931) (lf 974931))) (node (node (lf 10805829787) (lf 1080966174210916410) (lf 10805829787) (lf 10805829787)) (node (lf 106115221553312) (lf 1117010363385823272) (lf 106115221553312) (lf 106115221553312)) (node (lf 999920078253801626) (lf 1103478676466827296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 8781650068370359042084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 126450682724376) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1008922871206674484) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892579) (lf 5903624713299868942348) (lf 1892579) (lf 1892579))) (node (node (lf 1302663) (lf 3375473) (lf 1302663) (lf 1302663)) (node (lf 62125695672361) (lf 123151745089564) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079633) (lf 8486466149786613104704) (lf 16175079633) (lf 16175079633)) (node (lf 16175177957) (lf 8191102047635353419796) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429708439) (lf 126450682527755) (lf 14429708439) (lf 14429708439)) (node (lf 104466155389082) (lf 1008926169741606940) (lf 104466155389082) (lf 104466155389082)) (node (lf 8191327264458147414166) (lf 1103463281961631756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019663920054450) (lf 8191093047033168429088) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 53330676293661) (lf 981902375571374166) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 981879282806980652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701855) (lf 1103492970386636836) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 981890277923356696) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1080983764853276724) (lf 130305886822541) (lf 130305886822541)) (node (lf 15369543845) (lf 7674521151578461880332) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880044) (lf 102258474123292) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134467) (lf 8265105227498765598796) (lf 14430134467) (lf 14430134467)) (node (lf 110621361578709332299202606) (lf 8191327227616722354196) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85231410240267290920763402) (lf 136348502523944) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 1116987273641295912) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12691792317210438565912) (lf 1103475377126588436) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2089207) (lf 8781650066171335786528) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 1080989263955099748) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 9150449846254446313516) (lf 15369674949) (lf 15369674949)) (node (lf 140202833862871) (lf 1103478677137915946) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227927) (lf 7969930285327948841008) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3342681) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1080980466318344216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 1144046255204073524) (lf 7449731143) (lf 7449731143)) (node (lf 16577781927) (lf 6051207677487115059220) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 9060024344) (lf 14161191059) (lf 14161191059)) (node (lf 12416606375) (lf 981886979388424220) (lf 12416606375) (lf 12416606375)) (node (lf 121510599237781) (lf 9371972926716181774420) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 6494001593950499291158) (lf 1974385) (lf 1974385))) (node (node (lf 1946378253) (lf 123154362794036) (lf 1946378253) (lf 1946378253)) (node (lf 140200551866527) (lf 1080966172666970152) (lf 140200551866527) (lf 140200551866527)) (node (lf 1558297154224275530) (lf 1103486372377247766) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16376496348) (lf 882806693040783396) (lf 16376496348) (lf 16376496348))) (node (node (lf 29140078370853) (lf 126450682527768) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165251) (lf 9371972904725949218860) (lf 13893165251) (lf 13893165251)) (node (lf 1843297) (lf 134702926594110) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1071978769453793374) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 1324114368224616482) (lf 1026915279751708696) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12175256455500821782538) (lf 1080969471201902644) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1013431976714698912) (lf 1103503967784779846) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 385055) (lf 3506533) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1080989262411497496) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 9371927876426256826426) (lf 14027448525) (lf 14027448525)) (node (lf 16040878251) (lf 828752501322055700) (lf 16040878251) (lf 16040878251))) (node (node (lf 116558232961156) (lf 9060122652) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989973884518550) (lf 1008922871206674460) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610110881943) (lf 9371954915616207143002) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 828750302701420570) (lf 679987) (lf 679987))) (node (node (lf 10671579287) (lf 1008911878707740736) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1026943867054456872) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 1103490771094913056) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 10994520702000933650442) (lf 864793387331960856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920104460) (lf 1117009263874179124) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859747) (lf 6493920523659648335884) (lf 1859747) (lf 1859747))) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 837764092583575580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8855446076609906966672) (lf 9371927879724791709760) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906676909) (lf 891813891221798932) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346069) (lf 102263641554984) (lf 48929945346069) (lf 48929945346069)) (node (lf 483381) (lf 1080987063388209180) (lf 483381) (lf 483381)) (node (lf 9076798001593970114710) (lf 1103478675124649996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7674593220167616217120) (lf 2023543) (lf 2023543))) (node (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 1080958476085526572) (lf 55531042021381) (lf 55531042021381)) (node (lf 69825364418639) (lf 1103512761596231716) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 8191291208715307974694) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2751668241) (lf 3342673) (lf 2751668241) (lf 2751668241)) (node (lf 26941055082509) (lf 1080969471201902616) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1035951066443415604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 56631493189671) (lf 828750301761896460) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564863632) (lf 117653515960348) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 7674566193072293806102) (lf 16175194319) (lf 16175194319))) (node (node (lf 120407194820755) (lf 1008900883591462956) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405487) (lf 112155286732840) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622509781) (lf 1103489670777962516) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 7969741127546529169444) (lf 2039929) (lf 2039929))) (node (node (lf 6644097059) (lf 1144050653854679160) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 8412670155297269645356) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245099727) (lf 1103492970789290026) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522841) (lf 999903583229689918) (lf 3522841) (lf 3522841)))) (node (node (node (lf 80999653353768227677749252) (lf 3162463) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 1008923970718318616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 8412580091001303466042) (lf 14966989007) (lf 14966989007)) (node (lf 127008828350631) (lf 7674521155976508391444) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013756563) (lf 102263641554968) (lf 12013756563) (lf 12013756563)) (node (lf 16577454265) (lf 1080966172666970140) (lf 16577454265) (lf 16577454265)) (node (lf 9002984002601856041108) (lf 8486484176279750525014) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792661942320) (lf 8191102048734865047574) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1946329101) (lf 126450682724363) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 1080969471201902632) (lf 1581121) (lf 1581121)) (node (lf 122610379350227) (lf 1103496267982045206) (lf 122610379350227) (lf 122610379350227)) (node (lf 1720444884563640382) (lf 999900283352629284) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88253503491431971867082756) (lf 94560953106456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 954865381221548084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332287299617) (lf 134704134553680) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 8191327255104513048646) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 117653515862040) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712327) (lf 1035930175722176564) (lf 1712327) (lf 1712327)) (node (lf 123710025212121) (lf 1103490773108179006) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1144031961552699416) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8486457139288823463994) (lf 14966972615) (lf 14966972615)) (node (lf 9076870067985174806694) (lf 828747003763834900) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 117656804573208) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259543) (lf 963875879145439260) (lf 12819259543) (lf 12819259543)) (node (lf 52232775720983) (lf 9371954913417183887446) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194321) (lf 8781442895090918227990) (lf 16175194321) (lf 16175194321))) (node (node (lf 6375612447) (lf 864793392365174842) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 963886874261880872) (lf 106115691389105) (lf 106115691389105)) (node (lf 121510733373595) (lf 1103473178505953306) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203773386943) (lf 7674737337554715590692) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3211583) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 105557411659800) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 981896874993221684) (lf 13758980291) (lf 13758980291)) (node (lf 6778806339) (lf 1103500669920936016) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1144050653250650136) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 9371864829330008408128) (lf 132506252353743) (lf 132506252353743)) (node (lf 130857723052202) (lf 7674584206371291693076) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1252017190694215698) (lf 102263909990428) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 34638576050203) (lf 1144030862041055260) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 8191210137324945391642) (lf 2007219) (lf 2007219))) (node (node (lf 14966841503) (lf 1008922873824018516) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1144039658134208552) (lf 14161584323) (lf 14161584323)) (node (lf 1008927827197329612) (lf 1103473179177041956) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 1008908577555300376) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1035945568885194804) (lf 112713566560397) (lf 112713566560397)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 981879282806915100) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 8855464081656258527296) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897071) (lf 7674728321559367811092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48930482233365) (lf 117656804573224) (lf 48930482233365) (lf 48930482233365)) (node (lf 532509) (lf 864785690750451752) (lf 532509) (lf 532509)) (node (lf 66526963769431) (lf 1103496267310956556) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 972878685319921696) (lf 8523800663) (lf 8523800663))) (node (node (lf 105563922088080) (lf 1144034161180262490) (lf 105563922088080) (lf 105563922088080)) (node (lf 14295802051) (lf 8043618180232095678508) (lf 14295802051) (lf 14295802051)) (node (lf 105785658228184424395685918) (lf 1103489671985922086) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293455) (lf 999900284157935664) (lf 3293455) (lf 3293455)))) (node (node (node (lf 145138219417616) (lf 3539285) (lf 145138219417616) (lf 145138219417616)) (node (lf 130304007577771) (lf 1117004865827602456) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 1080989262411497524) (lf 5436465223) (lf 5436465223)) (node (lf 16040911075) (lf 7674593209172499939340) (lf 16040911075) (lf 16040911075))) (node (node (lf 1204243) (lf 9059893259) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 131948911951900) (lf 1466531) (lf 1466531)) (node (lf 1531272257522515988) (lf 9371909876321398472788) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16040911055) (lf 6493992586751244533782) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983952621706) (lf 105562176487476) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114341567) (lf 125351036878888) (lf 17114341567) (lf 17114341567)) (node (lf 16711885015) (lf 1103503964429336596) (lf 16711885015) (lf 16711885015)) (node (lf 16712130777) (lf 828759099465662500) (lf 16712130777) (lf 16712130777))) (node (node (lf 11476983971) (lf 105557411463192) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 9371909854331165917228) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699579551) (lf 1103489672657010736) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293467) (lf 936857586492899398) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 139646432772120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777861) (lf 918839882200645684) (lf 1777861) (lf 1777861)) (node (lf 123710025179297) (lf 1103492972534120516) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1144034160575987736) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 8043744288718243676218) (lf 1712209) (lf 1712209)) (node (lf 1974501) (lf 6125039689778361270292) (lf 1974501) (lf 1974501))) (node (node (lf 83417800140907063963435012) (lf 125353386082328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577454231) (lf 1035933474257109020) (lf 16577454231) (lf 16577454231)) (node (lf 52232641372183) (lf 9371972927815693402198) (lf 52232641372183) (lf 52232641372183)) (node (lf 16174948529) (lf 7674728322658879438870) (lf 16174948529) (lf 16174948529))) (node (node (lf 4228112407) (lf 981886982408585274) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 1117009263874179112) (lf 106115624272048) (lf 106115624272048)) (node (lf 120410684874907) (lf 1103472079396962336) (lf 120410684874907) (lf 120410684874907)) (node (lf 140203706269886) (lf 8191291207615796346916) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 119852807651352) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 1144026463994478644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504023779) (lf 1103512765085892696) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 3285391) (lf 1302667) (lf 1302667)) (node (lf 62125695688745) (lf 105557411561500) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 8043744292016778559552) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941733) (lf 6494001592850987663380) (lf 1941733) (lf 1941733))) (node (node (lf 1252047977422446610) (lf 116557561364508) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 102816351084699) (lf 1080981565829988380) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068439) (lf 9371981942711529554020) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 7010501426313609642016) (lf 1859795) (lf 1859795))) (node (node (lf 35736342732825) (lf 1026937272601968724) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 918828887084269612) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701911) (lf 1103486373316771876) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 918839882200645656) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1008926169741606964) (lf 114912724033677) (lf 114912724033677)) (node (lf 125909316706469) (lf 8781316788803793485836) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (node (lf 132503030833297) (lf 1080958476085461020) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 8265096220299510841420) (lf 14295916739) (lf 14295916739)) (node (lf 69826438291503) (lf 7969930269934786052116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 126452897726504) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1008900880973791272) (lf 1564735) (lf 1564735)) (node (lf 53332287332377) (lf 1103469879568367636) (lf 53332287332377) (lf 53332287332377)) (node (lf 2040055) (lf 7969930276531855818784) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453079184) (lf 1117015861950873696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295867589) (lf 8043645201829859950636) (lf 14295867589) (lf 14295867589)) (node (lf 140202833862875) (lf 1103500667102363686) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 7969885249331675054128) (lf 3227925) (lf 3227925)))) (node (node (node (lf 614411) (lf 3178841) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 1008922871206674456) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 1117019159478976564) (lf 6375989323) (lf 6375989323)) (node (lf 16040911047) (lf 936849886958714892) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 136348502523915) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 918836583665713180) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 8486529211176512684116) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452495) (lf 7969732112650693017622) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143888236557) (lf 116557561364532) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 139646432870440) (lf 12819325087) (lf 12819325087)) (node (lf 1117015867454570708) (lf 1103473178237517846) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007277) (lf 7969786163542802956324) (lf 2007277) (lf 2007277))) (node (node (lf 15235113123) (lf 119852807454744) (lf 15235113123) (lf 15235113123)) (node (lf 1468229559387742274) (lf 9371954890327439704108) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9371954918371161129118) (lf 1103500667773452336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244321) (lf 972891881070067792) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 954857684640038936) (lf 56628003282983) (lf 56628003282983)) (node (lf 50033081294923) (lf 1008911876090232884) (lf 50033081294923) (lf 50033081294923)) (node (lf 123709622460577) (lf 1103512763743715396) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385041) (lf 3391845) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1117015860944044056) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 9150548933142830039098) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040960171) (lf 8191075026037589147668) (lf 16040960171) (lf 16040960171))) (node (node (lf 116558232961156) (lf 139647037456408) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974287270038) (lf 1144026463994478620) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899))) (node (node (lf 10805829783) (lf 1116994971229945914) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1026940568519524392) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 134702523744288) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3195205) (lf 106501) (lf 106501)) (node (lf 90067113590792198824411146) (lf 131948911951896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1026937269984591924) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 3408241) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 125351036780572) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206673) (lf 8265123235300205346880) (lf 15101206673) (lf 15101206673)) (node (lf 16175177933) (lf 7674611227969055965204) (lf 16175177933) (lf 16175177933))) (node (node (lf 963857191810515078) (lf 136348502523932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102816283967642) (lf 1144034160575987740) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798002144061571222) (lf 1103464381473275916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040053) (lf 8781388857392947822624) (lf 2040053) (lf 2040053))) (node (node (lf 53328528744465) (lf 1008923973335646294) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 1008900880973856812) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 1103496268921569316) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 8191246172719034187814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1008911876090232856) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1117012562409111604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9003074083391570215076) (lf 828747003226963980) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 105557411659804) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538181550126) (lf 6051252714582900473878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 85232590831888008332066826) (lf 94567060111404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719620923834398) (lf 1144008871808172072) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12691900403601495457816) (lf 1103478675661520916) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16577781975) (lf 828753601907441700) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885984291) (lf 1117018060974129252) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 9150503889449974857772) (lf 14295801989) (lf 14295801989)) (node (lf 123710025162911) (lf 134702523826218) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277079) (lf 8191291214212866113584) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 1117009263874179096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 7527136375461634375738) (lf 7449862223) (lf 7449862223)) (node (lf 15503777959) (lf 6124994653782087483412) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403111059) (lf 2684551179) (lf 10403111059) (lf 10403111059)) (node (lf 12416606359) (lf 1008908577555300380) (lf 12416606359) (lf 12416606359)) (node (lf 119311307415701) (lf 9371981933915436531796) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 828753600967917590) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 125353386082356) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 1116994970222805032) (lf 17114325167) (lf 17114325167)) (node (lf 1558297154224275482) (lf 1103489670912180246) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2089087) (lf 891813892295540772) (lf 2089087) (lf 2089087))) (node (node (lf 55528357437477) (lf 131948911755288) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430036163) (lf 9371981911925203976236) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018385) (lf 134703329247300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 7969930293024530235454) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 1324114368627277863) (lf 1035922479140667416) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 12175256455500754599946) (lf 1116998268757737524) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1013431976446263456) (lf 1103512763877933126) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1144039658134208536) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 9150593969139103825978) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040681643) (lf 7010501419716539875348) (lf 16040681643) (lf 16040681643))) (node (node (lf 14228299908) (lf 3489890315) (lf 14228299908) (lf 14228299908)) (node (lf 16711688377) (lf 1026937269984591900) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415303) (lf 9371972930014716657754) (lf 135804250415303) (lf 135804250415303)) (node (lf 1666396739890462770) (lf 7674566195271317061658) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12819095707) (lf 1116998269764829248) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 1117015860944044072) (lf 5570617411) (lf 5570617411)) (node (lf 14832853197) (lf 1103496268653133856) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7674638259462424887334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 918836583665713176) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 1144030862041055284) (lf 114912724082885) (lf 114912724082885)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 3506545) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 864785690750451740) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 8486511185782886891584) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 936849887495585812) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 102263909990440) (lf 2214797335) (lf 2214797335)) (node (lf 483373) (lf 1144037459110920220) (lf 483373) (lf 483373)) (node (lf 1777753) (lf 134702523580428) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 7969741125347505913888) (lf 8523817079) (lf 8523817079))) (node (node (lf 87046201075363972919820304) (lf 1117010364661170262) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953868503918561476612) (lf 1116987273641361452) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69825364418591) (lf 1103475378334548006) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 8191327237512327004198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972293469110276) (lf 3375445) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 3288702989) (lf 1144019866924613656) (lf 3288702989) (lf 3288702989)) (node (lf 8707854107422429315212) (lf 1080987063388209204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 65428391780423) (lf 7674566187574735667212) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 119852807651356) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 7969714098252183502870) (lf 16175194287) (lf 16175194287))) (node (node (lf 120409073901723) (lf 1026915282100977708) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 116553870114856) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564384981) (lf 1103490770289606676) (lf 14564384981) (lf 14564384981)) (node (lf 206716307161176) (lf 8191102056431446442020) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11208532131) (lf 2684583960) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 9150539918246993887276) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202699612375) (lf 1103503965905731626) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162395) (lf 909834889216999492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 81000833945388945089052676) (lf 3211615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1026938369496236056) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 8855301948771138011194) (lf 16040730831) (lf 16040730831)) (node (lf 135805726941383) (lf 7969669061156398088212) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161240211) (lf 105562176487448) (lf 14161240211) (lf 14161240211)) (node (lf 12416508055) (lf 1116994970222805020) (lf 12416508055) (lf 12416508055)) (node (lf 9003002017000365523092) (lf 9150566962934502342742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792661942320) (lf 7305703369191469744150) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302559) (lf 131950724382772) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 1144019866924613672) (lf 4362592305) (lf 4362592305)) (node (lf 122610379350219) (lf 1103500666028621846) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884563509310) (lf 1071957877390688292) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88255274378863047984037892) (lf 3489988632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027382981) (lf 963872580610506804) (lf 14027382981) (lf 14027382981)) (node (lf 1585320401457315920) (lf 134704671424600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 8781650087062056714310) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p38162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f40604cd38a1e334a8c3c79f0101461625a8620a3071bdc24c5181870606ea8bfc37d039d45f603690e6a2f720f43d3479d80de1e748a948c38cc6230c4515105a20a07028bcc39d083d427e144909ea2ef038c8b95175907e212e46b884aa2e701d414a80c08f7f028c3df88d50f4e018c0029144a2e30b3c06050c981be07222e4c7790b91210605190c902511f0e05187bf0f86235446387a7108245be030916d800e0faa814d029093545ae02b8297018145a60339167a1d607028b2c6f50935456e0c5806b22b5458e2fa849aa2c307f48afc3430579457623e85f2a2b703b48735159895a03028abc0ad05b5455601b8080a09308bc1619049213d454e232839d07d9454605187bf11aa214c24c47c98f92028a8a7c77906b1453609f8128a04f17ec813514b8f56215a8a4c7bf0145451e05187bf11aa1e9c03151458422086a896d12d0145230e46c88c30e3d450e38782daa2830334033513f809a045289ec22d0076017a89dc7ab102944e685f8066a26f04fc066822f0506200a89ac03d00c144ce1c182c2a26317ec24d50ad82fe02a405d87790daa0d5c37a837d05b5200e8688887100608640078005215943463d787d921a144be3bc8356a25b1f14415c8af105544ae38782d6a163028c85881c0a173005405190b90f2d203e443880ea25301540d2851d026d448e0c5806b224520e64638838a24f078413c51258e1240b2423c831108d448e1aa8155105a221c3f3479f8f3e028a890c04904d2447e0f082068f831f0405150278146126c81387be821f00e4066816d00c21f34087511da1d606ea88dc3870639446617c8392a22f292c19e8a36a22b031403e806122271eac3db511181da049a11bc327046d443e26385ab0aed44362d58d2aa217130c272510980da08da883c233100e2342882c7d50fdd440e42e88310f791eee40788870f75438e03880db04da438a403c8bd100d4266051909900c11e8e26185510f45440639f8760a1ff237c43cc8d910f1233646788cc8f8f1f1c051486d90da224c472486191b2218287ec7470b5e1dfa87dc0d9212d236e46e88db21091f363e688d70f5143e623f80c0a1ef122c2f74abd867a2af287ac7c51002028c3668220a1e708e4405c0a32172202a404c8d5101143c619e8bc0a1df183429c50ed83b2198411047ff918e1ffa875c7ef0f57231c3d550e9827e06ea873c0a3219204ba3dac8d70f69426e84d82bea1cb403c44a50e38092022a86fc06d03b2435c11c87fd0ff7235c405479f8f7e23543d9479d908e028c3cf87c88f2b1fec40187950f3a1e9c42290dea1c31f0c051479b81461efc3e187950f361e9c42090dfa186018a86ec0a307da1f0c86dc8c71081436640188871089435e0ec821aa1ab0e7428783f2a1a703b486350d180be000c09350c5a18a028a867c077219b11e406050cba192028a863d0c701451f5646387d4a1931f5446387c2a18f1f148208126a18b1f1c16088198f3a2062861c00707d9425e03890968fa323543e850c180be42fe0519099a1321e9a3f2c8af0fc942a685487faa17b062409350bb91aa1fea3f0c8d70fc120f646a883ca173235c3e050b787160dea85ac7eb037942ce06981bb014642c684c87ea82cf01cc0b350af81520b4a3ebc7d7115e2002856c12700be42ae3e890a991aa1e9a853c7ed214b235c3e650a38f3a200a850c0d50375084640180a30f3a1f1a104c209003a08420b5c07302d5427e0ec821882d703dc0b5509d857a426e0518813213323543df5097808e022a84ac0570546077c11448bb91c61bec3d0c7a11175424e39f87a50ef9424600f8031040d423e039816aa0231cfc808508d8e760f3c2d284f8a1171cec2b0876ca11307a40f587348f47139c43287630f46234a3d2c7a511b5421e0d88600a10b1cfc3bf50839196207646c881c8f4b1e944648762a10302fc2f8507f8e9e1cdc18f876ca0fb1cfc3b1507ba07600ca83cc6010982223c83bc86309cd2fc615c8bf0a0eb0784024820aa0e7218446c888ca0e3131c2bb506f86862ee2836c4c309cd41ae2cf877490c7233c43150698e961e2a43bc87711ba2322833c0df05a5231638f887b119e2312434c8dd10d1419616882c90181418e14f824c87b7169435d83db08ad4186358859f0852115a82fc77b0df2417646d88dd1169416e3af90598bfe415e46688cf111d415626084e4a0a7078c0f08336a0a314b42928100a09f03cc08a453b875614ea826c0ef0229412e08a802d041941263fd88d51025411e24381a50a5a17aa412c8d51049411605680bd0391410e4219041915e1f5a81fc6690ce61cd281ec0b3017200ca81dc1e303ca1cd281cc48b018140de07a84dca06b168c22e503388fa40c2765ced51d02142c7655031833617aa43ec8d510f907462d184608397074405481caa05f1afc3ba502d81be0e3416d502b892e40a641e902791aa214a812c29b0de514ee03b8481085d14d629d872b0a69408e30a87748c1318243ba45ed833607243058774887f01dc1d2843e8bd317b405e85e8887f10fc23c842ea043079c126501f8ec2190c80ec8cb112f236444b501b8e4a406635f90178b461dd280ac4a3096e0302809c73f0d0e1b04808c7610efa2324807c8dd11b540363a1854b0ec5402e07f8164a013133c2688032a00f16ac802c4c70ae9) (ReplayFast.packedGroup 6 0x4ad63ad8316a5670f54958c4cb09f94abe2d785470c014ab61ea8500a557132c27d52a9848e0cda953c6310d454a462cf9290a54b1d6c39a52a38b5a15e283bd07710f54a8614f837aa53f1fdc42a529d91961d8a94dc59f25331ce48da488f911a223c43088cd09ce1c543b15297876e19028b8c4cd0b210b1e1639170a52b1b8c06052938d5e1dd2948c4290b214a3e2b48618a51b0ffc27c528b859a0e4a944c2470d4925f61238330926b24d41a5897ca50f0b34388528580de01a4941c49308794a06887887b24ff23343b1527d908a436c85190e10016086a93dc07101b2030293cc01b040d49de2cf8596a4eb012c0464359864e0d62939c04d041949c63da883e9cd3034406280cf1cd149be1f6926da2f6018a935c19524a546260cd80e1231149a628788d5208604ba933c7d10f6549960bb807ca4c70a141c18354a4c31ce4106525f8c6a1a8a92ec28507061f1c4168354a4b700f41f69259a2f6018292bc299070e450a2eec5dd09a6164292ac19d01ee058a929c58b201549463a9878aa23b0e0c0c2911ca49f063c093524d8caa0f8c207859d09f5492e269859b0b961642924c0f1032a058a923c0cb008610e404051f18d5e47c2922c16302ce03fc2c852438c261dd2920c03b00c546de31e91b6a47f0a6c91f467f805e03cc07a83fd0cf319e433f8734a47f1c2c16d523d81be43ec0238271011a047c91dc5a524731cec3ba52378baa186291ac199038d0ebe2b68320875b0ebc1d68734a467211c1f5480b80da0a2c193880aa46342a410d522f8dc21e22916c7ff043144f60ea913d245742a410c50d9a1b208728a1c0e3228548a624383fca44f05bc0dd522588d2224a911c05503460302910c7530baa1e3290fc03708724876030921ba22601fa90cc7b110ba126a90bc6b10d51485635686db0d4d484e14d870905ad48462359150a32b01548ca520f84de1dd2906c28d21c1482e35b8774a4130b9419b435f86be030281cc1a72071481e37992058c6a1aa2901c55f09964232900c5fd092d47fe1cc83eaa3fb1b7406051fb8a0604da8fcc6b304f547de4188804a37b068c02a91bca3eb004c1f651e78916479a8f9c30f060e1cd281cc2a7207147c631886a8a1b343641f851ef8f9e1eda8f6c6ad0d5147ae8a58496a3d343ac0de51e78f0e47528f2c7ab00c1478e21c807ea3c317f40de51df8cde0ff28eec7d70441114606e84510119476e44987c90f4e211c8b68062a3b31cdc3ba51d78a1e04ba85ac8932169475615386f2a3a7138c08851d191061b4a8e7c3a307f947360118206a397140c32c83fc84e709cc3ba4155864605528e4d03b041d471e3d58062a2b7033c8ad51c587320fb28e1c6b304ed46763588774a31b0374227808ea30f0d2c03e43a987520e9c39a5183831a224a8bcc05f215642f28adc6f708d612628aac7530baa1e228a6c8910bfd44ce8998136a29304fc85e5137849e46c2899c75b06290c6e017813686270c4c396831aa26343641f650ad88ee42b288ac069230d43d614890f4a1bf035c8c1479d88da1e72824c283209108de0368236a1ab034424b504b88d244c246ec2852265236603791788b9311dc2e448d7851e456a46ac46f21a9043e075810e919f01a488a48c7809a412a460c183233922f602c918c9167060c8a648b1830644da457c46707d922a60349154914f0a2486f415580d60552040c069010108e6036823882af01ac0ab415b80d6056a03ec06900f9106e037841a82b301ac0ac441980de106220ec06f083901fe034807e8877124c21d423d80da08f220fc06f083d08ee036823a914b233c452486b919e21aa44cc8cf1131214646c8850802b231c00a4871918e21c23e7c8c70f9d224e46a91488f2723543c9484991aa22a2419c8d51091208e41988228fbb20cc3ee489191262242432c89310c9228645e88a6913722f444d471f91ba1c7a444c8dd114120c641888b2910f20c44444875906221d242ec83110b920ee418883a9107221c45847f9910e1fe2439c8af110520de45788728fe322bc3f8479791ae1e5a3fbc8d7106d1e6646b87f68e3f230438f40158f3200523cbc79700291e4e3c98014a23b033488e51c1864e062c1458354a17b03b485e51b9830246e2845c74d2115418e03a9062a37f0134827442f80ee10ba049c0710125023e038808e8453015c114424d80ea0932810c075204113ee39d84fa811b01c4046408b80e2022a048c071012104de02a81368caf1ce432b45018e76140227ec73b09f913e639d84f889ff1cec27f476d8e6e1db2805c07320150596039816482c701cc0b1416980e605a28dec2a721f146ee0a581bca23b447402f51b980d603ac0b68154a2d317f48b451b78c7600ca8dac6bb0ee946ce35f8276a3630a140698383057944b635f8456a223062c88850338c2240ca2dbc5b90b6e44b41ac51af808e04528d6c19b0c1e07228d5c60f03950ff602c83fca353066c2f951a789ea047a8d2c5ef0be2134c2cb51a38d6609e2416c8871059213e418884ea34312ac22b47df91aa1f7a8cfc06901920974020807ca33b03a409c8126a33700bc1f1519980e606848c5417982f206f28cbc1f9203d46560cb80c0a32700c41f1519183be08328c7c3fb0a71202e405823c8f8b121c34340a38f8a028a8c6c0e308f603028c5c0e32313)) (q (ReplayFast.packedGroup 6 0x132c29c54039292153c4a24f51817202d43a694029e2b08b47b7499ba8120c7c7f8899b00aa3c5c80180b5014e073c7a8813f00ae3efc05b88f5045e450c7ec499b80aa266c78a940d281d50463fb83bea81f015402b8efd016e02d405381cf1dc2052c47a822f22863c12a06c31f2811266ea04831f00b2266c2858ffb028623d402b80591f6e02dc11791431fa1266ea04831f00aa3fc402c853513360d0c4b8540b8d220832a04cff1280f1d3c3b6540589a614e2a01c74b0be1500602a8edb9db604fc0a28e7a9db73a4409d8edaa7df08843eb812ea5cf0c7c0e74941929206e44a04ff1816a4fbc05c85670be23fc275ac05700aa008400b8efd0276046c75a4ff18ed610447f8488ba5ce222a9ffc0591fd145363bf914d11c94ff64a0834312754fbe3b593eea7f7098c16953af91f223f619e88fc93174eb49d74977867a262a4afc97712ae07d40fc895ea7f326449fbc33d12e94fd61a188f8930b0cf44c253f380ae01541b893f185ca0c729f7c69308224fb49f74f67845e08b47b353ef80ae3eb405b80b5014e073c16d93ef1f8608bc47a53ef80aa3c2409f8f44a7db015c02a836706254fae08592e0a2df1eb4421916ea4c7061493153e98f2a086a9f3c72f0e6607c29f2c19d0a4204da9f1c1d527c30a4410d53df87da028410d53dd892e471e8e38856a7b7007c012802b0062402427e53d98c6a1aaa9ebc67726b14f5605e80ad039d4f4e14e826727a31ab416b53cf888e4f361d2842ea7971d543c553c9850e032487053c78b16423a9e2c57302b5453e0c98293229d4f0e0c480ed025d4f060c887c6a77f036404553bd8b1a14ea9ddc28904414ee60c7812e8bbb167c21085dc925f24bc36853b7868630229dac69b0e694a362ea855d0c32132c9468532a7671b943c553b1826e0c7258fd3b1276627cc0858b1ea767041c0868a70a76328cc5718109186d4ebe4788903021a23e29d6d3ad123a042c49653ad8212041c4b64977a75a252c0fa8976a75b07ec0fb893aa757015409b802701814ea602b8229005203029d3c8cb112e19029d2c7410ebd4e8e26592a4a7431c6c179539f8eaa0d9c3c65083a73e226c32187130e361d8484182f2a73f207c46882f30e2e1d829cec19926194e6e0fc82f3103e208444d88650c861c642735399916e1c029cbc42908bd4e5631882410d494e4e3ad8532a72316b42ba538f87920f64019519b8036466a9c6c04b0125481603b807524094e2e1c7937d85521bea918c1f30c8522e644c88b892b748c4031495992b24df44ad538990d2144a9b3c10926f13c3e0fb86489cab159c9b34e519e1e39542198e509e1f10d421b8f0e8acb15949b34959867e2562272c86509c91ad635a8774a70f1b043be4e879d223a1c0b78e3e91f7166c47d4959867a25629c2c071003201d4014820d04f54e0e038807504f209d435e936ea70315a427c537180e201d41669370a6ff1dcc13c537d869225928c7c757231d4dee2d0855d255525be36a892f91061f1a482c59b039123ee03b80730b9e1652479c8f3125e23ec0868904925f0424083896e91e723cc490810b125d4de6260854509cd4dde3338734a6eb01c400c807500521dd49b9d26104f54dc635c8278a6df0064014820ca6db175430d536b8b5a15da9b4c03700c2444c45453678e9a1db272cc17702da39629b2c6db0e2139860b98e60a6c70a740f38228a6c342ac093535f852e4d629aec04b011d07be0f681ef0e694d6e03682810f8d4d660ef8228a6af11b41ce83f322eb45d420f5355874e132c34483e2a6a7183c2f8535181be0e34169534f88e20e7433083f2a69b19841f8534b80de11bc4495349851e064c8705347845a07540fe5345819e03447b65343828604b29a0c5f70b8d4cfe06d8265011d4cf60cf832d02c54cee3a2877ca673037c99bc19901814cd6387838d05a94cce06f933183360302997c29504c64cb60f0824c91b7236c464532b87ee00ca98dc05526354ca698680c100e60cda993c4350866390a992c6fb26471e844685259a4b20faa990ce4b028638c287fd0ff0aed4c7e35586b1085d4c7643a87b0a637016429a531981c20364724531788ce49b41f85315806e10d403f53138ae61062408c83110214c46026811aa61f444c03e51d3808a474a986c075053e0302985c53b26131ac4352530789c615523e6c4e30f9a0182982c0e901da38ca3e6c7cd02214c0e07e908ea603014497fc65504194bf60288032a5f7075c12b9108a5f318dc97bc7590e694bd616586bf010e09e2979c28103ae094411c50cb8306432c09652f1865a418a16ec0db011d0b5616e80ab05a94bbe1ad82e506614bb636186faa5d74b842d792e990be4b9e807877a979730341a48bcaa5cb150483c486390c615042d792e1069e21841c8888d03521802971c6250c854b86260854109cd4b7e28284e6a5bb1b0c7e052db91122252431c4c110c54b662a085af21fa180496bc89111c9218e2a090fd09ce218c47052d58b421dd2969c5a109f14b462698592823f03c40b14119823e006c08c52cf899a4232966c4cd09f14b2e3568774a593122c37952c781ba12f2962c6b30ee94b0e2d68600a583167426684faa49710a492552bf90c2225c320871909c94af6260886109c94ae635792b8a577133427f52b98e721dd295bc75b0a79) (q (ReplayFast.packedGroup 6 0xa2c11b504b81aa412a46ec0d311b95236238841ea91711b446c45c983261722876c28d21d9043e0a2810e919f00dc46753818b424e02a28c05128a151262329448a88f0684a2354898342507aa01c03f2805449614d9124a72b1acc9ca5487832e04da946c75325194f9607b93e49153031445452a78d5e4a9a9e3c1a1278d50de3359436a4a706849294451808e1142810c29d2041521633093e8a907122c15080c0a903124c2ff547f8e5a0cc2a3ec5690c4151ee1728314a8f3042c9bc547783f2190aa3ac55f09f151ce1b393caa8e307dc971411389c6044aa37c02d003608323e1c7c30002003492c546d912600341f5531fa63e1a92a35c70126461d92a34c0cf27d1519e39983188c0706a43015465a1560182a31c38d287d51861cc83eea8bf0374048545d84a246c29f4c95327d14eee0ec93ba9e430cf419d8a269cc30d2c1a68bbe9cb7396c7308f20a8b7168427d4d338e921d0c3a38d32a8b31d6c29683189fe300dc7f8545791721bea9e3c0ff278d51562fe849aa8a70754147821895832b0456583bb15855146131944f8caa51360f0820aa89713342c946398c7200ca3d2c73f0f4951261cd843308313fc6062930f00bd3dae7f8822f1ed5511e241858d0bdd5116358863b084e1a8aa21d443288a2aec0fc8acaa88b07d40fb8ae2a8872aa455b81fb1555510616986b905b524164828164a87f037c0e3543d80ee0154188830921121cd41d98032a877007c08a5439848e09daa1bc7290e461cbc8449435852e08a2a19c04b01154a7e21c80430196119c1cc929f23fe20fc86d87f710ae0efc2a78496a53f10e402180cb0a8a15241df929f092d50c603580ed031242e2676c5450a92152c676542f8732119c21c8043248e44543db812521b60faa9d3c7410c4a4e9c3b04f4b8c4a3d2c3b0490d921a016402a85410a9a241c48a85350b521d329f0c66127c150b605380170115504e0bb9412a857169427f54298e4a1c8429e54278d761ce480b47a58f4a1deaa12c7fd0431508e30694218ae217aaa0fc58d02c950760c180d31081396e0bb816d1cb5506e3a68914a8334c6c4db54178e561ccc18e54158322143c094541384ba01f29e8d3d10ee950361a382bca817167c22e4f6b845a3daa8e6c0172399500e0bb9402a80b01b40ec8796a807031c03f54018eb60c72905c5a324151d9e01f80c70ecd115612e808088a7114c22a53f583aa08629f9c6c30cc54fb63a18762a7370e348a14931869624c286bc28921ad44f6116913ca5b3236c880526f816e029c16d51ef8042005c39d811a932f1d549f941dd867a265a0edc1dd03b61c7a7a5c71f11913cfe42190db2082438400481289e2b1cbc39485389df7212c3fe4eb5851e200a49bc981069624da4eac0b5014e073a3b3c1770ecd115622a877493771cfc3bd49ad88521a8a4d3c39d083126862ce8774933704e4300496d9122180247fc0b5014e073ca00476780fe47bc088474d8e9a1d9c9fa88fe8e9b1d343b58767016a029c0108017039e50042b5811a92a7004c002926e8ecf0c7c3b34947807a01841e087f70f5124f6312864092030b341ca47678ece1d344cd848f017202d402b890d0ace1a4c348840f1226124c480893d1f6241842f5493d8ece23d405c80b5002e008c11693ed0be208347be47678e9a159c4a980550e9a1dac3b3805706320b7c189835b27da14fc05c80b50be21a4475a896d127a268c4dd894712e2042c9cd493d8042005c08d94010352008400b811b069e50041c5893c92db008400b811b134e25d40858ec2927b24f44b692d9130524f600b8023041a0cf47b3893c92a715ac3a6494f8cc21bea4a5c7a7107a0faa4a2d27100fd250e02d90b892830834487c6bd0ee91d3683f874d1336243c05b80a7002e008c4a088ff0d261a4416d8913041a505c15c8f14928302d405381cf002e008c77d822d2816504a487c74f016a029c0e7805900aa008400b88f512823b7c7a5813b121e3a54a04811a921f123c02c8949128e143420986930d221a341db89531296253c2498625128619041e7889d09ca25123a6c90f129223d42a494030e9a251a487d07f133602d40538057002e008c3a781cf13421a4c48781f90d220834a028f291e7e17f448649a191f225d42a4854f12e250244b6490f891e016420986911392275424989a1079e26b42a7890ea80b07e405380b705b601541178ee702860d0c47f53fd8e1a1dd2772c50b1dc9496e1cc925a9fe33d641188f9c9edb44ec15f499b816a503405381cf016e266c47f88f50d261a4434682db1226243c48882b90e0222dc44b92e3045a243402b8f39036a23c27a8c0b9016a016402a85f1280a17ba4cdc691281a02d405381cf13363d447f880170046083479f8f6d282608b49fe541380aa3bbc09f8f329edb3d4405a80a7039e3cfc00b8023041a02dc0109403045a3db408d869305b6503e11781491d353db67a880b9016e02d405394090bd61334349908d05b612f41178f6ca8072524a0185492812251a79fc017004608340108efb282a503c08d9409282615244a4897503f2272277dc05700aa3bec09f8f3ea82f23e447a8057002e008c106890f03f23d72a0ac05700aa050c0a48e76a81f015c02a940ea827005c011820d00ae0154483894712e226ec0fc940f82863b92a04c05900aa) (ReplayFast.packedGroup 6 0x51aab02c0bd0979580e26a83f70769266e9bc899b0a25580615a86faabff135439a55fd89260ad4a3555fb803a00b408d55f98b5e53aa45fc891117d57de17c8330abeb23444508664abe7123c2d485feabe31b043c455ef8a9e2882af6c793106a0f02ac4c5270e694bde39c862f25ed4dae261936a97ab2f54ac455eb856a4c92af4c2eb0661108623e842108ad579eae68330abcb04dc18955e389061214aab55e197660d1460955dfabbe31642d58c4cabbf16bc2d68c40abbb2d6c1a28b42abb72ef41a28c1cabb30a5406d82d6abaf0ccc19a80752b99575603980750669574e2459030aba3132ca8e55cf815a17aaae6c2eb05da00caae5c0bf015a0b5aae4c0d9039d571e05f85eaab8b0cc4ae1c69d0e69429e08890a7037957061b0878c8d6b1ce435a5475899651d29d8c35b05ca4ec2adfc5b913754c969929100ab7b1b0c37c55bb8b5e151c3d255b985ca0dc419955b785ca0dc419850798a8241e2abcc5af210d52aea55957899f716b467d55b583f607e45a75589ab12307aad9c1fb03f22d52ad8c5b90b5a3412ab9d573177556be5e0834d15d556b61178facab571adc91d55a985ca4e8aad3c0bd02c956962dc8d02ab4751bc90455a18e620cc2730ce6115d12b461a58ad0ab3f07dc5b7559d8eae1cd25cec1f51739566e172836d066156662ce84cd2b2f014402684feab2b16b443d88e1254653b6a769084ab271cdc172874f0e6956460fd957ca50f1ae49435059a0b241f2aa3c2e506711396272889c957f2afcaa3555583f607e45a35547aa8e555255fc34306962afa565c34b159553c6a78875eab1f220c4224bcf86862f3a5eac34317a956361a48ac6ab170eec95f4bd586922f52ac4c345177d561e60a8345176956161a18a56ab073a6475686611d4556060848a3aaa1f168ca87557f9c8a143c726557d83ea2e2aabdcbb1069a2b6aabcc36128fd55de0fc8b56aaeb16bc3bd5573869a2b92ab8c74f063e0c52ab7c34d15c5222644488c8aadb18943a0901eaad751c45b6556983ee2d7aab3c759063155962699392aac7163c39a556181be0b4caafc0bb038d55761a18ae2aab70d245e844af895e1872aacc75707f614caaabc74b0f112afe1a48abeaaab2aec1a28ad6aaa71d043b05551891e1b043884ad186922b42aa7c5430a9a340aaa6c0e305a5551e1a39546aa970d245614acb86922b2aaa4c2e506b60ccaaa3c34d17595516024808caa87134c95b554186862b82a9fc0dd011954f6320901d20f954ee1a189e6aa730d0c587553795b20d1c60754c588f25312a9ac1f925c554ce1b887550f1954c60fc8aaea0f316bc83c552f9a521504686552d87764152904c165241151fea3f878caa57150c595552985ca549e1b78330aa4b0cc40cf8164aa470a9c3885521811209e24b1c963124b0d2c19e892492c7247c1a08962aa3f11243ba551d8ea61cd2a78c8cb10f2401a589c7570d0d21de58994f08af721dc2bd4cfb8b5e33ea93fc73f24fd546e0788114aa330cec6004c81867a3202a8bc343067a31eaa8ac33d1939544e600833b182954461a18a5e99770d0c65d4cab868632aaa87c4af0c311e8e08587a2995b0d0c6564cbd868632f2a86c3211b59542e017801f023554262078618aa0f0d0456f55058eae14caa81c865113954063a88686a9ff2b941a38c1aa9fb53aca59d4b311c153ee39787290a6553e618b94f7833a03dc0b254f583e6195aa79c71d09cd52ae1b094aa96270d2c1a18b12a9e32ba41a38c1ea9cb5394a5c54ef91961d82a70c8cb0ec952dea7094b6a9db0d3c0a78332a9d71d14361877aa9d34b8c37d822b0cc9539e07182daa9c70d2ca7154e586960d0c58854e386862c22a70c34b06862c52a6fc34b164d5376086810b13f5536e01982ed29b3135c39a54d7a57e232aa6ac10d0216279aa69c5ad25b15346028820ca99f0d2c58654cd81ae4542a65c1090f45532600f820ca98f06541c954c5890a1c42a61c54d09d5420e0fc9082a98302ec0e754bf8c0a415e82b876491b7236c3b154bd816e00caa5dc3d10cad52e65738347183952de575834718410f7e1ef94b5840a195aa59c8cd220152c66b38d5b0ef235a2a57c6c3267552560ca81c6a92306540604b0b86960d0c5854c11821604344f84b3186962cc2576caed29292c16608834b06862c12608cadb068e3042494c929292152b60dc89e2a9571a7c3c754a9880e1a1c34a54a798120d0457354a58e961e32a51c54714d5300e19e89e4839b06540e64af798060d2c19e8af69807300c1a08ae0a9435274a4fc33d06962bc2a4ecadb06822ff2494c34b068624a2576c34306960cf4576549b980a0d045715495a92e5252a4cc54d0a82312aa4bc34706762b52a4acad706822fe2a49c54d0a9e28e2a48c91d068e259a9eec0d127b94936028924c9017062c405516981a245a2089c0450225523e0689454a827034ca0953738ede4dca9f9c74527e545be068916ea79301a49e451bb819a46ea975c74725d54d062349340a62f034498b5269832249a21acc28b06b119fe244867e8f3b03443ce5049819e4122482c195120950e6359943888ab010422a53c5831a4f129cbc59f272d4e8e39d93a2a68f00ec9a3534d88ea4d328f1c0cb23c54ce614c9338a6a7066c9a9512b81c644aa932c03f24c9487e065921e846f)))) (q (q (ReplayFast.packedGroup 6 0x250a4cac233017202dc05a805900ae01543ac875513b217c44c88efd1e2219841178f1b1e0a1c24379499193ba16bc4de4975a59626524a4c75300b20154269894892bb157ca0449498bbe14f2362c6fb26461d82119c94904661b1434989ce929f143c45948ed85ca25f2362c2330d1e272436289cb0c4a1d048cb46c58d1608ce4ba86c50d1227340118017041a23b44e782330d821b944e995eb264a257419e82a928722642476c68d0d8b08cc05c80b70de6265c9fc42338466273436289cf11da1a444e448ed8e9a16a4aab89d30d1a272c3a286c3114a52bc1a7805700aa0c7c18948a58c4a237c47088e3112e22943d094e88d8b08cc4e686c5139623b4a3989d291db1d043b088c9201e1b0ca57834f2bd64fdc4ae8991100f1bfc12395a08dff1acc944423384661b1602b80590c6a1d643434233939a267415c80a7016e0b6c47689cb0466085c40389cf0e821d8446888c90f42403c36286ff13a6265c19d89908dff016402a94eb0d8652bc7e98f070dfe063c28784730286593a403c2b900b201543a685a92aae274c3618fd31f923c1c287876b283108ce4e589cd133a0ae405380b705b6015c7d186c313a608cc4e796070e9908ce4e589cd014e02dc16d8057133a0ae47d186c313a601647ce865f00aa3bd405c80250eba253c34a87610a7e142c95386310d5e23444db88072636177c119842f03e652ea4a7c9cd133a272c3a0876111a21e8440380a7016e0b6c15c88ed00ae5a9c4e486310d5e1b147d08233081e53d2362c2b900b2015410b894f1f9e3bfc7e9841113aa103c3628fcd1e823f2c0688183027e426601e9098ad4f1d74b52c63f0d29465e8cb8974ad471a0cb2f5413807e504a8b7c46722dd0d660c58358a4b304e492c51a18b4a46821efc6bf07bd525e1a1949688ab032422a53978d624e5a932c0c724c94b462cd92d0a59b1674966540f81de521a946c5a12519479609e91e4a15b0a4c856525d830a497222dc22d281d116622d877308b15a86330913127c149660c19674916704fc8b79041116600440019258ad3f0b2c16280c0ad2b166cb4a569d8ea21bc43c5569b81c243e294ac1c506d51b863709294ad330a6c999436b86d60da40605697838a0e4ab4ac5cf0c395a4e0da86009e173b0409d8f0aad234bbc1ad826307255a3eb3f82d688bf01c403b845ead1b01cc03b8596abff5984a6c42fd85fa1cd2ad8c72b0e5a0402a5ec0b1297953063f087a88d031a0439a4d1b8156530267fd5b119fe346a1dac4d5076934ce3ad95fe9a2334cc688568b986a442c627568986762eaa968c5cb25a15a1e0398075066d43c603b90f09fb3069c1994f939f2639c412e8fd8ad0b5984952568388fa17c2952c4d325495a068d28594acf702fcb3d567f852a0a6c352567d833a04da857c0bb215d59ee05682d2a3c7010c8f15679833e423a93cc02d24f143c61d280329dbf0cfc8784e7f9dbe3a5409f8e7eacef1b4c418882eaceb03a40945673859a09f276fc13b028a3b7a1d8c3b1085d3f6e18c8315034604da258c0a909613f0615182289eab3f6c7aa8fc111623c6ab38c327140144ce8998312acdf1d64b308734aca300e40304f67aca23d9c7ab566d986a0cf4642566b863259a607d8734accf02ac054837aa9b31d6ca6c566185ce59828c6c04b2319599617b8734acc7146439a565184625942b30c2e90065597e152822899ff16bc67f565d9f5e08b47bd565b93a6271c2d589c0acb31d6c26b82e90e69595e9c9875b2c331ccc18a4a89ac322a242dc8a7cacab2a3cb29c5ab150d59467b38f9aac9f03443e14c81809e046a60fcc1f06860cec6054c1f9902307ab26c33d187d592e09a92b6ac9303cc07a8734a0f3042c83c564785d20c52b22c3210629590e19e899292cf258419d8966ac830cec604563f8ed63f82b1ec1d9101558ee02a80b506f60c4aaf2c3212bc934463a08d10ac730a6c16d4b7d86862df2b1bc739258952cea5989baaa23544451d435f848e4bba1aec35d06bd337666e85430aa229eab1ac017004a01641f184129a270a5416b4cf98a9629d266eca6d0a963372551ccf9154615146894bd997b2150c2a88a1897b32f642a58a1697cb2f7c5f28545144158ce12e8ff0ac630c8418955dbac622f5a5e9d5db17a558c60fb8b84aad355a45d8486d8e8e21b43bd562f909621525a9c34916a512c605685f2893f12c424f80c09a072a442a58d0299c3151c670499b93364032670c55314fd18e62a38ce08c6f18dc31c51a18d6e0f3c8d0562d8b7253b2b15c54b153121b64368512968f0d0c1a48b46a9db232c4648879201e53b42bb499b91962324469886110d222444cd48db8e7e236a93fd0fd24fe23829c4d38911914a062a39280ac5312acb13c6b708c158968818496ac4720cc3d9562197da0d24630561f869230d2acfc349187955de2a8854314f943fe05188730b851dfe3a384c70b7243fc3bf4bc197820d24acf4bc1aaee2f02b0ec5412a59586ea3b8a0eabb70d0caed4bd397a63072445c88b0c0158662d685af14f5585e0fb89fe97a70d245e9561591721c02b09c4830bd5456624e9158aab700c426e506fa0de556c60c4905920a0e4a837c34520dd58461d683fcac1f14dc29c84870bdd5836023811aac1702b42f852818e864a02b04c6c12c0f16a4aab546b8572) (ReplayFast.packedGroup 6 0x2c525f6cbed167e06bc54c4bed837206d44fd4be58536455c8124bd9ab1e1b424eec47708d617fa3b6c6af0ed9276e23b86d693b31ae413b46c9885249da2d9c6c90b661dea4ebc86128f127560678f6d00c5274e2d58600939f01448c9820e938f119424c49c18a8e49fa275c10909d526f63a987890bbe26de241842e936726cc50d854d142d26d65ef95ef17d926ce2a9855117b5268e5ec8be4932f1b0c9718997112e0d3c45b938a933f1be445c8640933b16f4051499ba98a1b7435148e39142238a4ccc4d70a71265ea5790e525c5264e02890f09323110c963498d850651a24c2c89710c2192417884e89307065403980e1219926060cc90b69037035c15f849910ba206a4bdc03901d605b40668157298201824bac2f5060258424b8c1910a0e59d24b3c47323fd255603a829d0181250e236839d07d524ce21b921c926317e40c391ba921b03dca4447cd80721f32485c19123ad241ea019267118123be06e84790886023400f842e91cf051409f8e788edb18c4352474d8db61a92264c59d2895076e264897103b6265c4c646cd827e3bba286c0cf00c5132626485a903b61d341198997275e15243668981201a234c448850c8d9b265c49144c983b64e7c0ed84c90d9a265c4c246cd83b60d0c264c99712cd076e11981db0a7e1db447793ed11a6224426489830b5e23e4286d0871239132626481b703b61db447789070a7e08cc9f688c9201e1d7405a805900ae01540108321276226642d790fd0f4a0d3c360831d0e621a1cb2144c9836e076c3b688ef120e08cc3ae80b9016a17c402b802106424ec44cc853f27da234c44888c910d2403c3a1805900ae01542d790fd0f4a0d3c14986cd063a0b7c28686611e221444208818f09923fec06889b511ce431a32dc7ad00c1143602c805700aa3edc77e865b0a1a1c7a483c53f120e08cc05a80570042242c9d8899892174fb4464900f00ae015487e834f0625241e05b805700aa241cb1d48ff8c6a1bfa3b6c8ef04661db44c089830b5e1d323b6c90b0eda076c05c80b50be206dc11988ff132224344a1805700aa24cc1c489310639250e02a89431d2e04fc740494382760514770490d846602d40538055039e267c0dc8e9702763b8247fc90d0ed623fa486c2330e9a16bc18f890c9217076c1198021002e046c485856b1321242e0db874d1302077405a805700424ec448549339302015c02a831912630b940ee490d80ae015418c82e51331242e1a1899e920f0b9418c476d926208ca0edc0b9016a17c40db823300aa242c0ed89070eda2434498c91512861d32486c5491e151db63b689bc920f015448689070aa63c2a486c0550a8e3c2c4a18ff283b7242c05c80b50be208cc02c805700aa24c4486873f126641f4464900f12aa16bc87e8ffd1f7e3c5c765828f0a1a2674074818f0276049c0ed91dc92ab24cc48580b5014e015448381c91cfd24ce4c9890d846624c4499890d0b5e1524a0d490d926608cc48589bd0e9a255496089a30a9e2432499c931121602e405a85f100aa24cc4de89071cfe02d405392e6926708cc02c80550b5e1d3478b8ecb02762452498c90b1306270411980b5014e015448b85491cfe06a40e7831f13ba4fb446588d310c222449f589b3258225543004913851e0d52485c021002e0452477c93112e106de0db892891d711d40ea96a0836f08cc3ad88ef12f61d544ba81b71382271c940814f2a9226620dbc99b12ea1d6c4db897b046623bc1be873d121623ac483876311b61e944698293112218042ff81ad036e11ac051882b12230cf41aa490b921640344698891210e236c3d2829306fa1cf4499900d11a6224484388c910d2131c940851302460cf4891490b92161d64488873d0e521d8c3d288cb0d821b0c43c8913200e1ab44e4c4150d45266e3ad88ef132727241194975846623bc3ad89c90eb61d544db823311de25d44e08917201a234c4489087127125d64cd89b712f623bc39e87290eb21d8c3d288c90d82403c4ba86ff139925d62ce89b70e42273c4c994eb12e9273e19e897a933702e43ad80b50eaa17c44db823311de266c3ac875d00b2015c02a8021002e046c2b78fbf1e2e3ff476a813b133a24424cdc73d138226cc260899b122d27361a4834b1235248e19e834b1245272e0a8910e936f1d544db49c98a8e154c483498d867a26324dbc75b136e24c44bd49b7846616bc4bd834b1271266619e8998910b20b4442497b8eaa08cc3ad8971017202d402c805700aa17c44c185af12f63c447db88f927fe04fc7a6893b071a08bc7e8497b84661d6c4b889830b5e23bc2a3897b20fa234c448823312e2260c2d7805700aa02e405a85f11dfa23e44dac13f0c0125ee4ce875912f5267633087a491df1d6c11988ef130225c43a6874b0b5e260a4cac0cd037643ac03049558466596c2d785ad1369250e48b85af120d23be3a789550eb626f44778233017202d402c8017004626544ce868b0d1e27644eb820d03f226dc10a82170eaa24542f88991024604944a18f88936f02e405a805900ae3d642878f5f0eaa17c24cec75b133a276c11980b9016e02d402b87590eaa27642f889dd13221bcc96e499d93b61d6c4aa8995137a23bc11980b9016e02d402c87590eaa276448a85f113ba264437986c3042a085c09181251ffe250e1f383e900ba)) (q (ReplayFast.packedGroup 6 0xc8408c8d8b2d915b06b7180d10d725b3401d8737059e0b3412783212db65b0403e87b70f56018c1168dc32dcb1a2cb6156c18e6e0c8439d96c102325b240bb813b1b2e065c6b956e38e6e0b34190870f1bf95b8628582ee9b1705dc0b98d97292a362ab6fc05107c54da60629368adb71cdc1908d3ead9b5b6cb6656dd8e6e0c846fd56db84c65b6639186b92daf1c24352563b80961ce439d963aadab10cc4e396d390aa5b46425841aad9f1e9c4048238ac770e94b1d56cd859a543639b950c938f10cc4e356cba6c61a92b64c73706423562b63c6210c32066c0e34d2981a2126c8a5806094d70bbc192c7370e7629ac19285410a8e30f2192ca6b0e6e5b1c1924a6b8e721cdc53583250a8634a40fc8b9e94d71ce439b873b0a82151c53554e99af2386c6af94e905dd5b1e2a18c60ad8b440c24c56c3a6c64d7c13d56c18e7604640e383211b2e05146ac56bf81a2441489a8db09083210479f96bd80220faab5cc9f51642042c5725581834216040b354dda9ba56045754b7996f25ae2b5dc1f3287141de26190770ae92de65bc81b903622aba5bccb79035e2ad2b5cca09140606d44ef56b78bde5a0406056b581fa058ab59cb5b2aaa2deaacec4450afe3f424b5c33b067a25aa9c2c4cb2b3926e635c9384935701dc03a91ec934b26942a1854d137126964d2854713553a1624986049cb7396c74256b18ad24612b57c3d528e94ab62d0856925595a0605980af00ee01ccb4056ad8516431a902c6b324094f6603b807527b1481e90386a6ad5717c4b54c59b0b2d5a9e03a807306e2551ab4cc7e9109e107ab3ec16f0379596e17296869e0f00bc26c92771e0e1642aebc03302c2575ab2ac631005e091c17686ff23e20cdc2428161085d52d603a807723e10f8635e83e1296956d612394392b2309ecac7c0db0119558e9b194370d4953be6f384031bd1524e24291d4a6e7108c351501da03a4b8a9b6c0e9032204a24acc727005201d400c80712d0e4dcc4ac52378b1a40c25cec0d1019e37b25a5cdb70e1e36aa10ec1d5045a0872535ccf303f22e3a51dcb6518b607dc5db4a1bab6a2e745f544e194361ce439d84e11695286e39c873b2b21191641e886e89c307e45ee42ef82920bba192c7390e7633ac5c481f918690bbe177873714721cec53b810d13f10bbeac7853f0e6e1cec1778a2b292623e45168a3109c2191451d936d0b9628bc2d4872722024b6446594ed10f22894192857685df1cec177834b13d50bbe535854d09c2138ca779563246e2a6450d82ef152548de27084e3246d558e29f9563021a1384ac787270c8a4db42d485cb13f627bc19e910129da2792a77c7390e762c7a9b6c7710e421c9429984070c3148de39f898529dd3d2e8bd89428c8b1dc49109155246e4db415395c52d350bbe31287410ec23d2c46582ef112e1912b27c1d52c870a0c10d563f907a20d2b1dc44707c558662279274ac0f063cb3a55ff880637da658cc43068632c2af7c0d1226953d60f08992a45f00aca7a45d78bae186a2f2c5e5245d571639087250336065c29b4b25964a042c574558f8e7623caab1c7210e4a015402c8538a9eb1dc439c873b0ede006403b845d07c529ae39d8a2d13da043453554e98a16141c70e4a899512595454c54c58eb20c72a60c6b30c6a1a92a5dc2470496082aa42c195219151e619792532b89506e31a86e50d494ffe0789488943728c4372863528361a941a48a1b048e4ffaa34c361071d3fe6b1f8ff8a8974afc94e43058e6a0c14343541b8ea21b94359878b1436506c19f8a46a8370d841a28a56a8331b94a39540994624ffe19e8a46a7f357fc01953f789165a629e9c7530bce1e329d8c48b0906497a7ecc1a11fb13e4626983b09f1700dc8a34f879f223e2c2358f869f23119c23a8f90837f17ec0df538b819e0a04051532383be49ca4d0c73b13414c6e2d689baa5cf1d0c2d5905aa14f03a40c190a6a5bb166c0b252c7809e4132944d37b0b42157493fc04f09f14876ab183369e3b1acc123833506621cc407e94890d51395e90e8f1d1cad45863fe87ff0f3220548b052678db2497a91fc07505425a6a793c181030e0614793521d82ee395a8f0c72b2c31477623a9484a3af0e3491f51bb818a018a8cbc18501aa1f2274ac36b0f193a3e2d285009d171864070861a9cbb397471c4e859c963a2c0b78e949cbb3a140b78e8e9caf39740b68e569e3b05cc78e5193974a2db40fd8b54a24707d40fb8c689eb300ec7ac510580760182875c7f1102d439693c81149e07052c09f8f028d9b052c36650cd84520c0484450b7805a0452858c03700f942760768128a01b40ec9394fff8b4248e27fec0ed02ad3fee0f7824c9fe7120c2c693cc9fa7067c19692449fa3120c9e64fcf830604fc4ca4fcd83ce3f2e33882289f9315c40b24fbf83de418a7dbd13b05793e8e14290b09f3b4f4c3ba4f598462017a7a6c7f103813d0614788929e37142c2aa4f17873a11b41f64f11806e0182783c1a102c53c160c18f049dff060c77f8f05a20a049a77fc1391c7d3bf6036828104a24272777c1d504352cee41d87bc961f2cec4fa81b9161d3b865188a2d0b5e28ea76ac0d523c13b2e14b82da9d2f03dcb3e4e8189020eac1fe4e79801a004c8a24bed97da06e40da89ec97db294c0d88b06962b2fb46618a5f0362) (q (ReplayFast.packedGroup 6 0x5deca2e8e410332068c0cf81a71c6a38c49828e4d019a141c02f90ab025151760ef977b03ce38ec0f4834f28ba38d40ca8e332ce30ce4b38545d83ce38ec0ef977b1c6e00ec066805f0f5e20648fcd45d23f15dee71b823123f347e471e5779825a5dd63ed88472ed95da628289670b8e21cc421539ba7365c8672593210296065c71a539bae424e6c71a5721827e38c471f97212eea04fc71884091c8a03340bf81a31c820a4c0ce8e3300d6438486d97692e1b103cb8683ecaed31984bbb539baeea02ec0cb8195033606647188e331c9a3904bb48e3f1c724e6c46b850f2eef1024722577588ee5dcc72681a526415dce23a846b1c8a5dc62028e48a15b42b471e5769827e38d471f8121264202ecbb4939b819e034471e939b1c915dbe2028e44aedb143c1f8576983323904149819b1c9a1de423b81951c6601ac0bf80a30f9220ac41897690daa19649b1976b86b238eabb4c0bb0dea40b471e86f7082239224bac0cd1c8202f405d8d352eca38dc1188e3d1c7e47e472782932ed2391433b822926c625d471d850321d201b47268477219547e6054867124264d8c8fc576982fe0a4c23a97690a1e39340d08e33260a01ac86357699e7e432c0369767801a38ec1f9865926c55d9606680bb03be4f5c9ac8e450cb219c4727847524b64c047215763a29238cabb0cf591c6d5d7e13182d6aebb03b4035817f218d4c7e06891468b13162498f575b8ce2079c71d81df1c6e140c018802900465d5c722850f0a163934725848b20721e1c0d391632eb34d4cb9380e4aeaf12241fe5755ae023902ba9c285052638f472780e308fe45aaaf4c4831c994bfea1b8467052e0344af49753006a00ec01e8e371c86077c97f55e99a6a1e9c3d5883d07da19649b182291c7600b40f4830b06221cd4720972f02fe064c0c58e4d1c66162caf4908eaea70344233970b1d2e38cc03597510cb219c41f68e4f21b60c2c720829303164382ba8d35f2e4a38daba7c0df23295d36232839b08355d2e0048126ae9302fc05d87770ef239342f885f50c22183471a8e4b070605040e0492f853a38ec03682971c7a0a94727827f01ae11ac37b892e801f063c9f790e121ce1ffc0078220a7df002400593eeae8f0a8cb7c8e38ae8b09fc14b8e3903b24f0e11087d72785533637b94cc9ddf08b4777574387061f1c41682ff24c6470471883231c6604fc86380e702c55d060c19740ae775cec718566981f259a2ba0ce31030a5cee1858e40a15342a4031516381be38d40718e49018602acb9d8e3922c65cf4114573fa1565b028b1c0c301be38d4b9d8e390156458c722973f0451458e06f8e35027e060c03680e31c92030c05680a91166143c88285031c9a1e9c3d887ab11262174b97828d1c82393c8f387870dea458c2f8573f8186037c71a8031027e060c05683fd0a0644143d387d102595cf669a846508ce11a47238e451c9a43a4740573b827e0a2489e57398a5a3932813c469204d5cde2038e48ad57069c3c3869f2d5617cab9ad7011c715cce0c2828511255cc6719832302c55cbe036828b21c15cb6233846508d639147238e4f2e5719bc7405729a152087a8bbc283051238f48bb8e3aae4f11fc3c3860d0be15c9611697239c7e5c8617f8e38a5fb0ea497e571f80ae34d47ac805f1c6e00d40ef803d00660ea4721571d85fe38c2b8dc1a5026d3f3613f828105060a1c71d8e391f9a393ab8cce3d0462035c14386f726c60afc1288e3aa3ef47dc24d571780765c2ab8ac3871c7d5c4e8168e3eae230664a1f570f871a38fab86c3991c855c2e0688062ae13391cb83c69f1c754d6e128822b057d22aeb7c8e3901ae212442988ab21b6220c23a849b23ee19649b193591c760a8c9ad8e412e0b063cb81ce312dcf0bfc71f51f788ea22bc8a983f12dce391c2d891f71c992046146823910221b42b80c2f91c7d5bfe07b933cadfb01b40378e3b1c8e11e498656fb8cc211d486d87ff07da004c9f056f981ae0a44b7bc22f23b95bd60cd8e4cade7220c36856f185f638fa4adc0010016256ab77ce312642200ab76cd350ee947de23396ed1156212486d885307da437c1cb8013073210c48fb8e42addb0a1c37b84670da15bae3bb85f0a3ef0a1c37b84671fa216342c48e33249a062c0c48e371c8238c41858e390cc208ac36891f704355b9e1ce8e470732390c003800d072e0a1c37b80d708ce1f243e391511062203c21886d10da619643308e392dce39347e88589249a38dc97996e9a6c638eab73c0d7050e1de472082a326b2451c1188e36a26311d43309130adc7428c8765131a26243b29bbc661073211d41f94e87867a4422336c66d26ed395e4f589f10a9a27e25fccbc3067e0d145fc451f9cae3a1a28bc51f0a2e1cd2874c5250a564222739c1430292052c73949b5819a43a24d9c9b313695b66a6e8a789e4314c439a4ac38eb614da50bca171e422b0c0858aba9e43041c0848bb0942f285c4f0810d14212f0e1a18349067a2f0a51ecf21147a0d0c51256cda64e3b1a7b4cf691d9a10dc7244f69887210cc7234f63864e08f27b0cf691ec20a147b14f6985020a2c7b451c781a2471c4e356c1827e04b2b56c4892d59464639c9190ad5b5a8c341803107f9515623394549b1701b4b5642cf859e0994b6c42cf859a5b6cb6082cf059a093c46787370e76) (ReplayFast.packedGroup 6 0x4cd606690238296018233ac26f2046073a1a9c6c10e1e38fc8169335052a5302182c3050326061c7208e352e2a085ca1f430581a211d4146806d0146224c3e490410f4e211c18283530cc238e49af8e370076018cba88e310a1e5af4485435380da0a3423a830501a21f1c85187c9108e1e6cbb68e312ea243b471c430581a21f2442382170cb21e6cbb683f11c62140c09b82e901f65c9497b946f1c6d08ee14b82d7049e1b04a1b846707ca34d4241880b1c8e454c41f88450ff6212c441939b0cea59c471d828d29161e7436b823b06460d4c0a98e411c664f1c1825671852e093c2418e4722a620fc3fd939b04ce4ec29cdd363045238ec0e9924f851a08e2405c659101638e414b82db05ae5b0c35e8695063e38fa405c65908ce034410b86611c9e122c14d902523ce1ddc720924f22e6030471d807303b2202c719524f851e0154718818f1c7e44949378e3506fa04fc1ab882910561f54ba580a2a3d71984861d3631c713cfe79f83ea9ec7428c9dd42179ec6392406890c31c8a085c2348e4d034a06840cd8e311c6638d409f914920821eb48eb4309a26a390a10bc2171c6a3d8c72480d1061201ac00080091c6606740cf8e311c8204fca32924e8613085c71a8f631c9203448618e45061238e49cd8e4f0806390cb84828f0512390471d81a72ce21a7c72691351ed217ec8f55709a18639142018e431ec63924068817f21c21eac89a84092e414e6e7b18e4901a2430c72283091c7205fc9cd829121c21eac8ebd1352e79085e7b18e4901a2085c1848e3902fe065c0ca81991c6238cc9828e4100d60a3c3df90c7045e38fc9cd8e3d224a393a856d6d3092d085eb8483091c720a3c10b8e412ce2475c8565709a1863914b84970d2e7b100c721570dae4205fc89a87a70fa2224c03580091c66049c0ce8e30ae13430cbbb511180da01bcb8450c39ec639241848e3902fe02f405d8467222238c40d1819d034a065c7208e331c9a38d4147806b0bf6035487080a31126436c4158853204e125c37a973d0a0a392c8618e4f2e1a19643798777081e390c7b4869f2ed5430e7b18e49061238e48888e31032e38d406a8467033a38cc035817f0346390414790e10f56436c9cd866121860182b9ec3091c72444471881a31c820a3c0bf819d1c6601ac7b18e49032e38d406a81a51c9a409c37a8467014621cc87090db0bf602f405d85c707e24d343bb86590de6393a888cf631c92119c1848e3902fe444471a80d52e7a143c72681a7034239047199305051e01ac09f90c6aec7436c1f8573d9ec639248888e352deb119c06a88b2a2233d8c7248467061238e40ca819b033238cc7268e4101a2143c46b50f58faa1fbc76a834703813d8e7b18e410332068c0cf81a72ce238d471893051c9a033420684071c86391401e946528293d8e1848e3902fe02ec14790f51c6206740d281971c66393471a806b019a44447b18e3d2e7a5d8c3f596f4aec705fc449975d88e65d6e2038e44ae7b0df48a14f63a22243d471881971c6a03340d28e4d061238e40bf822f07063d8cb7ac1c10bf251762088e4a9ec743d471881971c6a03340ce8e3300d6069472683091c720a3c0bf87ed0fd61fec449945d08e6393c7b18e44a1eb43d4888c4112e4143d60bf90f5222204b471981a11c9a141c287976f1c9543d61848e39051e05fc05e80bb0fb2410441690a32dea08b41178e371c7a38fc895870f228640b4131837d1c6a38ec1ab80cd00da07649dd877721ea19648128e4eadeb0c2471c817f01763ad4a29909f019e38dc71d8e3d2d47098c89556718332068c71a813f1c61517604c80a1061238e40bf84772ee639340d296eea3f31a7c7234f63813202841848e3902fe11bc72384052dde0674719869f1c7607647b150ad8332068c0cf8e352ec638c2184d6e706113f2e33b822886133f2c7278e31061205fc9cd90ad019a47e472596a32686475e82087ad00cd3f2e7e5945d1c6a475cb7a545d9c6204fc8fc945d1c95475e0ef8e370076079c71d806d03d20c240bf80a91c6a06540cc8e330672390471f8327051659c48eb8e4901a211a48a356719c7638dc71e827504a22d1285ec4732ed942b671a81991c82066c72681951c6602ecb3882291f96196472790bd08ee0a4c3ec975d105a220c06790acace338d40cc8e41032a38cc18481e903ce59c471d51f98612033409f973d1c9e3f2c0ef81e71c6e38ec01d805f0f4e1ebc3e888192eb647e4720575b82fe067cbad930502515cf609f97732e7a00ecbb28e36ae7b04fc18480cd02fe5cf402f800926c15cf69cd830902fe03348bc90c11c660a4c0cf8e40ad470c2405d8e4b2e42141c2858e4d1c8a06840cd8e331c6a03349eb9179007638da184d70301760c249cd813f1c9e38d4bbd81950336077c9ac93051c9a5a8c32c8e451216143c23989758fb6211c1f8430982fe02ec184935904524d8c71b977b1c7608c4b928e4f00da0a3471e8e311c7e5e0417c914312ea392471a973d01a2065498290c68613196433886770cea393c72284752ef238c40cb8e35019a496c72180b5015e34d41129725061204c497e8e36aef319c472786771c8a11d4bbc8e4d034e066cbbf57819c7e08c471e838d070e5dfe4ba8e34aef33914287865902fe5de27e5c0bb1f955df6821812ca8bb05fc0ef8e370076))))) (q (q (q (ReplayFast.packedGroup 6 0xbc07c80fb004e008410b80c10fd21f2442788170fca039c69a8e4d20a2391c2b993c5064e38ec34e8735083e0e7472285312ead41467198f218d3e3bfeb1e8e3a8fd334d43f48e4d08e611bc7228e472eae1a6c79047e9842e34d44c08e4508ce39243f4846d1c8d1fa63f484bb0d361b6c39a852f0be126062969756902f06cc33d80f71c66062c03580fb01f20b2c69a80a30d0a393440b846708ca3914723852d0cf23a0240bc0f901f606cc07b8e33031601ac16596e71c7219ec05180270042085c23180c10d0a393440b88011a6a392498c918b1c6a38f41c1822f05861bd4b9b8e4508da391c3f4865921ae5c1a3f4c6f30d361e0c39a468588d211cc340d7371c8919ee0108027042e030c06880c108fe39220d9c0f71c66062cb738e390596039c0108027042e393c33d80c301a20304724847b08fa391472686610ef206cc45689da83670344724847d1c9a11e4723857301321f9443981570b8a17d40d990451c6919ee72780f71c66062cb738e3900d60b2c33d867d0146438443990db0d02140c342934d1c891a1628180f71c66062c0108027042e14b42908e4d1c961de42e493410ae215cc7248e4722b214ea340c0f71c6601ac165818b2dce38e433e87c9109e1f1c44186811c9a1a143308e451d02101c72384031c9215cca248e428d0b1de416589da8d0319f401792291c8a38fcb738e390cc203dc719806b0596062c3e390a301f603e400d8d3506064eec11087bf0e6a38ec0ea822f1c6e38f431894bb265d19f607c80f708ee11d42388e4d1c8a391c8288e808cf71d6407d80f91a6a18d439a441d8cfa1a1439a42cb8d02393c3f48e450596028407382171a6a0ba44c086590cf61b94373841d29b203ec26d8e310be63934bba890a93030b2c13f894f805a08a2340c2930d0239023f4c2cb2eaa0ba4165802f1a6a0a4c1458e4f1c761a0c34e94d92ead1a06b8082ca883b19ec34042cb9c720a2471d828f1c820b2c196802f004e008400d95cd13020a44727802d042e34d434e841d1c9a1fa426b94db0a5e04023f4c7872d56136c2f9441d9c720a2471d82911c9e1a7c723828f1c820b2c1968e3306460a0c71e80271302008499c8e3522ee392405080e70ae64f143f187e90f56213c20f841d000e0e749938e4508024cd472542cb9c720a0c71e8217004e09fc4c0828f1c82008499c8e35018245dc72482891c760a4472780a1012e00bc0168d3520c61a7416592a105d253643c395c30dca393407d97571c62253c7224981804238e48bb8e49051238ec1418e3d051e39041488e4f012e09fc07382171a6a122c72697732d3226041bd82e91c6a0df41c3869d0bf659ac1878eff1c615a661488e4f090a391c2448e45073a122c72682891c760a3c72080a101ce0c8c1968e330ae65a649e2577385221bac72751778522393c10b847f22ed570e3c295c2aedf5bc4990576d83265dae17d8e40aecb17dc23480d110ba221c24b84310a7615c4a3185c2aec317dc23480d10806390c89a94630f4e1ec443e885d0b8643542b884310a75518e0c881931c624c2eb788e40a133085c09b451780b217dc23480d11a6a224c42990d528c610c403b83ab090214ec2b890ff0a060ff428b86690036136cb3745178bee034410b90ff0a0e07ae09b8e3083d35d2c69a90e91c9a07a40f585171c9617dc72781e71c760a34036846b01a2100c72196d32616134c84485311c624c840c89098ada711ac2478e471ed2518c1cd96d2ae9700c41fe8e811c8e121c72684632e955d460c39026ae9710242018e4b1c864c9c2fb839b2da643529e1c2910a1e19849e1572588d611d42388e491c8a391c03b88bcae431ddc71a81830186029471e82a5042e04fc0728e3f05f23904ba9838306ae20a433887ab26b25d82b86c0e702c64c12b74c18f01a204fcb8697210f4e1eac41e87d12d82049c281800900225c2472796ad1c8a119c457972f0cb25ba2b90c0d100c15c360c780d10002001c001803b024e38dc3ed87d526be211c32c88af1c8a1a0c727970988d60a4c870543d9c82064c0c28e4d1c6a037ca1e56a39c7601b472087a70f56224c9a48e4d1c7e50f6720818f1c62062c71980f7030a38d410b838d05ee04dc0e783310b96423aa02c7a7107a1ea492b8407081a39047228e43051e0e648f58e3b03b25014073943d0536393c23a866107d950f68f58e3b24ae39043d38809042e44ac1279109046e5cc297fc1631c6547ae14a96a2a2c708bc28646678cb247aa2c4c0770906199c72797091c6a3914721848f042e34d420992ff0cb2198471c935f052e45aca1b8e3700a64d8c1148e3b005a00c48b18589287a38c297fc39908ce034492d83ed027e211c71f8e310a3a4bfc74b8e3905f638cc1488e4100d6465ab84c48f042e037c209860f2e1e073a333ce451c86123c14d84130e12199cb38d7131c69199e384846701a234d4b38865924b604fc71880552252006c01780fb0cce59bab38c03d0732119c068869f23ce38ec720806d030a0a2c8a390e10f821eac89a813f1c625d448948e3901ce5012a31c0d1091e391c7b48465092d43e614d90f8a7370e6423a865907da211c3d8803d266a38d49cd8e3906a650fe1178e3ca73700f41cc84750cb20fb442387b10a7e4e6c71e80cf00c20bfc990539b807a4cd471a821728c5) (ReplayFast.packedGroup 6 0x1ff472781b31c620624035812b1c8a0b2c0738021004e085c14d867b0672030406f80e31c6a392409f8467218d0ce63fe8e4f036638c40c4806b025639141658463090a122c3e48e471c9a211c1ce850f07d5056e71e815b0b1238e40958e45036638c40108027042e0ce471e84d71c82033c3fe8e4f036638c40c4806b0256391416580e70042009c10b90e70a06143c2858e4d1c96122c81c87872eb1135e0ad80cf0ffa393c2c48e39036638c40c4806b025639141658021004e085c26b87c10f8e235c4c0884b105a140c287850b1c763934725853101821a7c723839d083e15c425885eb0eee183c1ab83831c69135e0958e45036638c40108027042e0ce6231846701824c644588e3482b7033c3fe8e4f0b1238e40d9814f2b6238c40c4812b1c8a0b2c0738217017e0a9c1508e411c760c9c19c898102b611cc23385711c9a392437685f321ee135c87747fd8ffa38f40678efe8ffb253c05f812b1c8a162471c8661036638c40c480e7042e0a5414c8e3b1c820764ba283272786140c28590ed1dfe393472587fd01a21f84724942302b53c868a98e469dff04ac7228475036638c40c482cb00d61f2442387c72146162471c86610441253e0958e4508ea162471c8661036638c40c4806b0596205c497c7c70f92428c4238221a3ea088240bc12b1c8a06cc71880e70042009c10b80c301a20304724847d08f239349348e468b1300b42c48817019e50d471e4817829e205c497829d05460a5c71d8e41130238f2497c589129d205e0958e45036638c40108027042e118c23a847308ce393c7268e49054a5a6c8c580c105d2040426d84d72e4212c22c4d7010b111b5e3c384b08b1306cc0a795b10b1203440678e491c7a0a5c8a182e9062e0e340668e348b1319647208671025639147278475036638c40c4806b0596039c0108027042e1f1c3e4889321ce20b442387eb0a06143c2858e4d1c96205c36b8e3d231639248a98e47081e162236bc1b31c62196472086711c9e04ac722847503120b2c03587c7105a224c3f580e721ce140c40b850b1c96143c7268883005a260471d892f0646093412786b327621b5c0958e4508ea06cc718818900d60b2c10b877706a2431437b85f10c1a3922497c12b1c8a06cc718806b0312039c16590e70a16392c2878e4d0f8e20b492e892f06a926060958e45036638c4035818901ce0b2c873850b1c96143c72687c7105a0c9c8e0925d125f0df48d58e34902f062414e8297125e38ec71e8e492e920d623f4c47b1c91196e37a86f723ce393a1a9c03d01a2471c24c8e4708624ef2184c32d1c7504ae0d98e310596039c0958463090e120423d8e4d1c8e39240c8806f01a2439c28384091c9504ae0d9812b20821eb41848e3906a638f432d87bf819e475a1a9c02d042e0d4c14b87be861304ac82087ad0fb2428c16587e7061238f404c8352861306cc204840326420c2220ec41d00c51f9e1179163083b001410c412b836638c43f48e410fce025404f819103120d4c7268e331c7a03f407f841d1c7208bc09588172e6d04ae0d98e3101ce140c28d93210255205e1a98e3d059600bc10b8d3507fa196433c821f1c9e201437b885d1062126c36a85f52dd51076151841c8fcf06cc71880e70fcd1fa60d98e3101ce063c3f3c1270cb710249904353836638c416580e7005e196c14b8299052a38e47208e3b031e01b41a987e921c11f5e3eb93ba8cb706cc71882cb01ce008401382170182030c06f8e35027e060c09390c72082000432d441d836638c40168d350322060c0c48e4d1c6a38cc93580fd083a08a23dfd7251c9e1a0c11443538faa1ffc09791cb27750ce63f3882d101e1f8c3ff81d9046e086415991c0836706cc19c8e4f054a38e41a982a11c760a6c71e8681845e427a33ec1cf1c690d4e0d983391c9e0a9471c80f71c660a9c72082a11c760c9c0ec82cb102d0ce64c080f71c6601ac07d80f9059634d43408e3d0f7e0ce41a9903f1c890d4e23a87c101a2033472483531c690ce63df87fd03661a0471e82971c7203dc71982991c820a5471d832703b203e419c898100d60b2c33e87c11dfe391433093e100ba292277fc98101ee38cc03582cb0f7e19f43e087e981a25cda3dfc0f71c6606cc3408e3d0532390414a8e3b064e0a5c71c81d905961fa2340d723045e033c3408e4d08ee260407b8e3300d60b2c77f8e450cc21efa77fc98101ee38cc03582cb228e00f4b9e46819dfe11ac23a86809dff033c4c080f71c6601ac16590e1036602fc0178eff2df6391277fc52d07fa19643df4981836602fc05580f71c6603ec07c82cb005e00840138095031a06040c58e4d1c6a390481c93390546393c71e8e39045e26048ee8e44930334d4296903f07f9236692b8e3e836706cc985453188c6122424584851c8a393446c8e46836703dc719806b0596062c0d9867b0a62118c244848b090a1f247228e4d1c8e213c46cc57311b114c60d980fb01f234d43368530902f1ff43f4c7fb047914c60138021042e03040d9867b01ee38ccb738e3901f603e401787e90a623c847234531805e06cc29889811c8a19ec07b8e3300d60b2c0c596e71c7203e407d80270042085c06087e90f92213c1ce82171a6a107c2b888170e6a1a7477f48178f0614bc2f94531836619ec07b8e3300d60b2c0c596e71c72)) (q (ReplayFast.packedGroup 6 0x392c721803d1c7e449492b8e351c824cd414787a7280a42ec7778e36853f0a6c071870708fe085c9d48e391c7e449492b8e351c820b5c0c2828f0d661044725840d1c8603340a5803d00c2501471b827b045a45cc02a96ee84431c3c18594e71c820df4897421f801e085c8fd41cdae1e38d20d9c39d08e220f41f686611c7219644a1850310662024037800f042e06cc71d948b0ae2073471e82970452074c11e8323064e423c71941cd801e085c0678893031e07aa0d9c39d08e220f433383ec82b7061c9a5412b87060702050c0e321f1016e71a813f0256016c71e870b00b239142368e470132028402b8e39016e029c2318d35227a38dc16b826f0eea182422084bc825704bc10b812b0536462a097c0771c8e11b4bad405b80ae016a095ce351c7a04ac09f8099013e118c10b80c1116238e40ad8e4107065c8409785f50c1a3c140e08e4b00061fbc3d59334825f38d41c1812b013e118c10b8d350be217bc09785031c665b043ec882d238238ec34e92a505ea38fa097c463042e34d409785f082b738d44589734825f511c723846d1c8a1a0c874822882570a9402dc8b11c71003e69a802f025639140ad8e3301fa03fc007846308ea11cc23684671c9e39347238e490b1a10bc34d87350f0612a4a23400f82b638cc0d98e310596039c0108027042e0c34726805b025e003c7279111091603040e68e492632466471a8e3d027e50720e6c21f039a38d210fc00f1c9e0c3472683571c720b2c010802727ee38f410f8845108e428c3d887e6843f04ac72283571c72009c010800f1c9e0c3472693f71c7a087c4c68659036638c4165805b025e14c488891db031e39048f387030916056c719802f12860fac72383990b1a10bc72184452dd9087e0078e4f06ae38e41868e4d0042009c0e68e3527ee50fa0e6c12f061a3934298805b025639140d988b31c61003e1868e4d025e14c402d815b1c6604ac72281b31c6200840e68e3d2332392400788b31c69003e097830d1c9a073471e805b036638c41ab8e390a620b2c0958e450cc2003c720838b01be0b6c9a686f517b107360958e4506ae38e4330830d1c9a04bc298805b036638c41658021004e08bc19c81831c6a4624b7c8e48825f016c1ab8e39025639140d98e3105960734097821f1c9e19840078e4105320a7c71e8e3b045e5d1c86b8e49100a211c9a793771c8e10fc721412f80b60d5c71c812b1c8a06cc71880e7012a033c71e829b052a04bc7278e3b2dc61f6210fc05b036638c416580e7054e0a847208e3b031e45f20e6c05b061a39340ad8e33036638c416580e70b1a391c03781cd043e393c1538e41031e439a10fc15b1c660c34726858d1c8e15c402d83571c7204ac722866126ad073602d830d1c9a06cc71880e7012a04bc3e9884b0ff9016e1ab8e39061a39340958e45036638c410b85030a16392c02d80d1019e14c47248e3d017e183414d82950bd6393c71d866127763bec3fe405b825639140d98e310a16392c28183571c720c34726815b1c660084013805b0306063c71a8e410c1e19ec72781cd23123924b7c8e3d26660e2c9ea41cd8c1e02ac05f935306d2073202dc12b1c8a06cc718850306ae38e416580e7043e393c88890e10f82431c3d587ff04420f9c20e83571c72039c10a805b0f2d088616590e10ffe436c1ab8e3902560884722421f843e0d5c71c812b1c8a0b2c330892f025639141ab8e390cc21b041868e4d02b638cc0108027042e01b403789351c76391c241858d018212c43509500843f0d5c71c830d1c9a056c719812b1c8a085c05f821f00da01bc71d8e470542163472785f30d421984a808934843f135c71e83571c720b2c87087ff043e393c15086811c75087e0958e4505961984117821e89af0d5c71c812b1c8a0b2c14d82951c9e38ec330806d042308449dd4357861a39343eb829d1c7601b416582971c7a033c0d98e31054639040c787c9109e1ff43e3882d017e039c10b84d71c6a0e0c873818f0a0617cc3bb83568ffb056c719812b1c8a15c42c6948b1c8d135e3eb829d1c7601b416582971c7a033c0d98e31054639040c787c9109e02fc1868e4d02b638cc0958e4509ae140c2858e4b0c1e16248188e470ae2522a26bc7d7052e38f406781b31c620a8c720818f053a38ec03682cb09ad1f5e0ad8e3301fe00bc00d8021004e00b469a82290cd659ba33dc48b0f0e4d4a2c4c483246d14c60108027042e030c06880c108fa3922186c5311c72162415181b31c6206440958e450a1e056c71980ff01fa0b2c0738d350cf6439c036806f1c76391c350830d0e6919ee016867a8b1314c471c802d0b12033c71e82970cf7205c32c82288b1339042c4812b1c8a039c0d98e310322143c0ad8e3301fa0b2c87391111c9e0c5c95a87550ef2270a2c4c12b1c8a039c0d98e3112161f6c42387d50a6238e40c8850f05961624873972f2ecd16260ad8e3301fe34d40678e3d052e433432c88168a6314c471e812b1c8a162472786610cf606cc71881910a1e0b2c073881727de439a33dc12b1c8a06cc71880e7052a38ec3eb890a8b1314c471e81b31c6206440958e450a1e0b2c073829b0cf644448734531819e06cc71881910256391428782cb045e0ce43308e4f222206cc71882cb032204ac722850f09af039c8734339a4fa39e41f9415b82b6) (q (ReplayFast.packedGroup 6 0xa4471f838d070e38d472081850f3a391c2418e4d20961de442d88830da9073605f8d35039a4f4405f96ed0e1a5104133826f1c7638dc1168e391c7e40b41c38e35025e39020e6c02b1c8a34d40e68e490442484c2428e4722a6211c3d8970b0076483c71b422188c6391401581cd1c9203443ca89531a6a393c9f08e390442391c2418e4d060a3e7471d422188c6391401581cd1c9203444a987951c9e4f8471c8d35082a12349fe823a839b00ac23180bf017202cc10b82530e1e462c23c8e4f05ae3934723824f039a38e433e8e3723d6229c71d41cd873a450c77f83f3108641044158829044238c4b6081cc844320a4110830b0526390233ec39d11d50b1673c8e4080571fa471c802b0a2e393c33082c51c89135e2fb92192e150b163f48e390056145c7278291042e016420384090806392472184d722e60b1471d8e4d00da0fd228bc7092c710b1610b805922e600f472480d11c961fa471c865908d60b1403b8e81018214b414c93212d460182162ce49042e5b4c2fa85fd0cf900ae3f48e39042e00ac384870f0592393c72482910cc2391402c84090806392c721803d09ae45cc06082c500ee5b4c1c585fd1c69135e24384811c9a391c03783f480571fa471c802b24260b5c727827f05320a543308e450806390c01e82c5880e10247248e4b01a211acb518053a66a0732015c7e91c72196410b82c51e0a392406884d71c8a01642018e43007a014c71d806d051207641fa8e4d090e0304039802b00ee38cc1fe8e470a5a11941cd94311c610fd62018e430812392ca31851680a7100c02c800f042e098c8b9805307ea0fe4ba5903c89af1fa471c8f051c920344127800f042e1984233880b1c9e393481f8e3b0d3e098c7238e37045a00ec03187a7107a135c4a1503f9c9a0344036828903b25c54720819321e51fe611681d500765c2c0ff87f90f5d3c161298e4f0cc25d6a3f4c659052e4d7c9b187e91c921c3c8a182d704f61af434a841120fd1fa632c93631c76085c7828e4f052e4ea43f48e45286e0c14726880b090647b2782d2130d665b0a77fce3f0a1e5c723f4c2970f7e1fa210ec21d1df700ec8544eefa11208a273cc38b1c69362eb9c8e3097b30a1c87049c3abd2391a49fc93f02c5256e23381830282142c4ad800d1081256e0a0895a9303003c84c495b8306142c79f495588ce471210fce451c720a0c06884632df2393c242848b1c8e3934037821f083b1f1c44990a30f4e107210fc1911c62087c4a18845108e428c3d8841c929f393c2428e470916393403780d108c6077c0f38e371c760a0441487c7101e4bca414c19103265cea3dfc7bf091207a60f48fca8f7f24bc10b93a88623085c2438311052e24bc9d443118812121c69a8e3d06220ff4281852d21d238c499087bf0f4e1f4441448bd81a20a8c14e82a51c8238ec727818f00da5c22414c229054604b40c78e4086230344018839707460eac7218e4708ca597c72786f72da904be71f83111c7a0a5c145806d126a5d040668057042e0bfc4598e311c9204bc8658d8b260a01cc8cc88bd2afd04be071821708c604bc8b54311851608d403689352e82033410b82a9062208c471f8e372e86077c414806100ae003c01a803d1c8643c42018e4708da3912414c3830f4e20a4412893f8646498a414c00f042e1e9c41291c125fd0c4649a97411c7a033c00782172e02390441483111c7e0bfc18082f51c625c7cb8693609053390471d80731c66551c193893e862324d4ba080cf001e0c8c1729263105220b43d590d12e3e0c447184935827e5c0a497c0df1c6a038c47ace4911af38fc459c2ff05f238c4b748e40909f00ec061933500c638d411880df1c79205e29f976e8ffb0a0c3d587ff0fcd1f5e1178283019e19644ad889308d61e0e3378e4e8d03390c01e822f0cb6471c72386678f6221743d387d10a7e08bc14180cf1d02100c2818e432eca39342968e310a62390432d9343013e06241a98e328a6338c40c796ee859711d414380cf059638ec03685312dee38e2298ce4b05f2390417f8e312642142c0c7884085970a1c06782cb26c614c2304c6310cad0d5e01d8287019e47740318e390f4e015c40483568a4738ec0c2972e86af085c14392f323ba38ec4aa8e3885974774861429f826e1464291966484a71824a2e865904a60a7c71e847f0e0e38fc16583571c7208bc1418e35019e052cb9480668c13094c14f8e3d08fe1c1c71f82cb06ae38e411780ab1c6a033c37987770822392c0a580670f5e2064203840d1c8a390c01e86091c82479c726975d030e17e4bb44357815619c437982ff2e4238c2129c47f042e0d5c129945c89af140c28781ea84a70a7c71e84d705060b2c71a80cf08fe085c0a580670f5e20642068e43007a094c3048e4111ea03043338073030238ca333c47f042e0304b7e812f218118260a591b1069a4472129c2a70542390471d8253236104ae0c2812a89af11fc10b84d68a6308bc71c42cb88fe085c07082cb09af08bc1abce39061b0a9433893a885970384067847f061a135c71d87a710120d5c71c82a50595135e031803d06d310347214357a176427a186c0e108fe085c03a82a1247e465402c8e311c8a104472593210a16019c8bd894323f10b2e10b80570ce225549ac8e3b25e638da14fc29f0ce238e432c8411081a) (ReplayFast.packedGroup 6 0x390cbb8803d013e04bc722802b00a638e411784652e16391c3d387d71d0107a60978e45001e085c09b852d0d0a39320e6c00f042e140c09281ea836719840e6412f825e39240d981cd84a6393a0d9c02b00a638e40a9c283045e033c8ee412f87ca00ac0298e39050608bc06782172df2087c2338e4f27d219640978e3b00ea0a8406080551c62054c474841c82a7063c0e68e40825f014c71c802b045e0a0c23380cf27d21964b7c8e4f07ca087c0ec812f1c820a9c0d981cd1c62488c03980771c66391c1ce87fd101a213411e8153083d073600782171a6a06240c88e331c9a479c38187750b0205920d9c0531c720764036846700560a0c11780cf036504be0298e3903b201b4233802b050608bc067812f036748b4870412f88ce00ac0298e39050608bc0078217031e38c410c880521761e9c8b18007026e140c919405380a60a94727802b0366392414e8e3b00da0a8c720827f0162033c1088e37025e11ac06781cd03be015c0078035007a00cc72183c9041904be015805304fe0a7471d81b31c9201b41108e4503d204ba110c67707ea0c44726412f9c8638fc02982a51c9e0a7471d82a31c8206cc724846b017e0f941cc8413025e0bfc1808e351c6222f486d83eb0a06143c726878b26a506ce02982a51c9e00ac0d98e3f080e10442068e451c96390c9cd82ca83670a7471d806d054639041528e4f04fe033c203840d1c8a390c23a8399007a018c8a387a70326062c0c2883d036639347198e3507d6391c30885030b11084601d823100c61e9c40492f283d308c471b81df26010736b82914680a7015c01580cf042e014c72490cf1c8e01bc0f48e45039a11b41ce823104a638dc71f8e4f26b20be417f82870cb23904718818f21b907a60299736839b014c72480570056085c0e68e4d08fa03041298e4f06ae38dc9ec9358839b11b403780531c9200ac06782531c9e0a1c414879b228e196401d93591c6d014e01580531c8a119c0e686590ce2393c14386f703d208441188e3711561b42108c0cf2e1600d4003803d007622bc7218e37108a19540ef88190416093c15f41e98dee119c06787a70f6220f442e91f6839b00ac154821726b238dc01d82312e161ebc40c97190452253c9d440538cee07a433b821709124ea2015ce3d00a60734724802b1c720a5c33b87be805707347248e3d00a6016410b82c5005611ac2328e4f1c8e0a6c03b80c080570c141108e3b051201b40e68e4901a238f40158210860b088471d81d91c7e38f4015809f287a0a641c3851705b60b4c72786f5049e2042162c2211c7607641448e3f039a39240688e3d00a600ac05f8463090e12247268e4f058a5db40c88e30858b01b43e487c71062203c368924f0dea093c16b4221858a38fc1168e37039a39240688e3d00a6016410b917306d20884243848109121bd41c683871c9a391c7278e351c8201bc1488185204d0b160e68e4901a238f402980590056085c71f830522e60b1423184870902122471b8e4d1c8e393c0ea806f27c60a4485183f322890c1671f81cd1c92034471e805300b200ac10b8e3b00da0a2486b87ff21460c3418280c108c6121c3e38e4d07e75db49e08e30860b01dc1828950861b38ec03680d105360a647278e41287a5c22182c6690cde1aaa162c1cd1c9238f40298059042e45cc1b4945109021bd47218e47046b00f48e341cd9c7a101c029c02b1c8a07341298e4f046a10347218399081a390c01e84111c9611d41f688470f62014a11ac1cd0e1e08d47658e38846b39140e6870f081a390c1cc82531c9e11d401583ed046a436c46c82c505b6390471a8295019a148a162c1cd0e1e085c69a822d05aa19d471b423588ea5a8447581d91c6e47ac71d41cd839a391401582171c92034423383051c8e454c86d8857046a38ec03a917322d638e416286d50dea1c2424c8e4f264e0a442469451045a38da162c0551c620b143ce828f0f290b160c1818f058908d6722802b1c920c147239153108a428c11a93bb1c7108d611a8305039a085ca1b830d0d550c167228e4908ce03440e6821700ee45ac71c83050cfa1b5471d82db0a2e38fc14c8e4f1c8250f41f946d5842e49bc8b9467d839a085c03b916b1c723914015867d1c9e5c1c23380d1046a38fc1c38e41287a5cbc3ff93ba8cfb119c0688291091a08b471b8e3f071a0e1c71a8e41030a0da471d83f3ae5e1ffc8764369852a5d7a182c1cd042e01dc8b58e391c9239143848e4f052212341168e37060a0b348e69064860b1c247278e490e1a34d43ba8291091a08b471b82211c760c14726959d1c860e648984221852a4fea0e6ce45005602fc0e6877304420da428b914305b6393c72486f507e65b9471c43f3849e118c148848d045a38dc1318e3b03b220421b4c22108c600ac1b48e392e1e38d4066867d1c921b54727848b090a0fcc7268e4721b601bc9a48795ae2a390236ac291091a08b471b8e3f04c60e1c71d943d060a1e744e1467dae1e38d40668463017e02e4059800f042e094c8c5847922ee393c7268e47030e01bc87090db269e235428181ea891b03448ee43f384a612147908e4886d30884166802b08c602fc1f98e492ce2033449a925b06d10fce05f97130477235c71a4221805602fc90982d71c9e1c3c72486f52cf6088471c8e3f071a22cc71a422188c6)))) (q (q (ReplayFast.packedGroup 6 0x5c2a002c1270056014c718809b027e38d498c800b0f4e0864002970a801700240298e31024e00ac061800f2176002c4498189213e38cc99e8e3a8017002c10c409b824e00240298e310056030c0f38e3d01360df40f487ad0f5e04bc3f888191c6a0af40c1834d136907a609381e8825f0e2471f409b83ce38f4093800900a638c401580ab042e026c09781890322060c7198e4d1c6a4c640f487a70f6242ec42e81eb1c8a5be4727878706f6427c18441eb8056014c71881831c6a4c640c88e4d031238cc0938009015a029c052800f1a6a49ac0f58e4306a61bdc3c1865a83d701441d1803303a640ec10d852b0cb2473a0f4c02b0186019a097c127025e00aa04dc0531c6200ac061809b1005079e09380531c6200ac06180df1c6a060c401412f818644e2093c0531c6200ac061822f045a38f471b80df1c6a04fc0c181e88013014c7188e41031e00ac06180a7001e04bc71c823b00da01bc0048e3b1c8e079c11e8e43132638dc0f58e492632038c71a8e3d027e049a0f5c00f00da38ec0f3806f1c8e00ac05389931c6e01ac71980090002014c718818f0186123c0f58e3d01ca049c990829f0f4e1f449dc8503080239144858e4d057f183c2c4429f8462094e01580c300c5049e09390ab1eb108f611d80090002014c718818f0056030c11e8e3d01be38d409f936100c108f611d806b1c6601bc723806d1c7600240298e31031e00ac0078217047a4c6471a813f024e1f64416893e847b08f441e81e7005602ac9b18fcb04a508f601580ad1a6a214c9b18e3f0ce219ac3ac82f51c9e1cd486f858f08620ec211dc0531c62063c01580c30156224c87087a721b61f5411e81eb047638f47218221046238dc9eb935904a7391432c8954847b014c718802b0186003c10b8e492632038c71a8e3d22925cc492e423b80a638c40c7802b0186029c052800f1a6a07ac71e8e3f05ea0c0411d8e37007608c48a3423b83be4bf20f5c02b01be08ea097c0531c6239040c7802b018604bc75a913d045e38dc71e81e983d2224c86387a7000601820f4c02b00a638c4061806d001238ec09394512082390c0d9c7ad226904be0298e311c82063c01580c3027e38d406f8e3d045e1074000800b2456458a029c02b01862604281812f01be38d40f4883d047a014c0a589351c7e392c71c82fb0a4239047228185051e51b2029d6e71c7208f40f4802b025e037c71a80c300a608b471b8e3f05f639040c2828f112601b471d932f03660df40f5423d805604bc0718e491302119c23497391c8906ceb738e3900a638fc1168e37005604bc06f8e3501c6392406180ab042e51441318e4305aa44d437a87090f62393c42e97250366523c7254053adce38e40f490bb005604bc06f8e3501c63924061805311ee427c3d58e3b2de239040c2828f2e12224c727846523f1087e2fd85c683d75b9c71c81e9104a00ac09780df1c6a0c8c1ad8e41030a244a0f4c02b025e07a44978e3883d3214c3d3802b025e037c71a80e31c92260428180c300a608b471b8e3f0366392c0a591351c86514471d84030512391423387c305f650f20d9c02b025e037c71a80e31c92260400782171a6a14743b5829f1c9a193482586f50c6a1a52029c02b025e037c71a80e31c92260428180c30366392c290851d1c8a3934233818700a60a3c98541b38296019a097c981025e39142968e4d0a42392c71e96e71c7208bc01580c30ffa1fbc42b81b31c9211a42fb84970936100c99386f71c86391c72782210cde199a0d9c981025e39142968e4d0a42392c71e802b0186038471a814b030e17e40e08e3f07065daa097ce3d2dce38e4141822f1302140c09787a7107a42ec0f481b30436004c1f741e99302140c09787a7107a38f4b738e39050608bc85d8e4908ce0fac0098218825f38f4b738e39045e2604281802b0186029c052800f1a6a1d6c0978e4d0a4e1474725884f00c638dc01e821f20764bf4721412f850608bc015847300a6061c71a93192e161f9c00392331009014e01580c3067206cc72491db00025c2a015c12f1c8a08f4015848728c63932015c23d03d639240978e4500b2014c71c802b042e0b14718818f031206440c18e411c66393471a930d00e640e471d8e4f0dee07a499090490c1e45fa0f4c12f1c8a00ac0298e39045e08f41628e31031e390410b81891c6601cc02c81911c9a40e472781eb1c921bdc9868e3b03d20a0c06782530f4e1ebc85d881921ae0afc9ad8659049e38dc84883fc858b07a44c042538056014c71c822f019e019a0f4c12f1c8a0fec1298e41047a07ac724812f1c8a00ac0298e39045e033c0f48e310322393428d8e4b2642019c201868083d3094c720850303d639240f4812f1c8a014c71c802b019e14842968e4b1c9a205c2fb97610ffa391c42b849708064c9a129c23d025e39140c781931b1508f60f58e4903d200ac0298e39050608bc067823d1c8600f411091470f4e002c85d8218847b04bc2018e44844300f4b85421f85ee38fa0f5c12f2eb507a60978e452e6e087c726802b00a638e414180cf045e07a40f585311c8204bc722805908d611947278e4700ee40e210fc02b00a638e414180cf045e07a40f585311c8204bc7228059042e11a423b846f1c92393c72382a7219d07ae0978e4503d63934234977083d704bc72284010a36) (q (ReplayFast.packedGroup 6 0x4e2a4cdc6ad1335269e23689a69d9710ccba64eb588ce47fa333c5f50ccd3a3e13295d89cf709a483a4bf9849e2fe2029c0e300a539e60628f1093b30b344ec4e4f806e46ea4c8c479132125c609e897092cf14144b3474d8d5a1d32726c55f256534463ae8d109c971ae4b394e498b3a45c22f2c7530bc9391e35692669c8b132c9444e4380e248ba0b5c19d02d5390606e96189c7f0ba4b354e3da3de1dd271dc14b22d1344639f8d108843167c2104e3981b249d271bc0d901190da62c683689c6b013483d4e33818e59f2718c1150232013c9664d8b8312427269ac46f086617eca24962f21a934b612a90b08f8f063c3e34d21852644ba68ec19f26193466395946692df064c3bc896e9a0b0eec2a6944a9a03154c82b908699fb24bc13e4385870a52fa676d4d70ec933a6312961d2a0618ba66fc5af2299334e312862d2bd932e635f832f2a4257324e9c6b9059a24bcb394171a21e05c44e9430d83360c32301d2872516123c3014cb78372153c3004caf8e8a1b0c45294ea99334e243af4c8f8b4251f25ecc6c320211bf63be905d0df904962d0928e8247049409190b8839b11fc0e64bc9877654b4a818640895f168c2574b9b83ca19349394b758456075412e80c9008245823abc7570a712c6e0c3818511b51e0e15a8782958712d42b74a9799ce15445434a738d521a8c15086f294df1b0c1804a358b4a13e2514c0df039d238e36194af11c619924e1c24b03e126d679d813f1ded26b67cb83271f491e063618780933f1894317498183e655b246cc8d90f1925ee1a18a1092db0d8446c95c08c131abc3044953867a2f224a8c4670931253e02183bf167601fa4a5c6230e264e1c352493f842e1cbc364493586a243f2497c209041a1ae489348bba36e47b23c0c8bb0f01244e19e8b749217060c0de47058e0a1dd20a3c1471da923de0a391d291eb05144bd41eb8c62085c35d8609272e012413481ea91d70dac9e986e08bb31d442ec86ef0f1123a6561939302664caa46cc391071e4fdc3c5416982c605a40d0859091af394478648d58156557a45ed6b9117a04240868a34917b29cc0838c389167036404848b18db651ca455c4730bf214141f586450aa9229e23c842e911703ac3e6488388de4c4a427c0bd01521c3c25e482dae16119c4a54829a4da250a412c6b91341205e023953e902303c40ca816490170364401c04701191ff62d6888a8fd31aa413d8485279d1f6667f8d2c8faf1ac44d647bf885248523cdc63d042d1e563ca8231045a3ce23cacf2b045e3ca23c1c6c328ae51c2385c7472aea21b497588e5027225b236ac6b3048e09ea342c4930df11a0e44b881d2742190a340c6db0f1519f6aa492ef06b603dc9b1831c8ceb1b6447f465b8dbe47f2317c3bb0c810f761ee942a8b8f199c31785c728e6196c65b46678c5e171c3a1873d22aa1e2c1b88367191e0cec657462f8e7e18ba2e3c73f0b8e18be68e873f18b21d0469087431a022e6c33a867d19d24dec081862f2106347a317c62f0ccd19f639f8551151d19d639f8b9b0e8234843a18d010e261d94465889710c251dc68f862f0cce33a4335810b151d19ae38a84e68ccf56a4a8a465b8686313a2f3c3672441171e3a187410dca346467e85d5273e54cc65c833b193116262f3964a8a6300bca1d45238212042c57045178a2e04240858ae68a2f2c8c0838c3a891b123458d810718651236084810b15bd0fce67683f30aa2154c66f441d80ee120c99843f399da0fcc68243f5895207421f9cced0a9e339219cc339152e29dc2a08a8486d30684b0943578342423a1a9cf0b0286052473d4339867255dc53743398a9a528a188ca29067a28fa186d0450be10c26b2f86a4860b1cdc3a7907f2ae20c5c1c794372cc63a5a180c625133d0b2e1e78e8e858b131cb16429f8f9e0442129c4150d824a9a11ec6b3298209dc360937c8477069c2f8421b8d66091c35442178852485a0f5c08b01ba41820f4c7310e520c520f3c4690326224a0e6c2a7266d04be08c8eda824f03c40b2409b81a62f6202dc57319a5014e14d870b05b100ae06a9224801f1bcc24286a88017108c004c6b124bd0016002800b1c7100160298e31001238d409f802b0186026c71b803b000a0a3c72082891c76016c0079179267a38ca04dc005051e39041418e3d051238ec015805b00a638c40048e35027e030c997832d1c66019c855914880b700140058e3905060a441478289045a38f47278e411c7638dc71f83870e12098c16a400b801238d4002802b014a085cb808e41050a5d4c47a8e3c801300ac06f8e3d1f9a001600280091c8a027c0298e310056030c056800b1c72016c23584651c9e391c1d5809b01be38d409f866f08060ff472185032e7e44d204dc005001638e402d84691c9a0024722809f00a638c401580c31c7a08bcb9688030a364c8202dc0531c6200ac724931901c638d44588e3c80170024722973700123914234846b1c9a393c34183108013014c718802b08ce11d42398e492632393c02d8e4c800b001471c97010011001609380051c6e075491580051c6e00ec0938252800b049c0298e310056029c007809b027e38d498c800b0f4e08847218005100a1ffc423812f00da01bc71d94f51c8d04be01580531c6204fc71a93190442390c99080c321c207342008e4522da) (ReplayFast.packedGroup 6 0x1548e38e5d1d3239d41c68e8d827e3a328e3d3ad238b1cec2d092c49cbb005c0108115014e015c72e91c5011a1afc3ba822d1aa5471600b8021022a3974359892900ae01543ba827d0e4e1c8488d4e5d925202d405380570042005c3b992dd0b46023413e838d045a39728e0c017125200844ab80b50046498410686bd0eea4b74aa48341069625828d8c92900ae0154189835b275e27344ab91458046005c9308055004204541068edb06a61af492149cda28a015c49480550042005c189838b06b6045476d93ae92af27341a689569d33015c74c822f1d3546ae1a588f8a33315b483f51838b4e1dd28bfc59b259545f62ce92ba9e87052c3ca4ed99db2050c7a14ef5845a3bd28bcd0bb0f4e458a8bbc46707d545c62b8842ea2db15c40ab5169812a01828b0c68f2c6945560c381bca29b13dc64051498ace15b40ed514580ae3d9a89ec6252be944e62d086189ee33dc41178f5e99a71f5c39792908c5718ac66951358b425ac2892c24b066d2ee6565956f17714476266900a959f2b3c1a58bbc9ff71cd41978ffa92db0d84aea896c9cbf1cecb2484f31c6923ae475836b24a128ee21a88a89437286c51d4b35966a05cc0b78e92966b00140b68e5e96572cd459585b9167d318e0399490989f577c6318c4e978b0cf45e2510380f6001286ec43900860e644aa963f07812486490812c9e7f0644287977d21792106420800d1e7d434e03590d2a06f11d41f84f158eb614e478a873307e51f4e3e987f707813c4e2328435092e440c0404e538ad2168428048278732209a1f9cd3327f10ce61f98338904f11d486e435983160d6419388270fc205621e1c4e3008a0f0a728c73509b3136c26c803291af394446b8e5308723c4a4c0c5430a9a2e4a4bac46b0dee126a490c47512e90b6606f838b05b122d6310819b0c311d362799036839b1e3430d81cd0c3119ae430866a858f2b5ca4b8921157e24a4123911d0e9a1cc439486310c6a4aa4a9388b52972485436d89810f12578ca4482c728de50e23a6d11d157e2b5ca4b82470dfe1d3437288b52971447655f8ad7292e091c359892112520b94a94833106da4494a1c86d501b60304897863b0c6a22d4a5c865b223a1a9a897c21b090a1bfa892cad7292e2afc12382e506620d3ca5b912f0dfe4494360901110ed44be56b9497157e091ca9486b3124224a431e86310c6a22d4a5c912f0d4e1b7416390ef22630124106512f8c6a18c456b9497157e091c17292a92a521acc34d898123b2161cad1498195ca21dc45a94b9157e2b5ca4b82470d66248449486a70eda1bfc57187310c76549c4c0911d848e1acca1c82c7084610acada801b223922d65728abf15ae525c12386b3124224a437a912f0e6218c495483312a4e2b8c45a887722621b0436186a7296e0dccab681f328721b5406d80c1084610acada801b02c944c643b8abf292e1d04362956d05525aea45acad7292e2afc12386f515ca44bc3988331069e18c431d872315560ae489886fb116a403c99d95b7296d44c655f82472a4e0cc495486b312521b0436186a7296e578c1b9955726521dd42bf9489085e51bc04386d4a25f2b5ca4b8abf04361bfc24286c115ca091ca5c912f15c644c437d88b7112e4b8c0f994392b6e4092898d497157e0aa4a1c81f32ada449443b512f957e2b5ca4b82470e7218c489782e52a521d6495492f7243a402a897cad729722afca4b8aab0572428c360863115ca44bc43b87410d8944be55f9497224b1cdc10d82472b261d3c1729529243a402c9544b03aa6e0d0c581511da41202f42174ae986820cf4574511189761c4287ecd271a1616bc698428983b20a2411c50f98d6618f412286a49ea7050c7a950f380c6393c01c8004a1df091c8d14cf98a8633e2876c16121d7136c08050e99d6a49c492350e780ea520a86fc06b230543462838d8a833f067c19596b498c7318c2dc8c42a197569469550c7a0c257cc94850c5ae360c72861c393157d2af61a583491579043628b89f7021a28da860c46b29990bf6b3082fca1631e2c9fb878ca157410c6c550a980da0a0487050a3848e1db284fc45d2866115a84ec485279942663aa85cf0f19420e2148008a0f7124c38050758a9a41b282ec55f0231415e372925e86a316b41a84e8b81963a2a828c3d10c1140fe242842e844f089c18e437b86f60a64a914f6d8506035caf7822f1ed940f6a6e96d9164e041c61f4b258c36065c59250278dd2497a3eac7d50fdd400e29d83b10a7129b6035857308de43fa517c0d3057a43ac0e047d58faa362a246c48d14da04345174f2ba0063cac5124e8b886a3a2a801c10702122ff2800c4cb25a53a2e2329114964b3a2c0e3861a94ef29dc5928109020e30f253bca7713f2043451c4fcd85b609d279ccf3918093f2e17b853896070d2c5814f9d98b63d6657181b518313ce619d8c189e573cac578810b13c93cae086810714810a2e147828b1f2d2a5654a8a5d036a27da1a8c35111b53ca6a53833d06962bf2738d001200639c421a936882d305a42cb4f21988a0cf46494f119e222ffc1a08adc9e230d2c19e8af29a4733fc6914e33830238ca0e6c0e1039934860c98d208cfb0ba433e48f5830223d2786c1a72e4d256e06a895a9e17060cb604f0781aa5152782c7472ae93bfe39d9384884b10947834ed580da))) (q (ReplayFast.packedGroup 6 0x47ec1a68ae6955f0d2c557415d89b2057493b4ab796ce0d2c55b522f81de5c6a916c0bb2b8d4896bab92290f11488e3b691f10dd610ba8ecd36323b14866043845ca18b1d54862939ea42b262cb4b521381f60c5a907c1a5063947f61bb86e3279547ee1a48ace8ec71d8c4658861103a47e6a7982f2a3ef03d46404b7d96fa2daa8fac0bb01520b5a181c3030262015a489c91316d547668ec8228970f02ac05f84bc930326045c344a78976129c91151eba8ea157c2ce91eb0a6d47be39c86312cb133562a6854319a90c269b1830897ef2fdc1a48c70a3db2bec19e8ae4a3d7069cb0751d9852e09da866c2292cbe4e52642cc830a8e3212549d52b163906d658781af036a2a4a7a3d54504f13b0676081451e8d108621085f089670a5c86644a18966128406050398eaa0de481c51d786760d0c6024e319c624b028e6c59b0ee9432e1b887550d01345e8658d16968b473419e8349168947365ac833f1685472e05480ad0bdd471e054960aa383436cb9751b78e76133439a4ceb8e7623e474a4b89a57a237a31cc63919d52e1e5c38547171146c61b6836f018146ae5b7834316fd462e13b913104f146262d78be0a15f0b3c857505ba4fe13ea54bc73f0b5a416a516ca2d1456152c6184a2d8a8615445164a79952e150c2a58a789a0f46246838553150d46262a3962a9cbf23f472f80c0a2e74e7c2459472a2c30b941ad94f92a913c560998f14839b17540e651598b9655928a4c3c508ad45161ad8390a1e3166c310861b0ba223f2650cc6b067a3282873c73b0ad24b0471886352c91433e17283331d2e0c72378c6351d291bbe37886ef018142c61a18b7aa14f0a140f3508d868e0d2c60c506581de0c62800ce3f1fb50d761ae898e9fd704e4853455d8aba4002374c6e70dd203027f0c3610eaa4e7ca39947925dd3f7e3b9827c839b07343c44f33815a02f40e34ed7a6c61aa2736d69d01811b363668f3302863b5a735cfe11cda10d42198e6a9cdb3f7c21c8e6c9fc339bc7f584371fc140e62ed878ca02b1e34ae9878a911f10a4447500984ee09ec475c0db05b517962f288ea9cbf07143104017802e397a7e9c01721cd318e00b8c629e2b005c78a4e51802e394226cc01709b125b600b896c839b005c0e643f3802e0fca71ac0171c693d4600b90b085fb005c17e4d1d802e347246cc01711b132e600b8cb89177005c45d441d802e107231bc0170c6d23a600b88e88cb7005c32d48eb802e23aa757c017219d3a6600b92fc9327005c4c940a1802e028274ac0172cdd397600b95d69c7b005cb5b4d05802e3a524e6c017247d263e00b95e69317005cb4f436b802e0daa4c1c017252925de00b89828dc3005c3704961802e4fda4afc01721e1257600b968486bb005c1ae449f802e127a4abc0172cc1252600b91589283005cae6493b802e4e3a49cc017273924de00b9172925b005c9994929802e4c32491c0172651247600b93389237005c93d4919802e462248bc0172071245600b918a9207005c83240c1802e030247ec017202900ce00b803291f3005c80448f18eaa076a473d2450b291c5600b87510bb23a52389c6bf23b119061dd92bf111a22dca4096090d0913961dd8d050e261c542728640917f562c94e470d8aa21c32447c6b120ad1eee016955a8e1b562ca7047038ea24eca335c0170d92058494884290d5a0cb445d86a7207212cc042940a8c0f091cad0821a8127024c9c680490c110f2e1e5832d0d910f2e3588429042e1a9c31a91e686034a44397859f0852085c7e98594846f0eec18042338e6a082e00b91b683bb1b9447f41db8b9e1e220dbc59f2339045e45f86848173005c038960d0066402405bc3cb146902d64058115023203d484640418082095c0eb807d0f7608da053c38b2e21016e077813680af59a409b401780ae005c83f892880af452400b405587320efa00bc01712760d2c48c4025a9021a142d495f0804710cc2ba40178046005c0db88f900aa23f2011c017036e0154011896106822472011c017036e076c011805512ba08cc4bb854f0216077419e898f0f4619aca70402392ba005c4a4802500450156494805700aa0b941ad831c80b3151c97340258b5208cc7a8853f126e262c012892d1a02240a012c05700aa223c012891d1272236c491834f27e100961a5908711f1008e02c80552a85008635986a4802f24a405b8021059a1ae47ff801711e238f44c5870c802f24a434780a7002e168c04689d2804302dc34780210e0602dc25a85a30b4245842b186070b3650b405a92dd002e00941f180230416008408b80b9085e016402a898b12be39d47518ea11d4e3a9474180051d5610e402d47038e0602da386c0571d3208b41188eae8e071c0c00b8021022a008c103868f0e1a257c91c898b1aa21dd2381c017004204540118207096a24a405c80b5014e1a3c4af8e9913161cec89a856925824aac09285f30bda1c0ca3940b792ae239c05b891b06922472473c929016a008496e9549128102de49480b700b2015c02a88f10d661dd439387210e461ce48f7831d069e0e241c383670f2a1a5447389152026245a473c05700aa239c09f822f1add2506491891c91e3005c0119261128102de05b895711e245144e640b7816e029c02b801700460b5c1038f6692af46ac4ab91b11252470400b8021022a) (q (ReplayFast.packedGroup 6 0x10ee21d93a496a72d4c489833d16e12d4e5b58b5d08762d925a7c8cb10c22e045b98b53069210ec5a74b7391962184b45843b16d52dc65b9843b16e14d962069508a6c33bfc20795cb0dc147ee8fd8c3a887723443d088cb10a210ea9adc551146d4d5e1a5833d15ea1e8c4f2534f8aa24d2e512834113c5442e621910b26832ed41a68ade956b0d2c55a4ae1869a2b827e2cf7b04623f12161c1c305854cee0e2865aa5ab1ce435792d4a67330ec8368c54a66f4ccc2a88c43988655ea999d33306960d244f0533394220d344f1533188521f5c2cf821b14e6122c05e88e68fd3091c3f44a2f850a0e0c517532f95da4cae900804b0da92e0e0d080c097032e048858b82a65310a43eb8a73221a11fc84f443b8876094c34249c3938624ea993d3632bed2c9e593855113f54c862d68d00a633166c2c953138a9255e2986c0a92c0904c63aa8130a61709143f452f98a9e2e3a888d111018132663a18c98a57f252423050578eaa478495f831c9f9b01d403880a501623f3272bd4b50dd504c61bc81310639327e2558412992f1b845a24c8b8152573a5cacb8729cd281e5038a0d172a15245cf4b5595722e1403d8b54963b049c40880a925f11bb664f8c8b0a82325a375c6ed0dd6030216ec04905b9260e35693648ea3395c2a98b1c8aff1d4435986e520ae15fc3ba436b86d6260a66cc8fd0c41335e66b8cd8a60b54bc6794b9392921162504c3d50c11281e50485530a8e281a504cb930a9628224c0c981173e2e542a08b8e99af150466b52ff8c12103c37052fd856a1b1297cc2d70725045e08b8e84a06b12a4453449f893e40d2975c4d32a394b9e3aa83172e361e32847c3b727011e3eb3c908f03421e3a95fc52705f61e3295ed201008e1b5268fc42f1fa2347a94bc623252d2a365468332a577196c3524c91992226aa3c4c033085a22ea2bfc57f0f1134263a187411a11338e312866499231cbcb464c85990a150c2a68c9083a3013c02381d091af3b1409d88d69547338c55152b3891617ca950c5a523394a762068620a52b4b6c3215291a7aa4d4a886c0ab015a1bca7aed59104ed290635892171eba1a8a0e8c4a90d6207424bdc97b1481348e0da8a5a9a3f1bac3c749d187fa104a4dfd10d1a3d26c605e8a72934b26944d889d10a8226fa68ac24d001d33fe21392168fb333fc3ec8d230b563452947c72d0e6614f2944c34d067e279229ec537081214f2943c6b1001d44ee21391f09dff4f345394ec59ed25b347624aa78c6a3bfa546ce9706252a165428a8d0b722a9a7d0cfaf02863bda5abd31f228e03147374b4d96aa2d3c5a695bb16ad003e00786a49edf037cb474f5d85420932370c6e1045a08bc7b746e19f4208c47ae42c3838a1b8212bcf571cca095c7cb405f858644ec02f527f815602ec0e44a138682284a93ec1c901760b5a93dc039006e0012736c0cd038122d623e861a8bb31aec91d436b8bb20dac31088b5071239b24c1c7510bb20dac46c89830c4149c62d78caea1333f0418c488991121d8274ac371213118de97c86371d29294652885530aa232a226bc46909ad42ce38c84e893bb124c3428e8529021c044ee8287030e42ca667c07500e209ea584cc1506962c2263bc33d18ed3336667854719991c5638a8c310a8e30d2937c5a12d5d295e4f5854313d92946528854d14ad28c61a39540945728ac2a68a30a4db0d0c61a49e7a4ba279a0d7c1af162125ee1a2897aa4d70d1caae525d86864972934d4d51609499e1a19263868e2aaa4f3c9e70696289a76fc22f1dbd49761a389e2a4af0d2ca984a75aaaa5acc0fb8bac821b043428b8a74a3ef533c60c4b3d98260d2c583424391f2090c9f34b11962206e459e4933818a24ca0e6c753039913962a684e492eb035c4ba4d2d818a34b210fc469043d320e06a8c82837f03540df474d89e647da1d3c3a70e990b6614c82d8884b167c212518589ea04625bac28316e90ebe1d791848fd31fa43524305863e0c1226bc0d109ad430614390c09267010c4995245819650ba8f2c03923c9222e0a4888a8fcf0a0c3f3524381a65cca015c1870055087e0c3821e843b08b410e4e5dabaa3972900c6b32b69477614891dc9907119c90041bf830e06fa3e6c1490f993026117898c931f57544c74195832a246a58cc347295a2b82549ca930a9a151c58c4a4193ce0d3450a49239246150c2a88a42924729042a58c8286eb14fc310833886e70dd41b9892297fb0cfc1a48c08968f2d1caee4bc5978a2ec419f8bfc978b0d245e251d794ba0d0c51b4cb3988a0d0c6594cab995630da681c33b276d31f68eb8c7d067a3062670cce11a0533e62b18cf885bb09b416e41cd8ac60732910c5630baa48841c4861e9cdb07147364cf989a6172caac4ce399f2338c2a88a8297572eac55d833f15a948fe1a58ab098870d2caa547158a9a150c62145db9892152c51b436b894612dc1b587150bb65a7447e46058362181291cd4ff069654e291bd17b1e2d2c36846955d161943b62af92b09dbf0a0c4ea4d17879e118267dccfb1a2d18e6aa7863899ef33dc2a88aa095530d2c1a48aa885db0bb48764bf997f22aa41a48aaa97f30d2c1a68b4297973b7c5e54bc397862fe4b448bac92df11dc4b74b1d8aa22c725d5c34d06822eaa7a3cf4704ed48ce06c8278a3f7442c62a4acf959e) (ReplayFast.packedGroup 6 0x8460678210955b1acc90293b1131528b66808a36930b15340124925848e3c74a3f46e586822aaa314c34b067a2ab2082c9c3020a189e45894730eba1b9434a423d896a260a082c105047a28b40d6c34b067a2c020cacdef046236e2082d10111a62244464900f11a21e8446588970e7e08f44e18985032a28b454b834b067a2bdc7948925155a2bbc83d85b328ee07e415782bb0c4e18a43248683008a2b0408290b90aa606b474249d9848e480499592bd0036007c8be873d0e625494954473d843644bc2174195930a08f439e89c313b2392c0ca8ac5152d065611f835b2a924a2c8228194958b0d2c19e8aad03f255b43458afa930b08f439e89c3145a471454b8985067a0d2c5774985a202232c44b834b067a527c556947707762612560c34b18052a5e19e834b15f108f611e8aeb06823034516c35f0e7928961a08c0c847b1cf411e8a2c917f4c6caa88a96847b22fc88088d10f42232c42886b3047a2b041af8a249583440446887a10e7e2b64616834117f650e412382a9158128967948af709261a1483d95bd0d820aa413e80792506105492f86c5980e0d04572423d847a22fc41282cd28721acc88088c9201e2bdc3628adf26361b044f187110aa6123c54b46c5859a50e41a08c010b5a3404512423d917e2b4c563910111a21e8439f9439048e0aa456294390552091c88088d10f421cfc57086c5047a41ec3618c5c95c3317c2728c3a95a70b34a1c8ac7957a52742728af6917f47141af8abd0e7e52749a788be958b30b4560c23d0d8a1b0c6154abd95b22aa61a08bfa945b1cf44e18ae306be0d04602473d8e7a1fe439e95ae8ff30d241a58ad28e7b2dc4554873d17f207e41a491011196225c39f901f08761a0c324862306960b94ad48103076e2b148be82c5158d1cf65548b7113861cf43fc91011196225c39f8bf915c20d340fb94710876407c57282e52a92188c3ac91b7154e053c56f928115b91fe64e18b7115521cf488088cb112e1cfc1a68aab28863c3c80f83b70e3215749c08add0e66133456f85b929da10ea39ec73d2202234c4488bb7087655245088b4f16a6157c0b08e308e7b4404465843b05ca1cf43ac90e726822a9c1628bb28e7b4bbc2b4873d052a55241ad8a2d0ff20edc1c68e53259a44d458e4aa996e2270c88088cb112e2fe455e834906962aa255ed10111962b0444b8abc95831cfc5d78ac117612dc64e18bb896a72aec9908bb4969f2aec9898bb2930b1c644c24b4587f6158c3ab4b4187761922560d337117d2af6787834d18860eec56c4aa9a8862b043244a9396822a361a58c6a94970d3450b4a2d912e24f43249443069a0d2c5dd49f785ca2f0a4f8cc8b1fa527a60658f12916b22d431049df8676303a4e4c6c11391270e30489c32656024c57649c381262afa49dc225063917c6977954926c617c23fcc2e525de4d8ca3d875b15191cf62d0835b2a920e4c0e1911d28b6416ca8d45f1a9ee0c4a21dcabd17550c0e2f8968309161c42176d6472e360c4a111c5df273d024e30483d501261fe455440938ff2024c3048631296a1ce41ec83c912ba270c54983411909024e35787f90e72460c30483d9296a0f244ab87390c62024c3578f5d048a0fcc49d868926c64cac3fc824f081a103c34783b71ca21cf43aa875f11a21e8411186e12b1e597415486310d5e1ce43ba8303071a04648758e7f0b0e56049538e710d823b8419e86fb1495088e5a9875e812718241ec83c90d5e1a24207868f0ff20edc318873905da088cb3f8f6f05ae02a408c9183012652d44ab86310d5e1ce44ae89c313be00b40b181371cb63b6c4fa89f713d210ec4f849df93be3942111c2ed0c12103c34787f9145a18241ec83c90d5e1a2420786311386088c0168309192d088e30483d90792270c39c94b50c62257417689570d12103c347893b04460d9c97349c386b64bbc1258e5c85db18241ec94b50792255c35786890d1e1fe4318873902320bb4b3f8f6f0eea0e1c16b85a7015225744e1802d1ca239744efc7551a29270e0498609081e1a3c4e18163026e396c73f89e113be27dc4f495fd13e10bb63fc82ed1553169c95c42ed8c120f64a5a83c912ae1abc344840f0d1e18c439c82ed12761dd44e182230eaa4e7c2be8734844718c4357822285db1ce4a5a86310c120f241ec895d02321abc344802d06060c241768aa884472d1437090210446003a554d2ff1689270e30483d9296a0f244ab86890c624c9c4e14a2d8c120edc7e28b4f0ec91fe696a87f90d5e1ce43188609296a2aa499591cd26161ce449d9659145a0cf44914b5d8eb6562495a4aa9a66e1fe696a94b515522dac31886af0c121ce48e6930b049e18fc5ae840f0d1210347bd8fef23b21fe47d74b6b86ce51cc8b99039242a1baa5aec6af0e720464554868f0c6218248e6930b265652d434483d9079224ec8ec8eff12ae596418180ad017a49d40b3827d2b62446a554caa90d1e1abc39c8631296a47345b58b5d11b30d9c3aa88d896d70d6c8a28f6f071d2d96207929c95531a3c35787390c621824a5a91cd155210341ec83c916ba48844ab922306ce1d5481c805720420c725aec6af0c121a243188eff017e003c810936116892aa63578739239a18243478b5d0c620b94aa48fe10d124c9c9b08aa896bb1abc39c91cd076e1d9446588612215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c22280938ade104a03dc35b2a920d7c4d881650ee20b94b43900b003600bc37883050d2a55241af835b1362059400d8393277e1dc41729687201600bc378867d0eb64bbc12590c524f2049ca7b83050c1228241e885a701261aec0e28a771346299c002845b00f526c68fa94c68d771d64977824b05ca43143aa835f2a921abc31887390eea473435d8bf913624d8430449b18d5e18c493c914513624b725f9cba522462fca568cad11cc1127ea05849f2395263e31883df0e720c0412386ff043644ec4c7894129264aa4a93900b0de11fa635e8631048e18243f4821726552f460dc907896f7153c83648d9863e236249dc2e5264e433a159c2b316f51cae399872b12752dee6638b7b056a2f428abc247241128367b38a0ca28b424493c95a7085d44d65e1911d840a080c0194cd7a4f601824aec95d026d27fe500833d13fd334666b8cd09e0b1cd481d80fd13253bae84a928a99f704fcaf74cc180de11b4870422b850608ac9fa4cbf88722f763de885d0f6e20e486d839912aa25441e086590dea5a925bac1d504562dd41418218962303bc1d48e3494eb29d4b598c1903ea2f42587ce9f02723baa0dacb0f036a06c465f41af962206c40d78cc097132f74abe8c368c6f596c31b49bf80e201dc22e48e1937e33ec68748c18a8e53c2436c59f0d624cc4994486ba5521cc410d47d38e4e0cda288c4c10e8a16bc2a08f05171221b446f88e111ca2184435889125c21444300804511820f9c3e9470b8a8216bc260870aa21715a41654b9fa5f22e7a881c5270a5e40ea815c4392056255287bc8cb119221e480789c8a1d7032485450e782323a4286ec46508664352832c955107e1ed492381f721b90cae19593029ed71f4441e850f08e65af4a0a4ee7807a0184af780cd1e7926fe67d89be9dcb3b9c7b58231045e3b9273bc1990336529222dc14908b6050c73b4e7f81764192739ce731cfd3bd61d692249dcf3dac2858ef51dcd434e2098619090e5842834cbed14f9419605482da9e873d0c3705017848209ea7c5c0bf22ad28a651480bb1e3f037c16d46bb8d76405a744c29920d12fc6298811512ae41925d1c47f0de52ba60348f8a89db1cac57443a789da0e9c20947c589161f125a8cfa908e63ec215bc10d207a1b0c45e42b3856e0acc5f842b796a20adc5d143e18c660f849c04e598ad641fa59acb351e3e2cd472c8e88a18f3f04b2f9068a18b4d8c7e08330a173255c1f94b2994ee424c81e46578b5a2ca2319c6bd0c66080c32b43e18e5e0f8447c5095a4663d1a0f7d03b03dd41b6961907320d9238e3a288e2a04f484c39a4ab9a6264b5cafc48d7941a235c5c2407b957201ec5c24a679442299c08c8a770122440c4fc501d8c62003a800c59f085205a27f0d09526b20a948344fdb8b5e3f162ff92d729d50c260ef83089ef708a43dd8eee9ce3077c7384eff8eb23bfa2f8c5f10eb245827b7d2e120e64c4a7aec08701c93c4e15c82b317793c3e7ed909526b20c5c05d813694231ccc174905b022a13ea4fec365026a0c4a0fdc1fb13f9146628c91f293fb27f40fc8a10999700b417392e6860b0b941ad83052a91302e8b985eb273d2bfe08a917c95d31cbc399900092a72ba4605834b15fd0cfe4a98bbf067e302a4a9c34912a52e265c48f0498c3332c1a18c6e987b3184a4c8c3c9cb71d5472d4cd5a7ce13e20f7c1ef1eb9284e172837112f907ee0fd961693c34a2450989e0999b335466649499292104a77fd56701de3f6a31bc2e50c6d29d631f8a749dc31ab495d4b93878a2d3c213826904822e4a137c6bf04de2eda738d65f26be1c4272ed46f262135566ab8d532092355272dc37128f5394e39983f29ca31ba40054a5194a20d0c5154e31884e0f1431d96029a2b134c8634cff88121a1a61acc971c6926ce4d98349145728ac2a885531869337e35885ef21ee4dca669c5fb1435325e01894c898bb234c44888d10f42232c428928513b923fe10481048dab40749d24421a59e15a421043738d62091c36a8089010e2d3c0388941131e549c1b986eb08461a9a212cabf0d821b0c47f923882bb16a466940098c6a1ac42cf8c9718ba10a421290270012085c122803302ba1ba44a49218997306b45124c978b3e5a041804c858d7e167c21481b70e4a1c8c2c892770fae068436f865b09424862512ca2515d505c6624854702e1317604483d3272d272698d89c927210c06214821b0c0e1cbc1804c5ba6820d2cac69340884310a435884cd24060f3c72486c903421082603cae718aa30ec62f854d180741d49b5816d25852cfe6618347167d2ca62d78b289777070c99d4bb78cea270c9358105138619d48fb42c786860d1c1634bb18aba4a5c9d149d9877613a233ac1051606041455f8aed0d6650e412389d905522c141dd93a72472506ca608675296e1b0499294e4975f15c429d4bab95824d2a4f9ca33069627ca59ccb390696316a5c0c7f92b5d2dce2a18b90952f2a5ca4d415d803605724c6c22f131904c6174813096e31cecae84b538e764a825a7c63b19fd02de26780b6963b132c8f540b9808e02e257cc59b0c4129b60c68a6c92df0a4c4b74ae181aa5d420aec0af02b906d61be81b48cd70d9c86243cb9fc2552205ac04701690c0633583cb06012b4e0c490d2931b119c4c64ac78e8e337a562c0731971) (ReplayFast.packedGroup 6 0x1ca23c4c9b5028a14749178eb0835706ac394c4111f5d07a679d8e79136a0514758805b0a0614840f48fa88357038c7cd828701ba399401b806901c23cec06193350f4e06ac7d88477030e224a0d5c0e301ba39940708f3b006e4cd43d58f9b03563c940c093c908ea12b62038fa883571ea43da87a703563e9c0718f9b050e0374732803700d2038479d80c3095a490c4498fa503063bdc07b86e9086e1bce4868faa8dd3020412a933d1f2d12b623a84711f523eac25693bc8357038c7cd828701ba399401b806901c23cec0618dc307fe3ea423a840b1f5e4cd43d387a90f5e490c44987b510323e940c3818103063ec47928ef70dc23d5c8cf825d03563d9c15e46e181ee029474b875b060e440c74c46dd80b63ac2369c51d1ded1b4642987eb019e17f40e082b9291d1aee5588b5f020e2812080cf3311aa318c8ca8100835f06bc54a41b5836a348a34cce570de5181eb3f8f468b931724630433592fa091c40386071e3a2d3c396833525ea12146829025158919d63598247100e181c78e94ab090a44348128f46801f1acc4be82470e62003a0b0c1610f11187e0d88b7a8be3191c43290b28b9306dc651833d18dd161606690b4854b19c41529358895f3b9437043538c3e543c89c8619095e1b7408c8bb70ee61614667870904fa4254349868b01b20a849b1891b232a070c19083531419161630c859b2a1e187c89c84af0b0a104c29d870911661a3c08c8bb70bea1a4c53b83cb000a3b1474e8e9b1d4e3aac7528ea100d22d545eb83210712033c86e82ab1d3e079c4294585aa1e18642cd909d0c3e38e489c8119095e2edc3b986f50bea1c24347827d0d26100c53b83cb1d463a6c7538ea91d563a9423980cf0a0a40a44a144af8e1218643b9950f0c3e1a3c9b78209212a39ec5dd90ef15d9116e4768c04888b29a45528493153111062c689b688570e6c21b88832c4601fa211c741227a554a1adc01d216d0d56036920c83d347fc1f88fe50cc23e9a0dbd54925de092412582e52d0e0d7c1ad837d088a1bd435688b10cfa08240db84150d3e108c215835505a2240c631815f033a110408295ab095e07a450d94430b0a4404466959518b507a608c820908b607a47978b0f2665116e2188dbd1e6e3bcc7568775120e11247314441888a108c97782492a920d6c35681b70d3e0d5417296871206057c458842b0d420d7c33e82090dea092c182837d079611040f48f9508b63ffc9d187d888b7046453b8eac888336bc7b987750b0e53dc1c68f2f08b6482c220867488b73e0c1d8853b085e4adc2988b0f15090d563888977072507a6191835503d110aeb438fd9288e240c8884355852611dc8a787792ced07a614983231b761dd42c394f71de2063c1aa882f106207a423a846b1f123e3c220853a83d30a4c17286d103d2196474090c52801108e97781b70d3e1a841af84450cfa082445886ad0dea092caa4835b05ca0c141be80ad017a118c4cd84810906108c215900b024e04142f894f707960e3495b845b0d761f647ca85c91f0519d67978f831f0217ecb1045c986460a4c0f488ad10560d5469081851e6907a614986d30da21de432c8f89218a19847af41b7a5de092c17284451c8e43141af867d04121ab4aa4835b060a0c8c33a87230e521a740f48775063a24eca7b85030ae226840db8581023204141e58a771d3e3ab4755914f110a172233ad2ef05ca11141af867d04121ab412496872a920d6c18286a30dba19d40af890301820e4c070891b28161a6233ac44525de092c1728e47218a0d7c33e88b104925a1caa4835b060a53dc18e875b0cea11141ad86dd25de0924aa48c630e120e4a35dc2091ffe482c08c810514ce29dc1e58e8d1ce91a660828ad08ceb53dc36e86c11c8e082405482d1096205940938393005e03845dd891b07fa19d422c81050fb2235c1e58f708ceb082420786990cea1b845fc4675867256ac33a8ad08d33238434c8ce1140e3b9468646998dc23e4c5a6467d8d1e111603d8305088a1ce434a43cb8d76464a03dc35b2a920d7c4d8807b079618d43ac82e529ee402c18e87350ede19c492f407b8796506403d92ef04920b94b43835f2a920d6c18286990d3e19f416b877513620e4c39c80c1102210741048e51020a116a35dcbf3224656cc5df467da5de506434c83cb00f60d7c05680a925de1a7caa4835b0eea1c94a7b867d09622d142f7467d8e72082439d80a9024e19f46de8dbb1b5e35443bc903c8cfb1ce439d94430b0a292ca58458597822a3222dc73904121cec53b845a8797506431a875925de0b941af954906b60c148db8161079610a434f94890b1e4bdc39a8209176e29dc08c845b9aa252c45e08bf287970f2c392844580f60d7c1828775233a1abc22243cbaa92057c3ac82e50c6a46dc03d92ef04925a1c1af835b060a164497b87350ede082492f93b10dd204641e583931d1e245422e8bb714ee35446b08d63000a2fcc21a95da879704643b780df139a246c22e8bb714ee35446ab800504622d5203dc3cb0ee20d7c03d81b7060a11161048bb715a10f2e3b8835f00f60f2caa4858702c216143b9835b05ca18c497b92a714e64434ae5890480f70d6caa4835f13621dc43b992ef04920b94b43830507960594805801b005e1bc433e87290eb601ec16b95cb01c629cc1fe842f16a6)) (q (ReplayFast.packedGroup 6 0x20cc4a185ab083100ae06e8fad086a030c20d884d10661eac4298e4f056a1262003c0dd1f5a3ec423486791f52001c73282591e76037c7cd803700263eac21a86e113d20aac9ee401381be3e6c01580dd1f5a11a40618013092e21543da86971151004e06f8f9b00d203747d68469018602b405480a51b8610c421c869f0d363e9c7cb83a5279a0a04009880d0ff6203c3d587c127821e140c68ef700a23c9407b895c8027095414083a504724bcc0e980131eae264c26d869d21d606340c88f2501ee3bda34ed0db07d6140c287924d281e3bda12cc02b01ba3eb423480c3006e087c3db8857092e10d47d5869f1f2e09640bd807c843f00dc0d480dd1f5a02a486d87ab1cf24cd44da81451f5e3ac4077805b0a063ad40f4d14d1f4d00ae06e8fad08d2030c0158fab073a10d4856402b9f661a747cd80df1e7603747d680a900561ba4825885710a61eac0f4887d1cf21b3c10f89b5028a140c36e46e98d3a3e6c06f8f3b030e03747d68469018602b436386cb20563e9c0f488571102125c2e284310ae24f320f4c0a921b61eac81b90bd1cf2140c77b81450db900ae01b8f3b030e01a406e8fad08d2030c054802b21c21e9c86d93351f5e103c0f4469d80d203747d68469018602b46e182a9050e25d442b885510a61eac3da889303ce437c3c281911f4a3c943708ef7006e3eac07b86e9086210e474b8fa7061e3e4481d8992800f19e47d48fb101ba3eb406d80d91f363cec0038fab00de1a747d982870dee2b8234ecfab01ba3eb47d888af0d3a3e9a457d0dd10aa212c765469d9f560e7406c8f3b030e036c7cd80dd1f5a11a4061869d1f2e42a486d83eb0a0a241a34ec04b1f56036479d80db1f3603747d6869d0f0a09a4a2747859ece5c5c7ab469d873a01bc06e8fad08d2030c0548dc30f4e1ec441e924310ba454c1f58fa509361964281850f0dea443477b87850d3a015a003c0d91e76061c06d8f9b01ba3eb423480c3000e1ec43d5885d215225d4306400d8d3e3eca003c0d91e76061c06d8f9b01ba3eb423480c3001a25d47d9869f1f2e42a400390db115d001e06c8f3b000e0e6499a8fa7120f103c7d748af81ba3eb406d8f9b12ea3ecc23480c3092e10c434d849b0dea036479d8187015a370c45786590d3e44347cb87771daa21cc2e2857107621d5439a400d81b23cec06e8fad08d2030c42b885321b62454015890521be00344da8f2507d623362818e968cf33ec446689071f5619e4732891581b6245233ccfb10cf2233248ac9151f3519e64838fab013a030c48a8f9b01be3cec33c8eb1028a05dc8f48e78922b0a1c140860d8c1a3eca33cc9071f56027406e8fad08d2030c6e18f3b122a1e9c3d687b110fa1fc442e8497093610c421c853b1f4e15c42e185c50a061b2c74084011f6619e47d7858f126205bc79249159e7600dc054893b1cf1241e06e8fad08d2241c42a884b122924ee99a89b51f5e148402d491581ba3eb42018ecb1f4d241e06e8fad0186125c21987d8919b03747d68fb108d212ec73280db01b23e6c48388cd1f56100c86e8fa6920f3cec06e8fad08d2030c429890521be052c4da8f2527ca3eba466c0dd1f5a030c24b84311199241642b88530f5600ac0008060919b14ec06e8fad0186370c24d89750dea3ecc337869b1d024bac88644bb81ba3eb47d88469018601a425d8ef70322224c3e48853110e125c2188439086a3e9c7d5853b0ae2170c28388ad88023eba25dc06901ba3eb47d88469018602b405580a509763cecba780370dc23eac1d588cd21be079c7928fa5120a22b49ee490581ee00dc7cd80dd1f5a030c0528f67120a39e43d487b5115a1ba2482c0f71b863a5c3ad85210a523ebc71a88d782923ac2466c0dd1f5a030c4298497115b10e43ecc4031f4d1b8601b8f9b00d203747d68469018602ac21a89e9092e4f74127825510a63d9c7cb90df03ce4cb4792832d1f4912ee03480dd1f5a3ec4234802b01ba3eb406187a710a6125c21c8fa708023ebc01b902286473ac4094c8851f55037606180dd1cca00dc3ec812900c106aea268f9682531ea43da87a710120374732803701c23cec0718f9b0186370c094809d030e06140c081831f623e947928ef724aa5bfc07b890d06463e5c3748fab25f610dc7ab86e11f4d04a63d687f10f521ed43d387df0fb2038479d80dd1cca038c7cd80c3015604a47588177282649940dd8d2d1eae093c1c18f97265a07847d2832325e246e4792412982523ebc3d487b50f4e20f40d58fb301ba39940708f3b01c63e6c05484bb080e3ea42068fa712ce3ec44428d2d0c1922160b78f2501e2507a441d4891e4920c69b4869784aa183634f8f9689773eac25681291f5e1e9c41e87ab03563ecc06e8e6500d2038479d80e31f3602a423689431e2e490c87585030a0a19647d28f971f62479c3c3869709760c0a094c1ab1f66038479d80dd1cca038c7cd860d10623ac4202812890631ea43da825f24c918360c3818503063ec47d28ef70a3a3c32094cfa90f5a1fc43d387d10fb206ac7d980e11e76037473280e31f36030c054883108da2d447d5860d0a06147477b8d8b02523c9407394888c1b183478683691f4a3c941c1922690631e9c41e87ab00d2490c8758fa51f2e20c42818f0d1f623dac02d8ef69063250c417c69f1f551f660708f3b0296) (q (ReplayFast.packedGroup 6 0x1634292d4491f550ea62fe90dd29123eaa000c1291f4e001c06e8fad07523ea423385250a3a3ebc183929f1f4a000473245258a0604a47d380dd1f5a0ea47d48eb5107e1ed401e8399105a001c3968733015a02a405580a50a7226d448d892d1cca3d9c21c87fa8753146c2968fa0825303747d6812908ce0abe2018fa882573fec7cb41298a06001c06e8fad025204ac7d7851b0a3a3ea477b83a922de410415743a9800e04ec75880f3229904ae09480070a7e04ac1838fa0825704a4003812b065f0c1c77b412b81ba3eb40958f3b0bfa030c0c190f5061f04ac79d85031e1504ae2818007015a02a4055891b1cca39e43d387d102563bdc157cd8b033e3c92095c307000d04a628180070e621cb439980dd1f5a02b405580a51b863e940008e6502523cec4968f9b050a04ac7d7820b0316063c7928ef70a5a3ea410f8e790f4e20f48bb8943072e3eac2208f0508621a7210fc1491d620b94924420b806e01a400380c3228e3d9c0f1930082573e9405280ad015604a479d892d1f360a140008e65006e01a428180070186146c28e8fa91dee063c42087c9228e04ec4238f671d62250c0f180f313263eaa094cfa5030a000473280690a06001c06e8fad018600dc0958faf0bfa052c99a87a70f5a1f4444987f1051638cc9a18f251dee0cbc92a400181ba3eb406180db01b23e6c79d8383030a04ac7d78e3b02520004368412b8a361a5c7d441298bfa052c8b39334800f03747d680c3000e087c7d781291cca036c06c8f9b1e7617f40a5812b061e0abc10593351f4a1eb41c181851e990c3e6e1846b08ce11947d98fa91f56149429593b4841704ac0948e6504163e9c025821f1f5e036479d814b01ba3eb42fe80db1f36001c0618dc3055e4cd469487b10dea1bdc42e8fb3092e479c21893550cd90abe095850304163e9c0948e6501b23cec00380dd1f5a02946e1803900763ac47ab82af1f525bd477b852f0a4e2c42095c20b1f4e087c7d781291cca036479d814b01ba3eb42fe80db1f36001c06180a9014a370c1578fa908ce04ac7d982870dee25d44ad8d2910a63bdc00080390076490c4498eb11eae3e940c080ef061e3c941d48e350b16049a095c0dd1f5a0abc7d484670252399410f8faf01b23cec0a580db1f36001c095933522820004368860d1f491b460a5818524861b42095c0dd1f5a04a4732821f1f5e036479d814b0bfa036c7cd800701861eb43f8860d02563e92306c0ad0f0e1b5c57c823a855f1f64105c21f1f5e04a473280d91e76052c06e8fad0bfa036c7cd80070c1a3b9c3d8885d12ea43747d98fab075651640bac66f245104a610f8faf000e03747d680a904163e9c0948fa102924a7c7588fa90a5a016a094c20b1f4e05d405280ad000e02ac0948f3b125a3e6c06e8fad1cf24da43d387b104aa20cc42e8f9722b63ecc34f8ecb1f55082e0ba80a5015a001c05581291e7624b47cd820b055e4da212fc4651f55082e0ba80a5015a001c05581291e7624b410f8faf01ba3eb40548dc31f420524758805b01de14bc29383a91c6a1a720bac0a5015a001c05581291e7624b47cd80dd1f5a10c421a84391f563e9c1d28fd108823c94105825f02ea233a105c21f1f5e02946e18fa102923ac402786e901de082a374c0a9014a013c077895c8647370c3ba4129806e087c7d7800701ba3eb42fe933502961ea43d687b10f6a1fc442e8e331e4a0c8c7d38129086210d4374412981ba3eb406180a9280601fc24b8eb108ca04a2191c21f1f5e00dc99a87b110ba1ea43da80dd1f5a17f400380a90872478c86e940306451b764428eb08cf305bc2b884db824e3c9210fc6791cca03747d684091f52001c05680ab014a087c79d892d09b61a7420c81f3014a02b40558f3b125a3e6c06e8fad006e0e6436e8e4f0ff61edc3de90db1072217475a89550782456c3a48ce325b64b8a3fdc0a5015a02ac4968f9b0c1e03747d680c31152093c12a82b51f2e25440e5932d10ae51a486d93530a063ad236ec7a90f6a097c454469d9f363d5c3c2911308a9136e33c8e6501ba136c7d6421f9cca00dc06e8fad08ce030c0d4821f0d2e16d43db87e30fde213442b869d1f4e1b7424b8e33086210d43c4cf250dd33fcc7d546dd81ba3eb406185f5191615c436e84351f561634792816f030206ec19d81588dbb030c054940300fe269c191469d82f6487a34bc5030a3a5bd477b4679800e102406c85b50832183606c8f3b01b63e6c06e8fad1f52119c061803d24b6018432c87a70f621eac419885d0c1a1bd437b8fb323ce3e940c2972f1d9620bc7cb460d81ba3eb441e8eb50a06036479d80db1f36119c06189c709363eac2fa83691e4a01ac0c0809b215218322dac7891e75001e06e8fad1f62001c2fb8faf005616c62048fa8805702a405580ad01ba3eb47d885fb1e76246c73285f71f5e00ac26dc43908310abe127825d04aa3d5c7cb8051289d00ae0158fab015202ac05680dd1f5a17ec79d891b1cca01a406f8f9b08d20abc12a8f970d3e3ecc14386f72182456c2da91d110b50abe05480ab015a03747d685fb1e76246c732803701be3e6c2fb8faf08d2030c45487b70f7a436c3d5885d1c9e126415791150b623ad420cc40f1f4d00ae06e8fad0bf63cec06f8f9b015202ac056891b1cca11a41ce8435005628ec3db87b321b6) (ReplayFast.packedGroup 6 0x3eaa006c1a9028a0034758402b808e4132009c32700d616dc193806b02b20d643f2899c801b011c82689b4800f436cb9790e11f2e0a4c0064001814a001c39680131e7600ac7328001028a3ac40238bf0800300ac73280db1f3600047d880131e76061c06e8fad0bf603b42348007018602a40368f9701e6093c1348f67228228bc3d387ad0f623e943f8885d065607048258f250562437a036c1870bf611a403682811daa42a457087f10f56070415c914081e700ac73280db1f3600047d880131e76061c06e8fad0bf611a400387310e5a1ccc06180ab1b8607b41268ffb06523c947d2806b07063e8a015c0011f62004c79d80dd1f5a17ec23480c30056125c42a87b501e600dc03f40f381e63ac40098f3b01da02a40b784da805703747d6843900563e9a079c0dd1f5a00047d880131e7617ec23480c3007e05dc10f8fa70056589403f402b81da03747d680ad086210d49e68faa802700047d88007015a02a4055891b01be39947cd80f31d62004c3f1802b049e09540948f971e4a06340f6824d02e603ac0aa402b80261edc05480ab015a246c732803701da03747d680c3248e28ec0408fa71f5610c49e6401381e63ac405480ab015a246c73280011f62001c86d87ab1cf204ec0a48ef71f5e03e4a43830f0a063ea40158943002503ce05480ab015a246c732803701da00047d880070e5a1ccc06e8fad014a370c07988111e4a06340df820b03c638d41cb820d040e18fc32a824f1f4e10e49238b3b0781082e05480ab015a246c7328069006e037c7cd80dd1f5a00047d884691ece3d5c7278b5704ba1ea414382810f6a3ecc7cb8a3b105d06fe06f8f9b015202ac056891b1cca03747d6804d009e3d9c7ab8fa71c9e09740cfd113248d03b600080070e6603747d6857101da067c79285930ee6167c0df8e6502de05cc79d8eb101be3e6c105804d009e3d9c7ab827d1f4e097421c8b488417001c2b880ed033e3c940df8e6502e63ac40798001099204720dfc001000e15c40cf84c91e4a03b406c8f3b02da3ac4079960c833f001c05480fd05ca058a076c0dd1f5a00047d88469000e030c0768e6500d206fc79d80df1f3600dc10585f700563ebc7d48259061e3bdc1558ffd1e4a04a40cf807d1f4a429c3d942ab806e01a43f187e50f561ee40518e4f055601f20cfc19f000d0c3e07c8521290d09660008fb1000e06440c98524841706fc79d80df01da39940008fb10416027425d86e11f52004e0098faa8417030c06e8fad00023ec423480ed1cca06fc79d80df1f360c3c10f8fa7000e170c12c8ef7060e3e94142820a861f00dc440887f10e61eac3da88591c9e01f415a849a837f03b473280dd1f5a00047d88469000e030c0d485fb030e06fc7d283071dee087c7d382590b86221c3f989b5037909660008fb10a1e141c4568fa8843f10e4b1291e2837f00047d8818701ba3eb42fd81a901da399400380c3015206fc0de89b5126203e409b8faf0a4209647d441bf80023ec40c380dd1f5a17ec034846901861fac3f9887d10ba171424b8779086a3ecc7d5869f0516224a076c0dd1f5a00047d88469000e030c06d80d91f363cec2fd818701da0c1c7d28383050a06fc3f5887d21be170c4668f2481db03747d680011f62036479d85fb01863bdc4da890b0fde1fac3d58f6b1dce1f647d44001800e03747d680c300020c3c79d852f079a3e9c1d48ee7007a1e9c3d487ad0fbe1ed43f8821f1e4a162c8f18995037a39942fa80db19163e6c2b8838302ae3e94076832e8b17162c732830f1e76087c792816d1d62011c8278006843f0f347d380dd061e0ea477387a71066001c7d680a901fa0594a44821e8b170f347d380dd061e0ea477387a710663cec0038fad015205bc2958f251f5603f40b28571289114be0c281830a4b0cbc7d243cd861e3cec06e8fad079a3bdc2078faf0a4a0aba295c1770db9149628596f488ab23d479243cd8002001c07c971a87530c3c00080070e621cb40548dc300ae26d2187c001000e1cc439680a91b860c3c7d383a900ae103c7d043a9861e3e9c05280ad015624b47cd80a912363994003872d0e6603747d68dc31cf21e9c40483a9086210d47d583a508823c941e688cf02e63ac4079804f006638d40f68f5725e63e5a1e6c00701560294127825d04aa3d5c7cb81e300a2250412643a99cf21ea43da8037000e1cb439980c3015602946e1936908aa01fc127825502523d5c7cb8f2503c601448e4824d02e625041e6950b1d610c3e05280ad015624b47cd80a912363994003872d0e6603747d680c31b8610e41878f250752487c9b48173049e09747588f5701e6013471a91c9072e18fc4a343a9861e3c9405480ab015a246c73280dd1f5a10e403480a5125a3e6c00080070e621cb46e180571dee3e8409d81891d6243047d9867b1f4a0a141d4825d237e3d5a1d4c0dd1f5a10e403490c11f66001c39680a90e62370c02b8ef7006e49147458fa92e563eaa187c0a9015602b448d8e6501ba3eb421c80a5125a3e6c0008007025222a49b487b3025620cc3078c8b06d2087e2b885248257087c7d74129800e1cc439687330156370c12782550255000600380dd1f5a140c0948fa7000257bc3d387b1107a1f44419885d1d6a3ea428d852d1f5e3bdc1878d8b1f4a3c94b0380fd1d620ea479d88110ae2)))) (q (q (ReplayFast.packedGroup 6 0x13dc7d3800102b310e44018e64825757bc219839b024f50443d4402b881a04ac7d5815908224b3401584df024d05667d3839b09be001ca3a84511cca010c21b83bf10761ec473c41279f5e3eac003800102b2101c7d4812708da3ec423e90330bd648bc25e8f3b02fe213c77b86db019a3e6c2858fb3050e2102095c02b0002370c23c84bd02563ebc27a92ca82b3001c2f48a891f6104ae015800108f212f4206853f259a10bc1d8853b005e13e47d4812b0a06142c2828ef702ab5c6c7d8412b88a239947d48fa7000e1c1c7d98e7908ea1e9c41e91fe824f0e7400385051156025479d880b1cc9047e3228556805700ac256406987360efa015c02b1f5e137c00380691e760f3c7d38a35259a0e6426588ab1f6212742f581a7034a0c4a07ccd8b1e4901a60158069089a48ea053c50b012b3d2c73c40699f5e001c7d38a35259a132c8198811281e3ec47928ef70a0e42ac4b3402b8862137c00384f71f4e00f401584051f52015441d87b11cf2018473280cf247a3e6a015cfa71e76033401e8007080a01847d487a90fee0152003c0071e7602547d08faf02923ac4077819700d23eb400080f90946047c01580732362058a015c0a71f36001c79d80951f42065c0348fad01f2128c000811f12523e5c14086111f6217d47d781491d62503c281802b1cca031479292d114da3eac2989034823f01a47d680071e7603e43088fb1095217d40538f9b012a3e847d781491d62503c28180ef032e00ac73280c51f4a44cc8f09657050a047a053c0071e7602547d0819700d23eb400080f90952128c49b80a700d23eb40038f3b0c223ec42fa80951f423ebc0a48eb1281e140c0778197005639940628fa522664784b2b828b023f04ac98c853b1e4a29b47d540f9800e3cec04a8fa101e7065c00081c8813b046408a80f509f1025603484111f5900ae0348fad000e3cec000809d0392185c7d78fa1029200ac7584069812a01a40038f3b000203cc0e486130b463ebc40188d681e701a404ec0071e7606640cb81551dee072c09d838f247a3ac204ac0f31f52119c03480071e76000408f85f502aa071c07c8095024e00040038f3b023e05540e380f9012a02741be8dc300d2093c3ba827304e23e6c7b38fb70f0905560038f3b032e3bdc7d0813b1d6204a62b4811881f3047c2fa80f31f52119c03480071e76070c06880f9024f43ec45993bf1d6210c400d804b0276125c7d38ef710ae0e6409b90db0a060faa07ccdc300d203441be80f31f52119c13987751eae09ac13880f8823f001c79d80010392065c77b80691b8604ec758880b205e43ea07ccf9b1ece3bf47cb40f380d2123c0038f3b1b8603cc07c8eb1101643ec35f802b1f42547c87d80471016469c89640f9829210247d740f380d2001c79d8dc301e63ac40a488ac81e7114c40540eda1b640da06ec29b090a4652054d36f186901a60348fa7081e3ebc7d08149258e3ac2036c0cb2d8a01fa034ce6508720edc24780071e7601b403480a7015101a60038f3b002610e406580691b86029c7d280dd049e491c3de87b510ba43542fa90c902fe065c3e08ef71f420a2c09d82671d6246143ba40dd800e3cec0538fa5002610e406580690002558406e885510a6217442587b523c603b407982d704fe224c0f3818f03163ec47658ef70de63c92079c1c30026032c034848f1b86240c0798fb30526224c0f3818f03163ec477b8f250b9a53da079c9610e0a184c1a940ed800e3cec6e180a71f4a01a4864948502fe065c8fa8f250f923e840b982931d623ecc8c2870481bb435424c85f50dea49f2054cfa500e601d403b95d51e4a3e5c22c8327131101b67328f9b015220e47cd8e6500da02a621c87b7109a215c454915b04aa3ecc7cb869f2e9a3eaa036cf9b0872010c03490db0f56393c7b3823100da3ac402681151d62039c07780f11dee3e847928189218210247d4839908ce0fb475a83c10e9218ac94a8ce280db001c79d814902763ebc77b85b107323ad41e085030c7e51bca434041a90e3bda009c46b08d23ecc4b08fb0801b10e44a74007835205140a589b51d623ebc07785b51f62001c0068521026e3a5c77f80bd1e4a473c7408fa71f5610142b98d351f5900360d4814b1f5e16d47d881451d6226d407780cd1f520034792811909be13dc2648fa7007a0e6408a8531008e39940b7842b129e10e47d58431114e3eb2006c1a902963ebc2da8b51000e3ec40c381451d6226d407780cd000201cc0ce8e972266140c0098e6500d200340d894f702c64cf42b891b11f2e43fc2e1828d10e63ecc42c91bd090a3eb47d58435092d004e039811f024e46c42ee8802801b3a5c2818fa901de00dc0068fab229a3e9c4a18437128900360348e970a0606740778001229a3e9c8ff883f21b61ed487091e304fe3abc7d640078352052c7d785b51f62061c0a28eb1136a03bc0668dc30e661cb4398800d1cca01a401b830705ca0b9c7d2914d1f4e01047d48b510026001c92a8f24800f00dc7d88187019a05bc21580071f55004e05d827f00ae438428190db23fd001e0a78fa5006e3ec4003806d1f2e0a2c009406d80d2093434f824f1f6601f4149879e808303bc6e18521026e3a5c0578f2502de10ac7d583ab1d0238d467f8f570d3e01047cb400783d23c947d2803700d23ec421591ff000e) (q (ReplayFast.packedGroup 6 0x4a60098eb11e4a05cc06280071f4e487c44587291f59049e0098eb102e600040c6818b1f623e942418939123a07b2069c0131d6205b40938fae81370004757847900263ac43f191b901363e6c49b82991359026e0098eb101d606043f181570ae2000475781291f66001c06981bd028e3ebc04d84051f51026e0c0806b08ea026a0a3c5f5087e3e9c0098eb101d611e4003811323a617e43e58fb1107a17ac82385031f5211d48ff4129800e0a6c1538f9b016e3e92093c0131d6206040a38fad019a222c7d3843f0ae223d2089c18100263ac40758ef7019a479444587e31f4e055c05cc571087d02de06991808057100c015409580263ac400381a50336068477b8f3b1e4a05b4485402b881200aa02ad5ef22964372015c0131d6200ac77b80e91f4e3eb47d780072bde03443d487cd214a0d2c089402b8056065c7d38fad0bea001c6e195ef0f62217486e8fab1d0219cc334805680573cec7d38faf00263ac427180131d62001c74b89eb02da3c92009c02b025202dc7d380b91dee03bc04a8fad00aa0554009812682ab16842ae940f0c41025604a84ac817302547d480b901f3101c7d640b9817203c479280951f5202dc7d380071b860564af7846b0f4e3ecc3e8867f0a06362a05cc0f91e4a02e479d80b71f4e04a47d7802b0bea001c07a87ad0fe238cc8d78e64817302dc7d38129005600046e181551f62066c308860b1f5a015400981591cca11ac84b88031f6609cc7e9960d19aa02e20aac0f91e4a04a47d7802b0bea001c28390d10fb6410443a87ad0aaa137c0038e79024f583473240f9816e04a407c8811259a046207cc0f91f6204a47d78507016e3e9c01585f5000e3cec07a87ad106e155426f811881f302dc094802b24a64b4c08c40f5807a4cd204ac0b702523ebc01585f5000e025426f85a109f203d407c8ef70a163c6c437883d0fa23dac4a18d8b1f62220c7d540f9805602542d080b7025213e407a855d09be3e9c1cc8faf000e503c79d88ab02a9025604a802b025202dc1f284a9082502560948faf016e3e9c00380011006399407c8fab086e049c77b89331cf202543d385030a0a20cca078fb1134e3cec0d28678824f03e47d58001100639940948faf000e029a07cc0011006399407c8fad07ca04a47d7802b0bea001c0bf8ef70a16049c5a886111e7607a49ff8f2483d31f54719417f81f23eb40948faf016e3e9c01580071cf21e9c41e89671f6218440d2890d1e7614ac0f4412782523ebc05b8fa7005617d4003850b23fe210c82088371b1615647928bb701e24c4207cc0b71f4e119c0ac40b782523ebc00384031f5202dc7d68e411cca03e47d58127012903e609480b71f5a390473284031f52013c7d780071cf21e9c3d687d10fe220dc07c84df023a03bc0788ef71e4a142c6c540f982523ebc01585f5000e3c6c2aa8ef70a061414077940f1f62522412c40b788063ea40038001016e215c3d580f91f5605fc73c8e6482ff111c40140b788063ea405b950b02523ebc233804f005617d400380d1043e05fc24b8e651f5610c473c83e30f5a1fc441b8655176e156428185050a163ec477b8441281e09667928e331e7505fe01585f501a2087c0bf849681f304a47d790db024e250a05bc129000203e401783a5016e3eac93a8e65086a004a07cc4df1f52001c000825901f2215c3d58e791cca0f3c40140f981a204a47d78467005617d410f84971cca10c407c425989e6137c7d481291f5e119c01585f5000e140c2aa886f10e220f442b89431f564e4c2e58483136e4f3c2188e650196125a009c0071cf21ec442e87ad0fe2031401585f5092e11a423584651f623ecc7d5948900ee20c47928f9b1c66004c79d421f9c823eb40008803005617d4068820a825304a40154159805617d40038158841710c4223825f092d01fe06280071cf201fc3d68fb10fe245520f6cf971a5a3e6a0f4cf250a7e010c01585f5000e078c90f89331cf210c47d68fab0f5a11e43f88e331e761844a07875b1f224b4429d853283c739e4062921a837f1c5461e41278a06049a0bfc4351cc901fe06a8007006e39e43d487ad0f6a1fc403f93151c6610c43c4416f830e0354003885710b224143d587f11cf2019c8828e6d1cca0ab47ab90e31f350566af787b110ba015486a4069a1563ad202ac00108620562015c11900aa3ebc0158fad00d205bc7d392cd037e3ea4093817e837f001caf787b110ba06fc86e8fab1d0214ec33784311f6611ac86a417f80aa05bc9668fa700d23ebc0158fad09be001c0bf8fa92bde1eb441b8555037f17f42fb8f3b1f62121c818417f82de015401583e5082505be03480551f5e00ac7d684df000e0f3c1e384031f5203e4732880b1e7617f40938a7c81f3001c73c87ad0f621fc442e80f90a0a142c7d88ef7281e3cec2fe8e3319063c9421a84411f5503e60038e790f5a20dc3d387d1012a15547d585fd0bee3cec7d8940f088203e477b4069805601540348fa90a063ebc7d684df000e00048b788370aaa17f42fb8f3b1f62066c0e44069a4063eb426f80070002100c7d392cd007a57bc29d88030f523eac73587f700d1049e282850b1f6248bc77b405580563eb426f84f71f4e049c2188007007a57bc3d487f700aa16c2093c4f71f4e00ac7d684df000e10247d4839902de00f409395ee82df) (ReplayFast.packedGroup 6 0x27c7d981870bf606f40b6808d1e4a006caf7925b02de05943d3904b0ae221f436185c4802b026c7d680411e7600ac7d3801500263ac405c802f0a06146c28e8fa91dee119c8ff904324b100be05c80411e76004c758802f1f5214ec9de857108a900be04d8fad08ce00ac7d38399017216a40208f3b01aa004c7588045082a001caf7925b0f4e20f43ef8eb50e9200bc2fa83691e4a01ac075818102da043c0ab91b90f26401426382e10c5a2312017c00701363eb40158fa72bde1eb43f884670172010479d80d500ee004c7588001012a030413f80c71e4a163422085f3005e007c1d986eb0f1e1bfc04740c780d606040b685848173010479d809b1f5a03540098eb1000e3ec40c385fb02f2027e0158fa7000e1fbc3d595ee8137104400a4041802a1044020409180ee196a020c0151f5a16c4003802b1f4e57bc3d8885d0f4e20f43d580d1013602447328015000225540208ef7290e00fc0cb801b1e4a01ac04f818d03163ec47d28483083a0ddc9a9409f88ce01dc00090e104fe03042428fb306aa1b1c1438f9712a23e6c218933e8083119c00a809b0082001c0158fa72bde1e9c3e887ab01a20004a0a8fb10c1e0da420e8f2504fe01ac0c490e08083004c75880e701d2010204dc02b1f4e001c04d87a72bdd026e281802b1f4e005441e87d11d6a3ea428d81591f610246048807900563e9c00a8007018a026c28d8fb102b241040d9409b8a0600ac7d3801500263ac40038fa919ae1e9c41e87d123fe027c5a896750da50246015812900563e9c00a80131d62001c01f8ef701d20afc7d8809b01723ea45a880908173101400a409b802a00fc77b82bf1f62004c75880e900563e9c0038fad0b62119c048d4150a1e1f6c42391fe807f03dca43402b881e005600a8fb1007e39947d784150056026c0678fad1f36110c20382dd1f5214140098eb1000e39045db8fa709c6047c4b34015802a00fc732807f889611241914015807e3994000809100263ac405c8fa7008a120c03f8f2501d601ac01f8e65000e000412780c7003e01242178f570ae223d479d841d04fe09047cb81d7047220343d580152bde0e642568fac818f00fc7328001011902e601f8e650002370c9ae959d258901fe01f8e6500ee000403f8fb1090616340d080c12912059c016801b01fa0234045897d089608fc48b8299272a462a03fc07f1f5a105404dc0d1005501fe01f8e651b86110c03f8587258a517a03fc03f11de399201fcfaf00263ac4003803f00fe3cec0638177019600347d8847901363c942c6843f1f4e138c4868ef701d23fac3b385f50862511c1b487532005026e03f8f3b01963ec40098eb102ee00347d780eb0302044c0d2809b0f9e23dc0698fa70fda10fc3f0916c81371fbc04d407f9f5e01dc0098eb1000e031473c807f1e4a05cc4458127001a02e47d3407f800e3ebc0808fa91cf21eb441b87a90fee1e9c41e841500fe3ec40098eb10b1a037421f90331f4e140c271839923fe51842ab83c308ea108a080c41500fe3ec40cd8001083a120c03b801307560444792858d201605940b3801b01fa09241ae810082230eac0098eb102e6087a06ec0131d6205f400640cb882a01fe062802b9f5e3eac03b80131d6200e4003800100fe3eb42fb846900c234a43d387ad0f6220f43e88849106e21744b884971dee10c408880dd1f4e138c4b385551f52140c29d8e810ae24b0432c866f01963ecc060827f13b616fc01589a91125044643e883d08d217dc7d58007090212147d48fb30a0a40dc32f86c322ee156436387610b820e7c86f857a81bb3ebc03f8fad0bee11a400380131d6200e403087b110ba125c21893cd0ae23ebc7d680131d62001c01c80610f4e21f441e85f708d234a42018fa90a0a45dc1f885c30b820e840c988e28197004c7588197033a115479d407f881a3ebc0098eb10072001c7d380610f4e20f44b384ac80db3d2c030401187fe3ea2006c00d1f3600440368051000e1954467824f04aa06aa006c111049e0044036805100263ac403f80eb1e4a01cc0748ef701ce00347d680cb007e001c00081e31cf210c421a87ab1f560e944af844103c23ec47cb8469028e3cec06e82d91f663e940c9835480db00340368111800e233a03fc0131d6200fc00380111cf21ea4852811109be233c12781e3086200340368051139e193c03f8f9b04aa447c7cb407f8d5e0004b47406d849e01e400081551a26095a008cfad1f4e001c90f400d9f5a032c0098eb1007e001c0bf8faf00da3e9c27191e3001a1edc008829e80db1bd47d680131d6200fc03f8fab086a1194036407f82fe3ebc37a8fad00263ac401f800700fe3ec42fb84691a5101fe0bf8faf1f5a07b479d85fd00fd07b60f683a3043f01dc0098eb1007e001c73c81e3086214ec2208571024e3c920f6c17f1f5e1bd47d680cb00263ac401f8079000e3ea4233806d086210d47d58077074a07b479d821f08823f447928571024e335a10fcfad1f52119c7d786f5000e3ec42fb8d2883db119c0098eb1007e01b421a8fab0862032c00385fd1e0e21643f881bd1c66061c79284411f6107a6233843900d905fe7d68007243e10620acc0131d62001c281852126da3bda0aacf57000e3e6c7b39632828f004c75881770bf601fa093c0131d6205cc07587a70f521f7c3da812702ad))) (q (ReplayFast.packedGroup 6 0x1ee03d8c4900e230ec2a193ed1196218451b936715cd01ee04a8c6d2aa601c461d935b18ce01ec62f80711876025463686251196225c3178c2d0b4612a443c88610ac6492c62a91fb09860edc3588457082a15d42d48618812b01ec62f807118760fec2b18a370aa21d94465886122b2026a03dc07b29ca319c0388c3b09ca30b4636955311a62244465887910c2153404a8c750446026e51b8517267102560388c3b012a0edc08694c2812b01c461d854d0bea3454603407ba9ca01c461d854d18ce13943b28c2d00f60edc469889100e230ec2a686b1283218d463a808f1a2a3152047c4c321ed01ee0388c3b0a9a33b4633407180e22edc0f9808f18ce55b4a728c6d00f63ca2047cacf011e025462a408f811e1a24636955311a62244465887915ce317c0b8863100e22edc726809f013631d204fc08f15ce317c2d68a2c813746fc5b840958d7a2682047c0950bb6023c55380950a7e1684508408f811e49bc2ed8094811f31b404a8c67274e0edc0474095a5aa319c04a8c550136307404f8c751d2a340a04fc09518aa133404f86230c4a31b43ac91b705ca590204fd08f2a79026e0db8f28812b168439d809b18ea027c633907d014e2ff404a40a79196225c1728bb1058a312204fc5a10e76243c567409ba9ca01c42d0873b01364a4c633409b976e07cc3b288cb112e50649718c6c812b4b145de408f8aba176a046c56903a20b2a03fc74300b22304247841507b501c62d2873b205e2b3a037c0472a3501b61b88a3c80d7153c32040558e8222243324053805201d400c8077041e1acc3544045808a49b46544045ac3e2f6c1af966c8083016c09b80fb09f900fe233902a80572d840fb8bb2804f287451981f5141500562d18bb68027173c0ed82a70f190046013802d1e29001e56c833d15dd000600087d900563ebc0098eb10072000400a8fab000e138c09580f8801b010441a4001807e3ea400a8fab00263ac400380011f5a00e4068806c8003003479d80530c2e00446e18045001a3cec0298611000200440cb81c7273e004c30b94070c2a3ac4a7d92ab2cae1d6c479903d14ee0d3c1b184a72022404c15b4053801a3cec0798010807f003479d8011032e00040e4803f0a0600446e1804589da004ca2d8faf001a3cec0cb80151d62001c00081c71d2e552483f8f252d5229dc52b8cdd02a2248a01fc503001a3cec0088197002a3eac0098eb1000e0004a43803f01f646b40e48f251f6216642b989ef0ad21232008cfa9001a3cec0008ef70022143c2858fb1235a3eba008c011002a3eac7d48943002a3eac1ce846d2da220fa020c8331d9500460098eb11dee00547d58fa908da001c0088fad00823e9c022850b0e51011602291ff1086211c82087b122d259d2020cef700223eb47d480411cca00547d580070816029c7d74041802239047d64011886200547d5800d1e7610d42198e651c723e9a006c04100223eb42fd80151f56001c00680551f4d00361578011001a39940208fad0bf6035400a8fab00020e740298fa7081e3ebc282917721b6215c03f4053802a3eac02080111f5a17ec0038054802301040c380151f56004c758800700223e9c022805300d610147d480cd00c21eac660406b9f5e00547d5806f00223e9c020846f030e01ac029c0530082101c7d485050e51014e04b80131d6200447d38045002a3eac020846f000e01843d387ad107a20dc8ff8fa9080a3ebc2fc93068023014c0388f2500e600440ce80151f560104237818700263ac400380010072033403087a70f5a20f4419815b0fe209fc0de80c108f63ea41ce89430b56107a008c04100263ac40038ef70072033403087a71ed60042038c041002a3eac0098eb10ae623d2029c0131d6205dc7208e64808300547d5804108da11947d48fad00a60ffc7d340539f6200ac00a8fab008211947d684711f663ebc0098eb100724cd43d487f70f4e202400084e307360efc2188437082e399447a80711e4a06847e980a11f2e3e6c97995451ead01060478fb300823e940c2802b1f5e3ec400a8fab00de004c75880010072033499a808d0f521eb4142828b0f6a1fc47cd8fd300a602540d08e650bfa3c941328fad02da222c8c68fa680a706140098eb1000e05dc0069265016e06ec1278f9b06fa014a047c0411f4a0a4c0c2802b1f5e00547d5806f00263ac401c80cd011b42fc99a407f841649d2035c0cd217e03d2020c02b1f5e3ec400a8fab00263ac400081a7008211f44948f9700d63e9c02284e30736033407a87a70f521eac41987f7077e10dc7328071122e3ecc1aa948d0302060c2b88f251dee46c40b5406b819a004c75880391f62069c000804108fa24a47cb802b1f5e4cd43d487b51c8239940bb807d1a5a093c7cd8299225501060158faf1f6200547d580131d62001c0008fad001a03542fe8e6500e2245c7d9803900aa4cd46948fa70f4e1ec437b804b101221747cd820b011e4cfc16e824f1f2e3d5c0eb924e805f23749218812801b004c7588177001900ae20784111f4e00547d5802f1f520e74236800700563eb2017c0151f56001c2008fa7073610147d68465005710ccaf787a71066106a00ac0151cca010479d80131d6205dc04d800c802b01fc0208f3b00563e9c0098eb1000e000404d8fad01aa005405e84630902120c2428fa91f62) (q (ReplayFast.packedGroup 6 0x3934265804d20761a248df8115026603d206cc6310492036400e8205009a43b41039473273e16a439c81570a2a5474172843a82af1a440f987390d12597c0ab951d05ca0cfc17282df13661d9446588d3103a224412a80d3020218040d48ec105ee39ca12ac33d05e62f140858178840f081400e87390d221a2419089f70eaa59145ae965f0f21036634882550062424406c868921990366348825504920fdc1da84d50b1200c43aa80d90f1a09241fb83b5212213542c4868f0d221d54103878b2c6e1a7c209899101424dfa103c51d2c610366a39869f040e45cc9cf873913161af413c839301b217b212ac7392cb21d544ab80330e6a077cb22831d0a4e4e7a124c6550d220f4412489c310ed09261ec83c912ae095411183c907a21d5439c86890c961944124873484ab0dc439c864b2cb20f241b38691226a0f444e18c1e8493347c76b8156847f01442094239a2320e52112cd590ee9087e65f9246841f077c898420b9f7a08bc7eb418d8a062cac2d7818c83f70d2c57a41f78e6e1d2c77a41f58d1a48a20f6c1f907760bcc40f8821113617c20d5c33d192900ae0d5802b188906ae0fc81aa83d32e8c35141e386ae14d20edc34b1565075e069834b13e907462d7854129d61b0c7e288df0926225c28882f125c506f62a48ac6837724747a841b3ad4e261a0d5c1f517c106763aa95b906e256dca9981a113e21e2a0c6c5ab166d062614d8e88830f3d4c77141818f2a12bc834417f83f2265a010c63100424074886860682fb0ae483d417981a60d2c4f2417382e6034a0bbca13131d05ce0fc816e82e31aec084810b155505be069833d14020d0c0db8a02813f52d404f4011803600420b6c1090c3d059e359901682cb0f541f04161a6e232120afc9ab1dc1056e0388c7280171b9c005415988be4afa0abc73320ad05562ae8b1c828f0bd4993412b8686495a021c04303d104a65be81b71225049e01d91790455047ea37816482270c7c8454111866a19d2080c101021f28c460b4101836e2bda07ec6b31341027e04f87e881f33afc3b58ece81ef1694b1b407f8d864c92009c07f2d2a23ec81c8755002623f207ac321213103ce062930f21e503a65108bbf02162f7a03fc8f10b9e54cc81c807f0b36071c47380df01b21a7c8d18abe80ff173c9cf406d80da15ac05c406d81d206dc036807f23ad03a603f806d222d01fe03f868f13e5028e1a18a5880ff028c03f951121962bb203fc0a300fe14fc3b288d31122232c43c85690abe1ddc07491a10842105454488db069e03cc47680f5200e2954b4989ee81eb27b41a68a1881e703cc5218a5306a229ea079c8c9201e232c43c9007148a24d452a40e981461ab429f87651192403c5db81f3147a0b944bd873f12fa091c1a7894b203d028e356807f0a7e1d94464900f036e22c405189e1059a209445f8a45068227ba051ca4d01130d044fd406d80da01fe2b480d3067a291c0db958480db15ac29f806d00fe022405180e90d5e18c418480d3158219f41908e5a81d31d94465889701a60cf44f992e314920d0c0db8a5a8147022403f80d300da14fc3b288cb11a21e8405180a713e5028e19e889725c60d240518a48811314fc3b281f3014e27cc0f980d303f201fc4ff80d3069223443d081b706860222051ca1f28720dcc154907b14c9022650a943906e60aa483d8a4e80ff01b4044853f15424e94465889700fe2a7c312961b01a501fe29f808900da2a849d2855f150e1bd42b48a0f01a601fc534844528d60d2c62e407f884201fc547406d8a7e028c3a1875f11a21e8431a80890dea15a4069806d0692288c19e8a4d0dfe1b0437c8b53088901b6381941900d9028e044855f150e034c1a494191432077451e40898e7e14fc3af88c9201e16cc4698891119621e43bb80f50ad2157c044890914c210843588a8914f61e9446d94eb0c02416436086cb15020e0406a8b1b24be294c0518415036e1fc49518a4302a24282044c53f0e7e1d7c464900f0eee03d437a95f901121ddc2108a650c6a1ddc0798759149e46dc19d82e5147d022629f873f0ebe232480795bb0d961b04afc88cb10f21ddc07a80f701d2022454540f7ab761b2c0748a6281134f6431a85a5288a1ac43ac8cff044a33ac2088d1701124cca07ac5690abe14fc249873f0ebe416446588d111a616a454485af10a21e844488e49121241ec7428415070a10f40bd89dc81e706dc2b4837d01ea03cc88b40f5836e5022079c53f0ad2157c188876511a6224446588512902124c2d48a891c92105421e876511a62244742817b18b903ae2b3907e81d3151c02c910f0b56131c248849515a6326206ec1f3176d034e999934b24ba0d7c51340cb87aa16849568569009a0272063d533273e2bb205cc9f9069628e205bd2b322ba1c42042d53b13c501ee03d808481372f045d38bf503ea31aa013c1fb004d021635b859f0852324449f879b0f7e485c353816102be1cbc36f865b09421644042849e80f710a435b859f0eea1adc03d84ab281501ee255872524ee01ec196859f0d6e427c06d80d9218501ee2cf86b513720c02038cf2900f631540388c3b15ce02dc63a873f013502de50981b717a5029e82889c28137532c51b407b92fe01ec04d89c31e522b3c04fc6310436080c1029655085a00ca04dc59f253201ea04ac59f2369) (ReplayFast.packedGroup 6 0x2bdc9d2810b06a61d54176435381a62b640848c228447004c3ae822306710d4604a87390ca61dd204ac739012a270a126c24d005a400219ac3350bb2270a19ad5990b3a58dc32a90e522f906360c68b2b0cae2cca158c34b189d094e38382b084570d2c58040d781ae32d41a18c4681af311c19e81b719290226172807f869e25f202ac6c30eee1894044805529fa01fcab6901111a208ac45087a10ffe4fccade846701ae0b72102c9df17f5070e55f867d087506ae2dc95bf04a64012008c1ab0ec21d0c00880890e82311ca0c81c28357022400887610e860d240d5941906860cf410241ab8692022400887610e821d0c5f18a13035508165e68a1318f1070e60995e10676284c5ff40898eca44040088a79220200443b28d07002244043b08743189a0d248e28be680231d843a091010022014c044928d17ee00440448e45251a014c2659101168a04cc39d8637179502260088053220202241a880890022014c3b291010aa6091451140898112004402980a5240623fa044c01100a62afa008c7650022294404485d5018d047e10283df1385022688080110eca02242a895108113440461f9101195a004600887650eba28ac1a5875080231d943b087412202179c67b868922021d843a085e70eca33dc67c808d07f6022429f81b7164e046481e833502a2082404d8d5100223a0a044d1010ec21d042f3876519ee33e408f901b168a53dcaa48088823f179c88087650ec21d0467b8cf9020a047cb488088823f44043b287610e8233dc34481050386047c044c33501121544b264351848a2fba19acc8d0aa205e2197c2bf284902ce0599210865b02cc7a0402f816600ba195c0b3104d0ca6059896e824702cc091432781661f1a191c0b324850c4e05991da83cf02cc0f3431181664c7a187c0b315c10c2605990c0860f02cc8cb42f78166451a178c0b328390b760599348858b02cc8a842bf81661e5a156c0b30f9108ee059889283f702cc87041ed8166426a0eec2ad1bfd0676245878704750446a5e822881973c0c76c409d877607e40f6871b0e3a191ca8189d8811b0afc04680cb11620272065c09d022231544e2834901962fa2088cc55067a326a04ec09d2a2e544a04ed0cb19763152046c2bf013a0444a71808c82230674046811103f507360858762833b1bd41b095d50195047e08f954882230cf404640cb86c20774088409d857e02741a4808c813b0afc04e8bcf0119027615f808d036e0cf41a48bc6811b06741628c570196034c4b982dd0cce168c3b081cd119631044308adf26ce30cc1e7910b0ad2023404e42dd82024e7c2d48d0115bd032e62b8c2701a6032c08085530eca234446987a111221d5401240cb98ae0b74069810503e625cc94685a10ad231041b5854b18a61b540658c5085bb0b7406942ed91a6224446887a113090b766198c2718ae2d8c2a88c570eca234c44888d10f4225cc3aa9473004a1b0408085c725fa2dac5da419d833a0b741738c1485bb0df4ac38a132a3106761a1819d0ada0b72173d07f0ace0b620cec19d0ace0b7683f8b08833b067416cc367063e1a34165419d867a067463d42cb8e961e3466590c705d90b1660a834715bd0afe62c8cbd067a06dc64e42b18d3e1162157d3110e7638d2156c2ef1ab10aae34a865508250a7e447929b0d290a3623e8b82851735940a18d4c84e3052c0c341e3a4fe24620b5c389039502ce0b580b304e105ae1a18270802305ac00881e28043091c0bb802084e309c40db896284ff56e42c0953284e324ac1a5896884d7042c0224269834e38f2133c6f7025109960b8816e84bf19c4b2f4259a6e202c212ad28104aa401a12bc343184909560a7841510d50916122824f049306dc21d4245849e2afa119cd631aae1bdc6b440b3868e247a058c07500ee02c40599206840f044c10641b38d720b3484a89008353449c13e415588ca126a089c0310d6618f41228112822b1ae41668eea8153565c106406f8ee608346674053815201bc174811500a502a6901806f05ca02a42b080d9a0fe2bb2054c06f05ca014c02680a880a7014c20190ec80a7014c06c805121d9044e352903f0d51036602984cb07ba01bc1728bb712a61d6c26585611f96422a054cbb712a5014e03782e705d21acc0298ccf015200ca029c06f05ce1cc439d8053217202a61e390ec80a752d4029406f80de4e8c318863d0abe4ac4a68806f0abe4ac426586b30eb61cec66780d907ae08ca037c0a900dd03d608080d3163206c456b40a9822603d43ad93a30c622a9c35984cb0e7602a46678233008e392c34a40f5a74618c431e8aa70d661d6c09980f500de06a43ad836702a901be9d1863b0eb601bc57641a9863a4c8c8ec406f8d66132c39d96872552091c078806f1c6a09ea0abc03b10590366207875b0266036207ac1330eb6417406cc4031331029605280d912d65a9c4b283430365029606c80b3016202bc05294730d121a3c34c40d98492182406c837106ce092407a8633178503d612480d903521ce431882070d5e1a241bb935923de055c1bc837106ce1a443aa83211a3203d43c3876d0eea3efc2d38b93223906a639c8631040e0de41bb8371060e47cc28c83f30a5225240d440f586ce1d5494780f4840f1d5426985df23e614f20d4c01f040a0934911415781b20d9c34887550e72))))) (q (q (q (ReplayFast.packedGroup 6 0xc841c390cf1755022e39d8119004e1cdc04c808b0ade0ce46d081451ac9026639087270e6e3b6c88d832081171dc439d811901421884204861d16ca009c39c87370ede0694b8d8099005a006c930832101160a6c24593ab1316036c1fa810514ee02ca045c73b02321ce439187210e6e1dbc3438695059e0b4404583f501c502863b887390e461c8439b870f0822186c73981a5014252a204ccd970ee21dbc13f814500b6089202ec0bd01761c84393838d07165d3c18b403f9b1e1cec0a281191aa1009e013805d0cb2140c39087270e760a4414c8133007e0c541c680990a4214742078411051e033409a821d007637246e88dc71b9a4c5c239925b20ca051469d960d1aa50a3e6c88d9d1b32368c6cf8d9b051e064c23980d128c209be42382ac826b026439c80270e4e0a44390803f062a1cdc02e82990a421044207851d071a04cc09a86590a060aa4392826f26de438c64b82092d220abc16f824f08c6495479382d70592354c0a282aa85af38247028e0721d23502164c0cd051e0cb40fd87a721b6335c1f881451abd09be6d38dbb1b6636bc6d88db708e60a3c16494608133009c39382910e4200fc18a838d053204cc09a805d0cb2140c3b887230e6e1cec3b7872505ae2c4ca82829b0f8a0b7c13782ef0132363c6a8814b2c1a320405c82ed82b2041204cc2ef0e76026408c8d5281330754116821d0132033486c8d9c84df36846e78e0b1b720334147826e85bf1ce49b7898b04110b5e1fd805c8593211c183403f804e0e1c01f85030e7604640ee403f804e0e1c14c851d1c0214846fc838b1b2e0334148800100ba19642078411043a37dc6fe8dad0bf6438c01f8d3e85330a44013805d0e421c9c18c838729890a46013805d0cb2140c39387250ce219dc14882990eae0b2413f838705ae36746d28d6b1b320a4c0c7840f0822366c6cf80d106550b5e066813f1af2360c6ba847505260614bb181fa85a71ce439d8145027e353472e8d6c84ff09fc6b942998616009c17f839101be017433b8df90ce2380c6fa8135052e0df432c85030d1640dc16b8843105634845568e008523084c154873705320bfc069816f055607e4148429984260aa439b8299055702e40b7910700210a66393802705920a6415542c9871a0e2c95a42ab80ba19dc33880270cb2140c6cb8d9d1b4a35ac1c38d99031e248214cc05d0cee19c40138503019a0a646b98d791b060e1c23a8d75030a0a4c3e14299819a00ec2818183025b51940964223a15e39fa013c7210e4e1cdc0138299052e5912013c2ab059e5534833873904121dc439b83212a1a365c53a8223004d0aae78f805d157e539c475824f0cb2140c39b873b07f60c84b6d8d971bfa37e423390e92dea0fc46fb8d73107e04cc3da8c8124ca5b2202ec7390e6e017434a429f8ee257142eb42918ee21ce439d876f163e0464112427f827e365a137c1d5045a48ac92040e391fe17241e58a772b0502ce1e58d5080bb017439b82cf0ee21ce4104950d0642009c53a80b301be038c6cb8223827e052c0dc8d731bfe286c28e861c81671c8c3b7967f05a5017639182d100ba26ac2f2405d8e6e1ce416782090592088c37a82a90e421c9c02e80b90796369c6d69351070e363c18e8daf02960a3c6dc851d1b760c3c5a5405d859e088c39c820905921bd415488ff086201746d38b4b1b5a1c240689351070e36f46c78daf052202ca02ec2cf0e721cec04d805d04de1384ab4426f844609fc00089fd04dd09fe1678739004e154416482230e421c9c9a88387063a04d41378d911b9e1c3c28e85631b9a334c6e8426f859e1ce4013855111fe0df4116826f2966424c0c9828f28a62004122882b12222d0a137c22d00760a449fa88052176211c3d385030ee21dbc38789bf12064d34b8583f91c3101761678739004e1cec5c485510e7e23fc21882c904461bd4390872704de4d441c3831d026a09fc02e822d0e1e1c246e28d911ba6373414980b3830a02ca13fc739059e23fc4a68b6712061e8c2ee8b9684df1ce43908727062a0c640008dff069e148411690111bf219845d04223a6c61c8c3b796d6840b0bfc6b540b182123dba010c0b100410326064825d057905d665580af19e626bc46c4131800e2bb207ec007157d03de8319021282d02be003806d80da2afa052c07500ee485a04ac2eb224901be102834318ed01b65098aec804b333466840078492189c00394b516d5001e1248367124a01bc31382492c6e025400380530b4d001e1248627283201bc4e1801111a6224446887a1273e16a41b387550d1e02543ae8c0b202a4c341c9826323e214ec155853f0ade01b457b8f29210e0094003406fa73e0d9c3aa862704921ce404a80f700de1a246059015245a02bc1c98f7b20a2098c0988b4f223901be0528626805351bc082401980520064037938304de4dd204ac8b10eba0a7ca39836704924e7c2f185e10bbe0254009875d176e325c9b7898b0726078c07e96df0ade05d42094095866a02540f980130e724a6c1a8822305da1a3c008875504fe4e7c46588d30b5215f4326881d11221cd457b8bab05be17fc68082f31e52124c56c42ed866a0bb4347810c86a71d544b642ed866a088c94d801305da285c9998c43069a0d242918ad92bfa05c2176c33504464a6c39c80130afe027c45e8bab2942) (ReplayFast.packedGroup 6 0x381c6bc8439031e0c22021c671049e01e432c80650e72020405080431c2e00f44aa883f108e1ed43d89247051e352c1078dbc8087119c0058065173a01e432c87710e721cdc3b786f702b604a4118805d1b5a37dc107808b24b634fc021822480bb093c37b84670e720be417f805d1ada35dc107808b24b634dc6a68043820e010a02ec28708ce1ce40668daf00ba381410792451a81033637b828708ce5bcc19340a180162e747158e11050e0cac6fe82f905fe38240c78d7c8103002c3b7807504fa58ec0408db71c4200ec91b828e810302046de8e2500760a3c8bd915281030a1c37b8129046236d46d6879d05f20bfc6d7818f1ad901e632c8065001637b433b867101a237a46f980791a7a378c17c82ff1bca35c4149818f06561e740508de680f3002c6f680d1019a36ac01d87710e721cdc3b7807904fa2afc1e58105086211842078def04c202049b487b70a9603b2066c00b0e721cdc03a9191041e08246f380351a7a093c10f40a1ac7637aa03ac0512321019620887230ede089c05087390e6e01946dc840704261a52032c1850142002c11c8407081a026403a80cd04a204d43d380651b56458c6d3406580160a3c6e0822d00c904d6005883d2176066409a82312c9e08446df4199801636ac6d38da9045e435a066c00b05221e9c41e90bb019a36ac6d98da704fe033c11791dd054e36f2066c00b019a04d66f48dc11bce0e641168204819b08c4b2782231b8e0e6478b946112ce0fb46e585031ba211d403b81351ba501d605081850472101c2068099033201d417c825105221e9c41e8d97019a052c6fc8df724b651844b384750a06380409a8e028523002c99a8d95051e363a128c0e112710666151840d00161dbc13b82510f4e078c99a800b0ee21ce439b876f051e36540cc891b07960bb455f428f84621432128c00b0ede09dc151840d107a09fc1288dd91bb651844b383991e2e140c6ef83ed1bba069c23a807711fa06746f0427f9b6636c41cc8f1728c2259c1f68db50a0636ec23a8077123204d46de4251907a002c1288de91bce5184285830b1ae1094611880cf0502094403187af10320af41be8abe8473196406d422788f211fc3514223801637a4b278dc8830b104406d86590142002c20381851b5636cc6dc840d013236c41cc81e30f4e20f485d8f1707da36d423a8dbd0ce2369c11790d70d3e36a20f1c00b1b56033c8b180611b4e050c6d682ff1ad907060c9847304de259a0c2c40701b61964005803b030a37a47038231019e0a1403187a70f5e42ec40c964f1b9219c470f82110382376c70e8075053a24641c98d9d226e2afa0c2c40d0076036c20382130cb2002c0c28e051bce0a1411880cf00c61e9c41e90bb03c63854b278dc70ce2385c23a903706460c943088d9a83c7064c0f1418580761964005839904463794113822d1bc637043388df308ea0fb442387b1266a365411c8185016a355c53582ef0c2214146f842398526002c195818f05fe35c2113c03b0cb2002c03287a7107a42ec1f6820508ea37043388df280cb002c031933500ca06146ca8149016a355a111c3990076196424787210e6e1cec11880cf0252018c3d3883d2176259c78b83ed07de11d42858509064a12dc82f8205044619c43c58b731751088e00587230e421a1c6e28dcb1ba235bc03b8611034a1bbc1c98d9107062dfa109c659001637bc70d840d007608c40678e1300c60e643d3883d21760fb423a8e2f0ce2373c102c1d527bd078e23982f6838f0bbc6ab41c1832611dc17b41858016033c0628d3c81b71ce439b86948143036c05041358ee20a9c0d38cd90339028620380a08167462c10440a18166002c39c87230e421c9c39b873b0e4a10449b7946f0d2a19640508121231e0c849888135030a08e41c986870cd60d8c1b2819d21e24aca0c2c7210e4e0e241138918826b0484a74813505163cfc6b3413582763cfcb708e2c81431ce439d8e5d0e6e1ce405986950cb204d46ae8d4d007a002c6ab82ff0142354a09ac7370e7202cc34a946f26de10440058725064204d417d8393032e04dcaac861103c504d66bf814901c706dc5d540df8e721cec72e40b3816637dc06dc05100161ce439d876f0412325c93083e3089e06a2059c00b0e721c8c39087371bc600f434a8407082219646fc8dff01660004343822f22c630243d3846d217637ec86b869f1bad02ce0058de3019e1dc43b782a50116380c11284750292496a050c22f05065ca48b14099807a00ec6d8400b92b2002a045c04d2321017692d8e04805318e498240278e721cdc39d81bf13020c940fc86391a19002e01387710e721c8439387370e761dbc04580df0232026402e838d0716089418a831714ee0a5c8b58137005a00a400582288133037c11181c681171cec08c82a90e721cdc04582130132034c0b780a1163e07e415540a181a61cdc10982a90ee21dbc6a782252d920bfc1be82ab1a9a00ec1a58fce81331cec08c87710ede02646a78225027e0bfc6a64099827605141028d9681171cec08c87710e6e1dbc04580b901a602642fa8b650142353c1128d5d019a00f403083210f5a0df41c387f1038206146ad40a18e7602bc15487710e461c8481e80110692234450b87a1059e043499287010d820adc2478cff0c41026639d8737004e1c842b783391bfe)) (q (ReplayFast.packedGroup 6 0x1c9429e80750086002c3b787110e7200ac0f98209010201fc39b8b31189501fe36087390e4e02bc0508c451a1e0cf4849807f19250286ab686d901ad020600580430ede1c4439c802b192e02cc104824f054a01d436086f50e6e1cec0408e291be238746e8828308ce08bc4c6881b0d16032432e80a117922e3a064c7390e7602bc3a1875f1196225ca598b91133e2e9a040c1910a1e0202059c48923bd020602186f5001638646f48dc9010211a4141822f03d900ae03a804300161dbc38886c10e721cdc01580b300f219c49b196ad04ee03241e580af01361e9428782311bd103266dd850f1b6502ce00587370e761a2c05080b3171e17243128bc9170a260c39b868b0b92002c39c876f0e221dc45d480c91c5a36ec20783cb225a1a7c13b40c98e921cec39b8b8f09822db4005876f0e221b0428785b911862e64170807b16ed02ce005876f0e221b0434580a10e7602bc688875f11a222840598b8d172218943d2850f0cc502ce005873b0d161dbc3888771176e26fc059861d023205bc0b88bbb2d9102ce00580af1a221d7c46588610ede1c4436087710e6e09145a6905504ee0edc34f912c81431ce439b873b174a2e2c5b38d090ebe232c4eb816e8057010c345802b03b62d82015c00b008601d43b7871100f24d8cb5682770116103c0158db71b7636ac6d48db31b622e740c884692152436c75a402b8e7200aa045c00b032901d629f87210e4a01d409085370e761dc430c8737067102060058b9c80eb002c0408b9d00e902063b8853f0c32010c005876f0e221ce46be8e290102358c17785030a0a3864345848907fa29ac64b8db6810303bc39d8c8100161dc439c87370e761dbc988960d1bfa36dcb13827d064204141e540758116020442b87ab0ffe1dc429f861900161c8439b873b0e4a0ce428185370a660bbc03a8de303ba57fc0779311007a0a3c6d6407580161cdc19082ff05f60e4c03a80df1aae1f9c6a9407580861bd403c807509ad022e00587710a7e186439b873b1be2360419c8e010a060bbc17f81331ace374498881271b7502062fb846922ca010a03ac099007200dc01d840f1aa202d469c4065848a07b2021c04300ca002c06d86590102022c03a8dd51b822e7486b90bb0f4e002c39c873b2482018c6d58035007251bc08d8d5680eb022c04080db0cb2010c032800b0e721dbc03a820928de093c8c5801d03a62e740598dcd0506590c3ff90bb102a1e9c15e837d014102ce0058b9d0ede1ce4104918b03a60074127946f0252196439d80b306fa032403180390236354c119898d0cde357a064c7a70f5e42ec40c9643057a0a046df40b38e6e1dbc00587390412462c0e9801d28de196405087a72176590c190800081431cec031803902365b22045c08101b6010c032807901161dbc00587390412462c0e9801d04f251bc32c87370e762e741178dcd000236fc0508e5d0642354c0a481450276373c6c88d6f081e10241c491291b8e37246e28dd108ce25540c991c081430a0412786590142371cb6795ee81431cec201963b1b92372c8a9811d108e02cc6a9408b81021dbc0058739008601e4104918b003a09e4a3780db0cb2019439d8ded1baa37045ce80a11bce53bc207963b1bde37ac0459153023a211c6ab80b38f625942050c659001600f40508de912aa3d8c42240a18cb2002c2048def011601843d390bb2775022e00587390e76052472e8d568103019400587390e6e020410481e12242093c930803500a201340458ded1a7a379c6ab8b9d248e10e45ee93691bd205242048dee8117022c04081e124c2013402880350e720824127912101b6010c032800b0e6e39a41178dcd1a76371c6a9924708721ef45ee936910ba37240a4915b0cde1024717408b8102448403281e124c2014402680350e72082412780db0086002c094808b1cd202846e68d470506018c07987af10325032050c6590dee02846e38e17131a19bc70640a18cb208843d387a9107a1ed44aa92471a9619bc6a1408b801637b469e8de7033e0882040c00b00ea36ac0218dc100ca2e7406d8659043901d606d804300f204a4040865900ca002c3b78b9d0116373437b8dd300ea19bc13e8dc924821e9c41e915312aa372cb1d8dc68117036c02180790252020401d865922f2593a040c659008601946d38db7131a1bdc6d9866f1b7901e603c8231045e369a03cc00b1b5608b46e0407581b6196403a804300ca002c09480791b5637045ce821c80f3196437b80791b4e36f44c6866f1b6501e639c8737079602bc04d901129660a14234819300760c4203ac04300ca002c6e68ded1b6e2e741178efb2c9d010e39c873700861a5202ec00b0e721dbc0ef80b2808719dc021807900ca017433887370e722afc1be82090cb2103c03a80810dee36f4717823100760f2c0458e1f0a864c5a045c73b09c22d7a040c7210e4a04a41188dad1b72020417f853881031cdc39d8aa280eb38ac70c8db7050e08c401d828f0f4e1ebc41e88191e2e0324710963b1a8d017639c867700862afc1be820900f21964032867100ba028470c405d8132002c0328b9d0cb2017470f8e171b7a25548bd828e80bb1cdc14386f702b604a41188db31b622554422881906920b02021c07900ca1ce40218e190ce2387c37b8129046237e46d98075041e0be417f8e0d1a86) (q (ReplayFast.packedGroup 6 0x5bc014803e80f7010c391876f0e0e1a8a032c04300ea012c01281a100561bd400587390e424484104892f049e00d4026807b08fa12e425a8707082234743c596830a06019476f8dcf05de354a03dc73928de08248908003004a010c00587710e461dbc392871108263f4c072860f1306086c0b491ca809701d420687710e721cec3b7807f0086002c3b7840d0e221b040158079000600942d486f5009637a46e48db3050600ec4ea824f0051012e0058043081a260c01281a100ea1dbc3888fd30542122c5ce840f0ee21c8c392809b1236012c3108cdf1eba01ec126409b805601e4012808b01420e7404d40a1806e00ec69c409b88da018c41487a70a0620cc2588571083d022e015807900861bd40058deb1b9636d46a28283007609744ea404b8016010c2068983004a068403a876f0e223f4c207802b00f21dc439c873b009638dc1f18621072e471c8e585030ae2022c71081571b69022e2369175128501fe64b912108ba5b7a03ac7230ede1aa2032c00b038e37ba02ec00305f637e2015c0430e461dbc015868b2d9500ae0158707008500ae00180250b52010c37a800b0e721cec3b787110d160a94360965f26c609dc00e803103a600a46db8dab1b664d146d48dad08ce0a0417f82f91ada36bc0c790a9058a436c3d5843107c602646d896bf1d6a0e6409140298e721cdc1e580af00e9000e2038002804f1e1c15382688007010c37a84090806000c7098e27007a009c6dc808b046a01fc7114027801637bc021868b0dea1ce43b782091ce2093c76f8dce800700a428184030e721cec1778003007a026472e8d5c800700a428182ef0016010c20184090d162e743b780270e721cec01587a70fa2000c104946f1ce2093c032931100861bd4005828b1aae358c7b68d528007000c02e807f8086002c3b787110d8200942d487390e6e1b6c34f8277079601d6a59809a80bb000c014850305de009c0128d511ada050c6c593ff1b0900ae00587390e7601840a1828b1ae2397414781e2800700a428184030812009c02e82ef00162e7439c873b0056215c3d5800300c2018c1458e5d00f1000e021800301310176021868b0ede1c8c76b402b8016010c5ce86f50e7200ac104824f0006019402e80430dea002c6f689c71bd5019602186f500160192001c76f0ee2115c177800b0e7200d4001803d125e379c7088dc71c1e35dc6ae880b08ca0a0c0a182f11b35017e02186f50016017c032cde71dbe371a02fc00b173a010c37a807f00bb3b7c6e589c71b9900ae04c8079005601fc02e8db5024e372a015c00b013201e402186f51bce371c6bb82831dbe050c1a2805e8053002c021840308121a2c5ce876f0e22009c39c87370e7602ccb568e81192e026403c80630f622174014898100162e7404c807900c61ec442e802900861bd42fa802b00ba0554708405d80162e7403c80630f62217402186f500fe271c6e68db704b63b7a015cd7b028605ba014c0430dea384c71389c71c45009e012804300161dbc0d2852d080e1c4418d80b2804b00ac208802b008612ac25a800b0e721c8439b873b0e4a01d429980650f1a0284014802501921a2c2068981004e033402e8de71bca37a46f983bb0a0a1de4673405d819e08bc02e8dc91b8e371414281c080bb002c9b1805d1ec236c46d781c11b6503360058df11b7608bc6e8936300b9032602187070055028601580430e0e38b403a8e1b08e601947058193001637bc14280cf0056010c37a8e2f0d160ca40508661007a373c17b936300ba022a032c7250e4201d4299802b0086129425584b50972019400580c90e0e1a2c0668e2d1bde386c7178477019e0a1c17d8d7f0a1e064413791fe819b1cec39c8737005206fc4d28025004e0eec022833d019a151c8d886ec819b1cdc39d80d72ada3392064c7250e4201d429980430056019405084b500161cdc39d840d1302379c11782f91b8d02862068e1280eb101c01540658056010c0328e0100ea02846cb84b5082237fc2fc84071bfe380439087251bf214cc2828cb08143010c015806500ea065c07084b5039d01d625a800b072a03841c781a30391017e067805e80cb1c84392806500ea14da032c02b00860194021802b0e6e1cec5618dfe80eb00ac202942880cb1cdc39d84b5067100ae01580750086002c3b78711173a0194050800b019210242018def1c5a37fc709846905fe00f417d8dcf019a382a064c50300161c843928533081e03246fc8df71bc60e6401e882d046208bc6d682a50001032600582fb05fe03247068de71c2a38146e38467050a064c11783128193002c01e80c91c3a37a47038dc908d203360c98285045e0bda064c03d0016119c75a839921b620b406680c91be208bc6e840cd801637141178de48193002c0c982dd03f60a146e040a180162e742818e271c5237f42908e1908e6103c70882fb05fe47fc7048dcd21b60b72032c7210e4a14f2015c00b173a010c01580750dea02846f78dff1c4e38b46bf82fb05fe11a47058dcf03260a1411780648143002c5ce804300561bd43b887370e7615bc2fa861d014235cc6b88d7d1b020c842348389093635d4429828503cd028639d804300161a2c3b787110e72503ca43802d28de597c03c816f010305c40058d511aae049c6a9407f80861bd40058ded046a37aa015c1210e42) (ReplayFast.packedGroup 6 0x1afc1238027231500265a980f300560024028833d068649a40db801a80a3002400888cb0d0607e455a80090022232c34181f9247e0044465886101e61afc83a8050803701cc0bc40198952168c21391488013002400c80f3015e043ca5b80ed069e23b4576401980660024079863f0032006c576400981e600ac08080070d7e09640db8011020e01c451280550d8a18d40048029011e2d4ca50410781e600ac08080111192403c35f82cd02c22d4c0148107145622fa083c101000e00444658861187e40f483a40c195d630344e58c4c803701c400888d10f42232c44b80f3048e0b94acd9529066e0c045098b4f22ae402c00d80c1250e188c32181f323660aa437d8425296d03b600888c9201e404484294d30d8203b2079c249157d0146028802881df39745db40ed82ba00a2074d59b2011036e2b680da81cb41fc55f40dba0fe2afc2b680da81bf0afc41f40db94260362001c00303dd034600190d2819b000c81340c980063bba060c0030de102e600191cc816f000c8bf40578006015a050c00305f9026e00192ca8133000c259409580064872049c003201902460018e3e811b000c699408b80064a92040c0032c2101fe001908880f7000c1d64079800609ca03bc003207501d6001873480e73cac578810b15a9016e02d813709a213fa034c0030e5e394a032c0030ee9017e158818c80bb167c0144051800641aa025c6c30df9010e1828baa807f150456340338006482a017d71b164900ae0019018805300bc0158028805f0cf4a83402b80562b7c0db94e280570d2c1a381b7182900a657a834b1801009e31e802d04960bac04a82172a49009600186bf0eea168c59c401390ba0ab2005c04518220402001c00b0ee21cdc39d876f0086009400180130a0600a40d38027096a158c2e9871108260a9c7218e5f02320c840ee40278052004c001804300161c843b78725004e1c44208853905f6002c6f187210026000c392804300161dbc38884110a7200a4015805d1c06054c0004027804a00a40d3804b008600ac37a800b0ee2122c01387870e0e469434f87d32cce0df40178de3000241246eb402f86fa004c00180290a06012c005838905f60394b1d802f1bda37a46f38d891b2a00cc6b8402f8026140c025802b000600bc6e48dc71b9a36446b78d87006704fc034402f80861bd41178127209205bc1698d92805300a4009804324a21c1c02f40298086004c001800b0e721cec3b78029096a158c14f87110826390c0178209192e5b7c028892f010e196a017c02b00f205bc39d8119010100a602180130096000c39187210056009400587710e721c9c39b876f063a59140d2851d026600a464f84ab137e0f4c1e287110066122c8d2963b0d3e24bc0f8402980160e4c00980250a3a0694021804b00061dc439c87230e7626ac4cd91a50bde10b4014802f2dbe104c25c89190482057a017c00b0ede09f413b8241123500a601587390e6e1cec10488ff079601e405c8b9f1b71004e021872100521a0439380290086004c25a802500561c849079682805300940218013097211f439181a71252057a009c04b004a010c00587710ede1c9438880130b2e00a43c381a7256500a601480130016010c39b839300561bd4b6e83211bfa378c6fa80011b2e1194117802e80531dc4392804b0026165c012804300161dbc388848b0056000c39c87370e76066c81891a90c1e1b8c3c384131236390c22e82c300f5004e012804300161dbc388848b009600ac00187370e7601dc03280290dc61e1c2f180130182030c01f891b067215bc7138dcf1bde386c7058d491b1a08bc141846703162ba201fc00b008600a43b78711004a01dc24580650bc61b8c060801300061cdc39d80e52c76024a014c06500ee010c005876f0e221b04025802b004a1bd43b887390e6e1cec34f87d300e60d3c0d3819d06f610a41be8bbb06ea00a413b88c71aaa1cdc39d8b288053002c021876f0e221b0401285a90e721cdc10488ff005200fc05c40738096019439280750d9201ca03ac0250086002c3b7802b0e421c9c907830280e7000c0158065004a1ce439b873b0ba201cc03a860f038a104c03dd19b2bc901d6015804300161dc4390872707260ebc18a4073804a01942e8804300161dbc048871080cb01dc012804300161dbc388872100561c9c02f84b12566069448b831c80bf010c005898280970094021800b0ede0684025858d00ca009402580730086017c25c84b5051a47f4a23405f8096017cb1d80250006010c00584130ac6260ca23405f804a012c2c684830086002c3b887390ede01d402f827d0352325ca37842f132658a203ac025009616340d0804300161dbc032c369047a02da02fc0250096000c390872500be243429c405f804a012c2c684150b521cdc39d853f0ac6511c3bb80af011a017c5ef80e920ed017e39d85630096105401285a9029e163402194470eee02342bc887b11321cdc05780b90d16172429f87392b3e41dc085956b18d1012e01281a10056000c2d4804300161dbc03a804b00ca01e404c807b0e222e7420986c11fa6018c3d8885d00be093c03f808b01ca026c2818829005236ca04dc0250c1e1cdc39d856e80ff01d403280430096026403d876f00161c44360802b00f22e7403187b110ba017c012848b0542068448d824f0b52)))) (q (q (ReplayFast.packedGroup 6 0x8e16686b909721c4434792f5010e094c1e989d2800f001c19f4021800e254a00cc00717a9005600388768027001c2ab4011800e156a004c4cd0051001e004868f00321acc0098009296a001c0b280af0042008c65c949f0e7e02e49ab40078066002401180190d66004c00a80530022232c43c8051013e0084014800706860d2c5858255160d0146794813100462bdc0d6802300220cf4464900f0696004c8f695f915e500560198bb703e6002401180190d66004c00a80af0042014400888d10f420cf457b822b0696153439f8aef15fa07340be8c5c80a300643598013001202bc01094a08067002431894b50046006435980130d1e2d4c1e88177015e07ac014803300220cf457b822b011e16b464394fd191100cea1380098012009658681b7152d008e00c80090022232c4698861112202bc0128ae300a201c40118bb700663114029875b186e03bc02c84d3016e01dc080820d0a9a012461b8c2915c6034c58f860509d610e40024059803200940048ae3006631140298c37002631943a080292996034a019c009004a0064028807115c602bc6358033005200444698891016e002408085af2b7627042a392af0d820d3c3018f9c8047002463589790046311401980290602058479c40338022232c43c80090b724b64838834f02a2116a011c00918d625e40298c85186e00cc011802880a30024057802518d6004c632801917b20d3c4768a96804b0064009875d296a18c408f80250d1e19f40ad80a7040601448f78069223a38c402c8abd0022232480788d10f421b14a7586c30b521a14474856302010166012867d015e32e2028c0250cfa02bc65c8051004a006435980af0d1e19f402c80b90202004c3ae815b0022234c44888c9201e3c442d795f90a8e520461540598022232480788cb10f200a465c81ab1e2101463ae8019004a1a3c0ad867d0c6202bc00888cb10f21acc0098b5310da00ac0148c4f0202030404794fd1871009634780af00321acc009802115d9008e0118100803300245dc868f159e03f4012801917021bd400980092ae62ee4a1394fd0c620404436805e804b00645c086f50026002456583490696509c3188acd159221b402f94fc8033070c028401380260b9402c40138d120194028868b16a602bc3588065004a18d43ac80750022232480788d10f421a2400a8009012a006404686c10116004c4dd408d8c6a4c2484187bb09ba03ec07f808d01ed004e2d480950952168c2fa8689015e002431a80a500ca00943ac8075002223443d08015011640441a780131a1616e4014842920c216541e984d91d2e1caa009d011032610c400888d10f420024af58be10df61be42de82bb050a004a04ac689015e002403280250022232480788d10f4218d400a80950fae1b0404589bb21fa57ac8c48bea812b2d4c0578065004a18d43ac8075097e004446588790d12002401487bb11c215d42bb8415029e2904046d549157d022e5fa96011a61019603280a90c6a1d6402c8075225e086c04a83b080cb1acc01286350eb201d425f80110d120024032808b015e18e406e808d012a03b457b40958436091c04a40ed804a1a2400480ed0b5e3c82076c0af0d120024650408d80ca1a2400886350eb201d425f80250d66022c05780090c720374046858f00124aa454b408d91a62244464900f0012023206ec8d31122232480788cb10f2002401488e10aea1054046ce4724be1b044dd8d2b19b65204698408b8c6a1d6403a8009236e133c39e8a9680cb00943448009240a18d43ac8075097e00440328301152d019600480af15261acc01488e129da0372012c065011a18d4045875900ea12fc01240dd815e232480788cb10f2002454989c915ed009631a86b1005202bc00888c9201e232c43c868900122a4c4e48024815318d43ac901b00e9023634480091771019631a808b011a019439e80598d120162032c68900a1017e2d6802880b3002454b4051801223fc83740238a9a41f44698891119621e44308c02802b0054028805917f200240118b6680b31b945ac405180122adc3148bf9002a008e34780070d7a1a240104015a4ce2abc5ad400981e6002400a80230e5e133c2668059000e0044465800910f2005401184cd0052132c267872f097e03cc359873d238a2bdc87b81ad0181008e02880230022232c44b8015001203cc31f81f3192e190c3248623076e0374106959900b31cf4576402381e6002400a810500ca0044465889703e619241db8007270206dc06e86430e3221e4029863f01522bdc2ce802900be3c44011805881bb00740168aff022502a6054810480cb019400480dd067a0d2c0db8aee81bb00240328ad9036e2aa2032c06501d901ce8be802880cb002400a80f300a6019412b8ca480cb03cc35980151ffe03cc359801514260b9447692a9069e26840a780290efe4a0459f401580120044465889700aa037400a806500e603b6004806e80e703cc35980111192403c4658897001223b4123834f129648c45db4065815e00540048073068e2c5a00ac0ed00aa00444658009036e0054577834b17f500560db80f30d66225c2728b4115ee07cc00a806481db015400888cb112e002407680dd81ba2d02076c009067a0d0456c40138026125a039c0af00aa0024653870d14bd0156a5081b7160901460048bb6804f) (q (ReplayFast.packedGroup 6 0x5400d80d30a9e17d434980c70372072c7a740c7802a006c59e8c1d1fb61a3460d40c1802a006c01c80d30a9e04640548ecf02121a4c56b801b01a6153c2fa81b91e9e28a41bf8fd48153159c00a403f80020bec00d8015069e046401c85f50002015401f80d302d602e456b8b190152159c56e40b98362042474940b78036072a054cedd1e9e04f40a08e928147052c0a48e928073040401c9263002a006c02a811901461bd4346869100721ddc15c80a9163e319475c86c317ca3b4a054c2b90e0222dc44b834715ca1e0c4cf8abb00562b62051c01b002a1a4ca724039802a006c5828ad7157e00ac58180b129ca1a343489239211a1b0c11b4001802a006c00080391ef21a44069816f00a307e405140398032014401c40a580c24c7400940519caa005201cc0150d2200543a7946f000202947874001802a00047a2814b1fde15b42b580b68003006c00a86930172065c00080070aca159c09993d51a3628a47f7868d12363f0c0a48e6f1d7e57ec988822900a23de2000c015003602e40cb8693281e04dc75f81491fde15b468d8a291f8600042048fe680033afc0a48fef00720054073802d0d1a1a44054822928de0e6400095ad1ef20a0c0ea832e8173006c00a8f0902863fbc2b681ca816f006c0e581191e8a051475f40afa80e0052053c01b2a21020e00d91aa80db006c036406980363ccc0cd808280cb006c581405d91aa3c7a021c01b021a019200dc015063e005402183050035010e00a80b70032029c02e907f0a7e010c26080e32332139c19e885f10ce403c3ee8069029a0c143498af703622c0457d95f915f901a600a8069023202bc75e80e3233202dc28180a70242143c761830d025d02be00a840920fd010e00a8043002a466434980af00d2011405b85030232006405385af1d860c347488395072206c4154834f16421e0459140b780ba0d2c00a80eb016e1a4c59740b7802a03ac0538b330032035c05b805d0d2205fc59640b7802a017407581da815f029c02e806929bd006e034805d067a006a053c05d069600541a9805d067a249c46c409b8d86026a050c7450e8e035a02ec01500ba01a40508c23015e034c8cc8101014e30bc385868d0d2630ac3618c2c8143005405082d9002a031c05c80c10d221a3405b8c70818f005405780b923320404060849320fe14fc2d78fdb29022234430961d0d221a3463240b9802a466408080c1092602bc034907f0a7e02e461f40c180d2013406080b11875030606080b118cd030600a80af0982034c8cc810120fe14fca96885f10c221a444680b118ea1d1c2d7831f0a26180409c886281733f6c3468c38816f00548cc8101092602bc83f853f1fb633a463540b18d260052057c0150d26005403480a11862017461280af07761a4462240af802a466408080a100ba3094624849320fe02a600a853f081e10447fc405d802a0174348801501a6466408080a100d2311461b8ae301620b64635405d802a1a4c00a80a100d2466408080d300ba312461d8ae701620b6463a405d802a034c034811923320404050907f0a7e02a405780b7017206c40848e91069a49fc8228409081e104475e8ebb1d7e03045d990e90e26001402e891b02da39dc62640c1821206c49b3886725ca1f74287814c8173005434691990202028456e8ae524e20b6457540b7955600548cc810101a602845b080b105b22dba057c31f002902a60348adb002a01a40508c3101a64664080868d1872029c55c8c3e814f0b9c00a40a181d60052043c26b020101a672c801480cb072c0d790e6808333c46858cc718ce2f4469840338066594c54c40338b7216b453e4003802a00cc278800301c900ce00a907f0b42072c003804127b61a34032803307f9019600a804109fa1cbc9ed85a10d261a3403285a5000e104c986808700d2031c2d285a1170e1dcc0f44041802a41fc2778003157d007e00f816e806702f40208e7313cd007e00a907f03960602001c0150d22000a00cc68d0029000e00a907f0b4a007c00c87730e9e000c106932e8033005427c877325a628d427e801f20fe006440b804d00662e540d4927304f900ce02688170e1e00ca026c6910029011e3878b948033005427c8065003e011c348820d00320282023c015146a13f4003868d009a200c0568046809b005434984f90d1a13f4003907f1fbe3e2c023c4130a620ff200fc015000e41fc00f905b0ee61a341eb84fd009a011c7ef827b0d260a548a18f8b13a102961728baa8143036400a407380120abc03940778032002403b409f8176420204dc74725d24de204ad073196d021628f812f0109014e35f805d02b1006601682eb20a60784a938fc8800f014c003856101c9001e029800700a60062047c61b116a020a00cc1b700310236004806509f5022e1388187027e3c62043c47922e101a623e9420805301740348028810715c42f940298b2a00a2038c597005101a6214802880cb1674014404b8e8a012a02cc4cd00b1017e0ba8cf480b3132c1d3402185d2033200ac021036e0052011c02311622afa011c693004501465ba80008047008c00a40338d7233f2011c0330046026c9b882cd0d1e1ae48d191c31e8e0124224946f1175008e0118033059a468c04186b9036604548e1809b26e21a3c8c58c97040e51bc31e80a10b0622ea019c2470041) (ReplayFast.packedGroup 6 0x121c001800707fa473c26784f88037006c02040478036011a042c01b0109005606d801481cf006c074402f803600ba072c01b058d01be00d806e81c7006c0da40dd8596005206cc01b2469033e0fb80148193006c07a406b80d60052063c01b11d5031600d8f8a8187006c78f40c180363d6205fc01b15d902e600d8cb2816b006ca4a40ad80365352055c01b16f1029600d8be48147006c58a409980362fb204bd5e30029020eaab80148103006c91c407f80362c2a03ec56d002901ee3b4801480f31d3c00a40738ad60052033c01b194d018e00d8c0e80c3006c52e405d8036297a02cc01b1835014600d8c1c8097006c5ad40498036306201dc01b184100e600d8cc4806f1dac00a403180362eb200ec01b1991005e00d8cc28023006c63f4005802a004400280010ed61a4c3468017003a4d8c17a82ff05f200c401b8331175500c600d8f8b052e0264114874d006257ec209800707f900de7ea81431e01007600a801b00021a3434886930ed21dac7cf8fbb1f160b5401b8093003a052c79e80b502ce40b201bc7330e9a104c04080070231007600a801b0002034c0b786910ed2024c0288f5a802f001400b801d045a034c08c801500021a443b58007118e00da00ec0150036005c11686930022539400a801b0d1a1a4438088b70d060d0c63e906f198a284c66480890095005e00a868d0d221a4c0088129002e00749cc801b0d0642c200ecb6916ce585497140178076075400b87f50f3242ec3d48063012e086200bc1d50076005c0ff83490401005e0ea803b002e006c0954017803607f41278b4680230074008822f000a005c0b780150ad6001c09380379f1a00dc0a1940f1dd900de7c6814b1e61005e00a8691118e0012008c015000a0074003856b0d220044991804902de00543488001264649cc0f08f990502082412780070ad601247dd81e528de325c9b7800316a6137c06782a90ed21a34049801700e601e402c8fb5175e399c0fa83fd007a3ee421b820b08c602942dd91148023005400e80cf000a00dc1188f5b0d1a4d8c7b28281007200c41e380108073005434680010ed215ac7c6800300ba416c27c807f0072100c17f825f01e23bb47c38f2302862b4a02ec0150036000417a856b0006001c00484f300b2034491281f507fa3e3c05680bd05fe073c3668032806f007400280150d1a00043b4856b0006001c0b7804926c600dc27c84130e5e133c0598e810d5500de00a801b0ad6000c02784f3019202acb63803680933eec0a581431e7a503c77c403980fe044201bc01b02de2de482681cb1e9e050c76e403587fa02fc114401d82320012008c015019e00041188f5b1f0a1dac3b4868d1f8208a417a803d08263e347c080bf00f60bfc1fe8eed0a06050c0c7812c800b005400886910d1a00dc127805d00fa3ae4033801d019e083401a8049000a00e41178eb326c6468a01cc08300c600e43d487b5230d007600a805d03c23adc0ef8eb303a600c400e80611d9a019c03e8eb9006e093c3488011045e020c01c80a31d8e0f8c2188447000a49ec45491132375018600a806700fa3ae402e8037049e1a440088415192e018400e81d303ca077c0f08eb31d6e08bc041803901463b1c90b83e2814708bc14180cf007a018c3d388091d0d018600a869100ba01f475c80cf082a00dc127800101f20834980803500923b1c0028f6911521edc3d5806300c208bc0a18eb305fe39f2033c01500ba1a3405180671d65028e7f0801480cf005403e8eb9019e017401b824f000203e4141822f00ce1e9c3d487af10121ed440c82bd01463adc0ec833b2211028e00a8691192e1a343b4876b22420784002820d260222a411f8ec50862489434f89bc80cf005400d80db00ce018c051927b1cee572203ec01500ba00dc13680050d2603e493d80c500fa018401f80a280fb005402e868d26be3acc01b82631d6e093c3d388090511017600d80150d2600dc7e68ea7049e1a3400080f90ed202e475c8f8b00ba03040dd818911d60b6c002927b018608b40518eb300c202643d482f914261ed4a52807d278e2cd2060ceb900360054349868d17ca00dc3599563045a3aca02ec015003602e475c8693006e3f343468691025203040418be500ba3b4c3618ba08183006c00a86931d723e2c01b824f000203e43b481bb03123a4c4758005014605ec7f840b9802a02e47538037049e1a34067803b00c61e9c3d487af10121e6440c80c11d664d8c9798eb68183033c141915f268d02e61188ea680bb006c008803902563a9a01bc01b002a1a4434982d51d7208247538b4700360acc0fc8f1314e9004e00d8343155d004600d8015002200142b580030a02100c764868d0d260edc348800700262cf406b803702de2a0c53f82b914de3ae4543818911d500de00a856b000613ec2688ecf000e050c02e80a2802300542b580030a02100c76484fb09a23b3c00384df006e03140088e93002602940a1805da90e39f2009c0150ad6000c27d84d11d9e001c285850500b9004600a856b00061404062803708063b2427d84d11d9e001c26f814b00c21eb441b8011002617e4285805d9da25c6c73e403f8036017201cc055002a034c01f81190072153c06081bd1fee159c05c40c1802a00e400080c10ed6031a05cc01b01a617d456e81cb0171033600d9290818f))) (q (ReplayFast.packedGroup 5 0x7401984451eaa00440eb400b8032006c0018079000e005427c8733099e008c00580d1208a0ff2011c01b0006005407080b509f21ccc05f80d90665004600886c301622b3a008c0b10d86004492e806080231b0401186c3294e1b0c1a186c10022008e87c86b3003623b485186ff06da091c01080231736462c0618e7280431acc12380e680230cf40084015816e000c0108015000e023403493648003051c000402385f60002010c4f3009e0084001951b00e2000403d804d012602c40018b531016284403a86a1007e09d40794021881a01b400380b700d2049200ecf430196099c045401b806e0002006c3430159002e00080370825000605780010152006406e83711756002c0008019015e02a406e837706f201cc00a800d026e0074055400d8052002c0008019015e02a406e837706f20054822891a8017000400c80af015203741b8802300163ca40068001003202bc05480dd06e201340398015152e5284037806b15ed00360008019015e02a406e83711755002e0008019015e02a406e837106f200540398411081e01e422c8097001a5084041869b0016015c0b180b702320212006c001003202bc05480dd081e0ddc1b8837900a610ea000c0af00fa0002005c02d00f202447e080208003006405780a900f202bc006863f00e6002c05b800128de3c3c98882e50035000600580b7015e01cc006800100723cb2000c0af001a01cc00580b700023ba401cc12f02e50006057800d016200e400580b70822000406a8409030600a4069816f03f23ddc7ba84672dea33ec92d850f0f4e029c7be823b013e1b3c7bf4029815e01cc097401d805a02c411480c701b5002e74b80b1015e01cc0068119016e010c00e800b1d22104405180c90156000465785fb00fd002e05780730162010c08c801d016e14fc81e82b70016028401e8f490ffa045c04f802900c900f600580550192074404c4039881e02ba00ec0b7117a038a00dcedb1755003602680b9001a02bc03980b1007216a4066809f152600f400d95f90d86237c7a488610182007453881d125c100769f58054801b003454985af167100360578073001a2a7c695801d00be31ac04a93ea801b02bc03980b10072003401ec0451522021c04d8d26801b00e406b8fe907d20f9c0578073016214fc208840f00023f8c01e800d1fda006cafc86c3092623947fa83c11122029424291d5106a3f1c7ee83230c01006e00d8a9c801b00f41f38433001a0f0206bc409015d00e605780d718ca349401c8d2f15362f440398cee81c7038c74840ab823202dc13280ab1d21036e7b3804d28dd027e04f92c88027004c931804a8083) (q (ReplayFast.packedGroup 4 0xbcc1a1871d09d20ee41de805d11be228c3a280110ef6198c004800709824b7a004c2e3098a1c7a002c003002654d4001801300da00142a2854f03f21a0c04e8625113a227c432882305e60d0c38e871705c613a41dc83bd000e1fe400b802b00cd00160fc80052a69001e46f88a300221dec331866508e6085406f83ea800b227444f8865104647e2001c0e5003200140258059000600c402680490f0601b401d400380da01340588001009200ec025805500a2000c1dd801900c601643a28011114a1df41a780bf001e009c14d88068007012402880030076006402c893d11724bb2001c00300320162001c04b00060016058805080071bd40368659017e001415c805900221d1415a8031009a000c4528089295d001663a82b90075000e5b382b90091000605f965b01e6006c00180050a020f5c27d88f9000e006405f80010485001e03c8077017d001600280bf00f2013427980930162008407940058036000c27c84d1227e0014399807901622d4c00c80bf000e0d6c209800901760dbc9868229005e0c72004c01b0006104c03684f90012002c0588b530032001c02d808f008e2e1c114801f1e86004a002c01b000613e400484cf0e66040c00580b116a600640268007019e101c1fe80410166323c00280bd018a016c1ad9273006a) (ReplayFast.packedGroup 1 0x20064040400180020134012400180020154001800d0006004c002806d03f21a0c3129535112a227444f88651046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38162 : (runProg 6 (evenMask 217) (s38162,get4 s38162 0) p38162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h91 h100 h116 h117 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38162 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7837,(R u1 Z4 1)⟩,⟨Z888,(R (R Z4754 u76 76) u84 84),Z888,Z888⟩,⟨(R u100 Z1846 100),(R Z5332 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6558 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3753,Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z4871 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5519,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2657,Z7050,Z2657,Z2657⟩⟩,⟨⟨Z436,(R Z4006 u76 76),Z436,Z436⟩,⟨(R u91 Z1376 91),(R Z4978 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2188,Z5795,Z2188,Z2188⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7243,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4306 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1609 30),(R Z5138 u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2325,Z6222,Z2325,Z2325⟩,⟨(R (R Z3235 u61 61) u64 64),Z7534,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z4782 u76 76),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1899,(R Z5351 u90 90),Z1899,Z1899⟩,⟨(R Z2506 u128 128),Z6654,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z3784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z4897 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,Z5576,Z2059,Z2059⟩,⟨(R u117 Z2764 117),Z7087,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z493,(R (R Z4060 u78 78) u90 90),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5016 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,⟨(R u121 Z2949 121),Z7303,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4530,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z5178 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),Z6334,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3335,Z7584,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R Z4816 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,(R Z5382 u90 90),Z1952,Z1952⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6892,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z3833,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,(R Z4926 u78 78),Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z5635,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,(R Z7133 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z553,(R Z4138 u84 84),Z553,Z553⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5046 u78 78),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2243,Z6066,Z2243,Z2243⟩,⟨(R u57 Z3020 57),Z7437,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z783,Z4618,Z783,Z783⟩,⟨(R Z1735 u36 36),(R Z5207 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2422,Z6406,Z2422,Z2422⟩,⟨Z3384,Z7631,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),Z3708,(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨(R u30 Z1093 30),(R Z4850 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1976,(R Z5401 u90 90),Z1976,Z1976⟩,⟨Z2632,Z6942,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R (R Z4945 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5755,Z2140,Z2140⟩,⟨Z2859,Z7199,Z2859,Z2859⟩⟩,⟨⟨Z644,(R Z4258 u90 90),Z644,Z644⟩,⟨Z1583,(R (R Z5079 u84 84) u90 90),Z1583,Z1583⟩,⟨Z2271,Z6146,Z2271,Z2271⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7501,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4734 u76 76) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5279,Z1758,Z1758⟩,⟨Z2441,Z6490,Z2441,Z2441⟩,⟨Z3443,(R Z7743 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4761 u76 76) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5337 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2482,Z6582,Z2482,Z2482⟩⟩,⟨⟨Z292,Z3757,Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z4876 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5548,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7063,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z453,(R Z4015 u76 76),Z453,Z453⟩,⟨(R u91 Z1381 91),(R Z4983 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2197,Z5802,Z2197,Z2197⟩,⟨(R u116 Z2911 116),(R Z7252 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4380,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z5150 u84 84),Z1638,Z1638⟩,⟨Z2332,Z6250,Z2332,Z2332⟩,⟨(R (R Z3258 u125 125) u128 128),Z7549,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z4788 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1905 117),(R Z5367 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2516 57),Z6678,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3818,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z4904 u78 78) u84 84),Z1182,Z1182⟩,⟨(R u100 Z2067 100),Z5610,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7091,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4070 u78 78),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1484,(R Z5021 u78 78),Z1484,Z1484⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R u121 Z2955 121),Z7398,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z758,Z4563,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5192 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R Z4821 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,(R Z5387 u90 90),Z1959,Z1959⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6896,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3858,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z4930 u78 78),Z1217,Z1217⟩,⟨(R u57 Z2099 57),Z5642,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2833,Z7153,Z2833,Z2833⟩⟩,⟨⟨(R u4 Z561 4),(R Z4162 u84 84),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5062 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2249,Z6086,Z2249,Z2249⟩,⟨(R u57 Z3032 57),(R Z7452 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4650,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u100 Z1741 100),Z5233,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2427,Z6422,Z2427,Z2427⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z4858 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5406 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2642 116),Z6987,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3903 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4950 u78 78) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5767,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u117 Z2864 117),(R Z7205 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4263 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1588,(R (R Z5083 u84 84) u90 90),Z1588,Z1588⟩,⟨(R u100 Z2279 100),Z6166,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u116 Z3106 116),Z7513,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4740 u76 76) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5289,Z1782,Z1782⟩,⟨Z2448,Z6506,Z2448,Z2448⟩,⟨Z3449,(R Z7751 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4768 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5342 u90 90),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2489,Z6610,Z2489,Z2489⟩⟩,⟨⟨(R Z297 u78 78),Z3762,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),(R Z4883 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z5552,Z2038,Z2038⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z7072 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z462,(R Z4030 u76 76),Z462,Z462⟩,⟨(R u91 Z1387 91),(R Z4988 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2210,Z5810,Z2210,Z2210⟩,⟨(R Z2928 u128 128),Z7275,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4394,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5156 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2342 u125 125),Z6298,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3263 u125 125),Z7560,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R (R Z4792 u76 76) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,(R Z5373 u90 90),Z1924,Z1924⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6884,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3824,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1191,(R (R Z4911 u78 78) u84 84),Z1191,Z1191⟩,⟨Z2071,Z5618,Z2071,Z2071⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7097 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4086 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5027 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2235,Z5861,Z2235,Z2235⟩,⟨(R u121 Z2962 121),Z7406,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z771,Z4584,Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z5198 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2408,Z6370,Z2408,Z2408⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z4828 u76 76),Z1077,Z1077⟩,⟨Z1965,(R Z5391 u90 90),Z1965,Z1965⟩,⟨(R u116 Z2598 116),Z6909,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3862,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1228,(R Z4935 u78 78),Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2848 u53 53),Z7164,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z609,(R Z4172 u84 84),Z609,Z609⟩,⟨Z1557,(R Z5067 u84 84),Z1557,Z1557⟩,⟨Z2258,Z6114,Z2258,Z2258⟩,⟨(R u121 Z3055 121),Z7483,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4668,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u100 Z1750 100),Z5241,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2431,Z6438,Z2431,Z2431⟩,⟨Z3422,Z7715,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3727,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z4862 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z5411 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2646 116),Z7031,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3974 u76 76) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),(R Z4969 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2169,Z5776,Z2169,Z2169⟩,⟨Z2869,Z7212,Z2869,Z2869⟩⟩,⟨⟨(R u30 Z655 30),(R Z4278 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u91 Z1592 91),(R Z5104 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨(R u126 Z3205 126),Z7519,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z859,(R (R Z4744 u76 76) u78 78),Z859,Z859⟩,⟨(R (R Z1790 u3 3) u36 36),Z5300,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2452,Z6522,Z2452,Z2452⟩,⟨Z3472,(R Z7760 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z4775 u76 76),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1893,(R Z5346 u90 90),Z1893,Z1893⟩,⟨(R Z2501 u128 128),Z6634,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3778,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z4888 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u36 36),Z5561,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2755 117),Z7082,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4050 u78 78) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1391 91),(R Z5012 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4418,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5170 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),Z6314,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,Z7573,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1046 u53 53),(R (R Z4797 u76 76) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1937,(R Z5377 u90 90),Z1937,Z1937⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3828,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,(R (R Z4919 u78 78) u84 84),Z1200,Z1200⟩,⟨(R u100 Z2075 100),Z5627,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2813 126),Z7123,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z547,(R Z4118 u78 78),Z547,Z547⟩,⟨(R Z1499 u125 125),(R Z5036 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7412,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨Z1720,(R Z5202 u90 90),Z1720,Z1720⟩,⟨Z2413,Z6386,Z2413,Z2413⟩,⟨Z3376,Z7618,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3692,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1084 30),(R Z4832 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1972,(R Z5396 u90 90),Z1972,Z1972⟩,⟨Z2613,Z6927,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z3875,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R (R Z4941 u78 78) u90 90),Z1232,Z1232⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2852 117),Z7191,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z623,(R Z4192 u90 90),Z623,Z623⟩,⟨(R Z1579 u27 27),(R (R Z5074 u84 84) u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2267 u36 36),(R Z6130 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7494,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4702,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),Z5268,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2435,Z6462,Z2435,Z2435⟩,⟨Z3428,Z7727,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R Z1126 u94 94),(R Z4867 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),Z5512,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2651,Z7042,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3986 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1372 91),(R Z4973 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2183,Z5786,Z2183,Z2183⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7222,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4292 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u91 Z1598 91),(R Z5120 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6206,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3231,(R Z7526 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z879,(R (R Z4749 u76 76) u78 78),Z879,Z879⟩,⟨(R u100 Z1796 100),(R Z5327 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2461,(R Z6542 u28 28),Z2461,Z2461⟩,⟨Z3495,Z7808,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7843,(R u1 Z5 1)⟩,⟨Z897,(R (R Z4755 u76 76) u84 84),Z897,Z897⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5333 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2479 u64 64),(R Z6566 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z285,Z3754,Z285,Z285⟩,⟨(R u7 Z1135 7),(R Z4873 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5542,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2658,Z7054,Z2658,Z2658⟩⟩,⟨⟨Z440,(R Z4010 u76 76),Z440,Z440⟩,⟨(R u91 Z1377 91),(R Z4980 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨(R u116 Z2905 116),Z7244,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4310 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5140 u84 84),Z1614,Z1614⟩,⟨Z2326,Z6230,Z2326,Z2326⟩,⟨Z3254,Z7536,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),(R Z4783 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1900 117),(R Z5363 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2507,Z6658,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3786,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1172 71),(R Z4901 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2061 100),Z5579,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7088,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z497,(R Z4066 u78 78),Z497,Z497⟩,⟨Z1447,(R Z5018 u78 78),Z1447,Z1447⟩,⟨Z2225,Z5837,Z2225,Z2225⟩,⟨(R u121 Z2951 121),Z7315,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4554,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5180 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z6338,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,Z7587,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z4817 u76 76),Z1054,Z1054⟩,⟨Z1954,(R Z5383 u90 90),Z1954,Z1954⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6893,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1207,(R Z4927 u78 78),Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z5637,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2830,(R Z7134 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u4 Z555 4),(R Z4146 u84 84),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5057 u84 84) u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2245,Z6074,Z2245,Z2245⟩,⟨(R u57 Z3021 57),Z7440,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z794,Z4619,Z794,Z794⟩,⟨(R Z1736 u36 36),Z5222,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2423,(R Z6410 u28 28),Z2423,Z2423⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z3710,(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨Z1103,(R Z4851 u76 76),Z1103,Z1103⟩,⟨Z1977,(R Z5402 u90 90),Z1977,Z1977⟩,⟨(R Z2634 u52 52),Z6958,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R (R Z4946 u78 78) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z5758,Z2151,Z2151⟩,⟨Z2860,Z7201,Z2860,Z2860⟩⟩,⟨⟨(R Z646 u78 78),(R Z4259 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1584 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u100 Z2273 100),Z6150,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7503,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5280,Z1763,Z1763⟩,⟨Z2443,(R Z6494 u28 28),Z2443,Z2443⟩,⟨Z3445,(R Z7745 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R Z4762 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1855 100),(R Z5338 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2484,Z6586,Z2484,Z2484⟩⟩,⟨⟨(R Z294 u78 78),Z3758,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z4878 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5549,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7064,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z456,(R Z4018 u76 76),Z456,Z456⟩,⟨(R u91 Z1384 91),(R Z4984 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z5804,Z2198,Z2198⟩,⟨Z2914,(R Z7253 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z719 7),Z4382,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R Z5151 u84 84),Z1640,Z1640⟩,⟨Z2334,(R Z6254 u28 28),Z2334,Z2334⟩,⟨(R (R Z3259 u125 125) u128 128),Z7551,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z4789 u76 76) u90 90),Z971,Z971⟩,⟨(R u117 Z1911 117),(R Z5368 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2521 57),Z6686,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3821,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1183,Z1183⟩,⟨(R u100 Z2068 100),Z5611,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7092,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R Z4071 u78 78),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨Z1485,(R Z5022 u78 78),Z1485,Z1485⟩,⟨Z2232,Z5842,Z2232,Z2232⟩,⟨(R u121 Z2956 121),Z7400,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z761,Z4564,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5194 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6358,Z2402,Z2402⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R Z4823 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1960,(R Z5388 u90 90),Z1960,Z1960⟩,⟨(R u116 Z2589 116),Z6897,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3859,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z4931 u78 78),Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z5645,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2834,Z7155,Z2834,Z2834⟩⟩,⟨⟨(R u4 Z564 4),(R Z4166 u84 84),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5063 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2252,Z6098,Z2252,Z2252⟩,⟨(R u121 Z3045 121),Z7470,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4654,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1743,Z5234,Z1743,Z1743⟩,⟨Z2428,Z6426,Z2428,Z2428⟩,⟨Z3412,Z7705,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3719,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z4859 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R Z5407 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2643 116),(R Z6993 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3939,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z4951 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5768,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u117 Z2865 117),Z7206,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z651,(R Z4264 u90 90),Z651,Z651⟩,⟨Z1589,(R (R Z5085 u84 84) u90 90),Z1589,Z1589⟩,⟨(R u100 Z2282 100),Z6174,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u116 Z3117 116),Z7515,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4741 u76 76) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5292,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2449,Z6510,Z2449,Z2449⟩,⟨Z3469,(R Z7754 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z4770 u76 76),Z917,Z917⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5343 u90 90),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨Z2493,Z6614,Z2493,Z2493⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),(R Z4884 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z5553,Z2044,Z2044⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7077,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z464,(R Z4038 u76 76),Z464,Z464⟩,⟨(R u91 Z1388 91),(R Z4989 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R u57 Z2939 57),Z7278,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4402,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5158 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2344 u125 125),Z6302,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3317,Z7561,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4793 u76 76) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1925,(R Z5374 u90 90),Z1925,Z1925⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3825,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R (R Z4912 u78 78) u84 84),Z1193,Z1193⟩,⟨Z2072,Z5619,Z2072,Z2072⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7102,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4090 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5028 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨(R u121 Z2963 121),Z7407,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z773,Z4586,Z773,Z773⟩,⟨(R u65 Z1704 65),(R Z5199 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2409,Z6374,Z2409,Z2409⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3689,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u30 Z1078 30),(R Z4829 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1968,(R Z5392 u90 90),Z1968,Z1968⟩,⟨(R u116 Z2599 116),Z6911,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z4936 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2121 121),Z5717,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2849 u53 53),Z7166,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z615,(R Z4178 u84 84),Z615,Z615⟩,⟨Z1569,(R Z5070 u84 84),Z1569,Z1569⟩,⟨Z2261,Z6118,Z2261,Z2261⟩,⟨(R u121 Z3056 121),Z7485,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z811,Z4670,Z811,Z811⟩,⟨(R u100 Z1751 100),Z5244,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2432,Z6446,Z2432,Z2432⟩,⟨Z3424,Z7717,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z4863 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z5415 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2647 116),Z7038,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3976 u76 76) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4970 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,Z5777,Z2171,Z2171⟩,⟨Z2876,Z7214,Z2876,Z2876⟩⟩,⟨⟨Z657,(R Z4284 u90 90),Z657,Z657⟩,⟨Z1594,(R Z5108 u84 84),Z1594,Z1594⟩,⟨Z2310,(R Z6194 u28 28),Z2310,Z2310⟩,⟨(R u126 Z3207 126),(R Z7522 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z864,(R (R Z4745 u76 76) u78 78),Z864,Z864⟩,⟨(R Z1791 u3 3),Z5301,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2453,Z6530,Z2453,Z2453⟩,⟨Z3475,(R Z7763 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),(R Z4777 u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1894 u53 53),(R Z5347 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2503 u128 128),Z6638,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z3780,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z4889 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u36 36),Z5563,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2757 117),Z7084,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4054 u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1392 91),(R Z5013 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2220,Z5821,Z2220,Z2220⟩,⟨(R u57 Z2946 57),Z7291,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4434,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5171 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),Z6318,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3322,(R Z7578 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1047 u53 53),(R (R Z4798 u76 76) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5379 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3829,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1201,(R (R Z4921 u78 78) u90 90),Z1201,Z1201⟩,⟨Z2076,Z5629,Z2076,Z2076⟩,⟨(R u126 Z2815 126),(R Z7129 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4126 u84 84) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5037 u78 78),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z779,Z4598,Z779,Z779⟩,⟨Z1729,(R Z5203 u90 90),Z1729,Z1729⟩,⟨Z2414,Z6390,Z2414,Z2414⟩,⟨Z3378,Z7623,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3694,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u30 Z1087 30),(R Z4833 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1973,(R Z5397 u90 90),Z1973,Z1973⟩,⟨Z2625,Z6928,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R (R Z4942 u78 78) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2128 121),Z5742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2853 117),(R Z7192 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z625,Z4200,Z625,Z625⟩,⟨(R u91 Z1580 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2268 u36 36),Z6134,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7496,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4722,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,Z5270,Z1755,Z1755⟩,⟨Z2437,Z6466,Z2437,Z2437⟩,⟨Z3430,Z7731,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z267,Z3737,Z267,Z267⟩,⟨(R Z1127 u94 94),(R Z4868 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),Z5513,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2652,(R Z7043 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3988 u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),(R Z4974 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2185,Z5790,Z2185,Z2185⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7223,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4294 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1603,(R Z5121 u84 84),Z1603,Z1603⟩,⟨(R (R Z2320 u46 46) u61 61),Z6210,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7527 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z882,(R (R Z4750 u76 76) u78 78),Z882,Z882⟩,⟨(R u100 Z1799 100),(R Z5329 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2463,(R Z6546 u28 28),Z2463,Z2463⟩,⟨Z3498,Z7824,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R (R Z4758 u76 76) u84 84),Z909,Z909⟩,⟨(R u100 Z1849 100),(R Z5334 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6570,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z286,Z3755,Z286,Z286⟩,⟨(R u7 Z1137 7),(R Z4874 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5544,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2659,Z7055,Z2659,Z2659⟩⟩,⟨⟨Z443,(R Z4012 u76 76),Z443,Z443⟩,⟨(R u91 Z1378 91),(R Z4981 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z2908,Z7245,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z713 7),Z4370,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 Z1620 30),(R Z5146 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2328,Z6238,Z2328,Z2328⟩,⟨Z3255,Z7541,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),(R (R Z4785 u76 76) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1902,(R Z5364 u90 90),Z1902,Z1902⟩,⟨(R u57 Z2509 57),Z6670,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3787,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z4902 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2062 100),Z5599,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7089,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z500,(R Z4067 u78 78),Z500,Z500⟩,⟨(R u30 Z1450 30),(R Z5019 u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2226,Z5838,Z2226,Z2226⟩,⟨(R u121 Z2952 121),(R Z7322 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4556,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5181 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z6346,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,(R Z7588 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R Z4818 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z5384 u90 90),Z1955,Z1955⟩,⟨(R (R Z2584 u52 52) u58 58),Z6894,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3837,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1210,(R Z4928 u78 78),Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z5638,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2831,Z7146,Z2831,Z2831⟩⟩,⟨⟨(R u4 Z557 4),(R Z4150 u84 84),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5059 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2246,Z6078,Z2246,Z2246⟩,⟨(R u57 Z3029 57),(R Z7448 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z804,Z4640,Z804,Z804⟩,⟨(R u100 Z1739 100),Z5225,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2425,Z6414,Z2425,Z2425⟩,⟨Z3386,(R Z7693 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u36 36),Z3713,(R (R u4 (R Z165 u3 3) 4) u36 36),(R (R u4 (R Z165 u3 3) 4) u36 36)⟩,⟨Z1105,(R Z4854 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5403 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2635 u52 52),(R Z6961 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z386 u68 68),Z3885,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4947 u78 78) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5759,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2862 117),Z7202,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4260 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1585 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2274,Z6154,Z2274,Z2274⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7507,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4737 u76 76) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨Z2444,Z6498,Z2444,Z2444⟩,⟨Z3446,(R Z7747 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4766 u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5339 u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2485,Z6602,Z2485,Z2485⟩⟩,⟨⟨(R Z295 u78 78),Z3759,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),(R Z4881 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z5550,Z2024,Z2024⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7068,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z459,(R Z4022 u76 76),Z459,Z459⟩,⟨(R u91 Z1385 91),(R Z4985 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2204,Z5805,Z2204,Z2204⟩,⟨(R u116 Z2917 116),Z7266,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4386,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5152 u84 84),Z1649,Z1649⟩,⟨Z2336,Z6278,Z2336,Z2336⟩,⟨(R (R Z3260 u125 125) u128 128),Z7557,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z4790 u76 76) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R Z5370 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2522 57),Z6690,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3822,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R (R Z4907 u78 78) u84 84),Z1187,Z1187⟩,⟨(R u100 Z2069 100),Z5616,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7094,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4082 u78 78),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1487,(R Z5023 u78 78),Z1487,Z1487⟩,⟨Z2233,Z5852,Z2233,Z2233⟩,⟨(R u121 Z2957 121),(R Z7401 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z765,Z4566,Z765,Z765⟩,⟨(R u65 Z1700 65),(R Z5195 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,(R Z6362 u28 28),Z2404,Z2404⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z4825 u76 76),Z1070,Z1070⟩,⟨Z1962,(R Z5389 u90 90),Z1962,Z1962⟩,⟨(R u116 Z2590 116),Z6898,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3860,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1223,(R Z4932 u78 78),Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z5708,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2842,Z7158,Z2842,Z2842⟩⟩,⟨⟨(R Z569 u28 28),(R Z4168 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5064 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2254,Z6102,Z2254,Z2254⟩,⟨(R u121 Z3047 121),Z7471,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z808 u78 78),Z4662,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1746,Z5238,Z1746,Z1746⟩,⟨Z2429,Z6430,Z2429,Z2429⟩,⟨Z3413,Z7713,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3722,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z4860 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z5409 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2644 116),(R Z6995 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z4966 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u117 Z2866 117),Z7210,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z653,(R Z4274 u90 90),Z653,Z653⟩,⟨(R u91 Z1590 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u100 Z2285 100),Z6178,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3120 u128 128),Z7517,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4742 u76 76) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5296,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2450,Z6514,Z2450,Z2450⟩,⟨Z3470,(R Z7756 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3547,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z921,(R Z4771 u76 76),Z921,Z921⟩,⟨Z1871,(R Z5344 u90 90),Z1871,Z1871⟩,⟨Z2495,Z6618,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z304 7),Z3775,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z4886 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,Z5554,Z2050,Z2050⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7078,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4042 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1389 91),(R Z4990 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2216,Z5816,Z2216,Z2216⟩,⟨(R u57 Z2940 57),Z7284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4410,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5163 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2345 u125 125),Z6306,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z7565,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z1023,(R (R Z4794 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1928,(R Z5375 u90 90),Z1928,Z1928⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6886,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3826,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1195,(R (R Z4914 u78 78) u84 84),Z1195,Z1195⟩,⟨(R u100 Z2073 100),Z5620,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2809 126),Z7104,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4103 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5029 u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨(R (R u121 Z2964 121) u125 125),Z7408,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z774,Z4590,Z774,Z774⟩,⟨Z1706,(R Z5200 u90 90),Z1706,Z1706⟩,⟨Z2411,Z6378,Z2411,Z2411⟩,⟨Z3373,Z7607,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z4830 u76 76),Z1079,Z1079⟩,⟨Z1969,(R Z5394 u90 90),Z1969,Z1969⟩,⟨(R u116 Z2602 116),Z6912,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1230 u84 84),(R (R Z4938 u78 78) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2123 121),Z5718,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2850,Z7167,Z2850,Z2850⟩⟩,⟨⟨Z620,(R Z4182 u84 84),Z620,Z620⟩,⟨(R Z1574 u27 27),(R Z5071 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2264 u36 36),Z6122,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7487,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4682,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1752 100),Z5245,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2433,Z6450,Z2433,Z2433⟩,⟨Z3425,Z7723,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4865 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5416 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2648 116),Z7039,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3978 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1369 91),(R Z4971 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2175,Z5778,Z2175,Z2175⟩,⟨Z2878,Z7216,Z2878,Z2878⟩⟩,⟨⟨(R u30 Z660 30),(R Z4286 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1595,(R Z5112 u84 84),Z1595,Z1595⟩,⟨(R (R Z2316 u46 46) u61 61),Z6198,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7523 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z875,(R (R Z4746 u76 76) u78 78),Z875,Z875⟩,⟨(R u100 Z1792 100),Z5302,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2454,(R Z6534 u28 28),Z2454,Z2454⟩,⟨Z3488,(R Z7767 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u3 3) u27 27),(R Z4778 u76 76),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R Z1895 u53 53),(R Z5349 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2504 u128 128),Z6642,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z4891 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2057 100),Z5565,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2758 117),(R Z7085 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4058 u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1393 91),(R Z5014 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2222,Z5822,Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R Z7297 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4442,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5172 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),Z6322,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1049 u53 53),(R Z4813 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5380 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6890,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3830,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z4923 u78 78),Z1203,Z1203⟩,⟨Z2080,Z5631,Z2080,Z2080⟩,⟨(R u126 Z2816 126),(R Z7130 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z550,(R Z4134 u84 84),Z550,Z550⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5039 u78 78),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3018,Z7418,Z3018,Z3018⟩⟩,⟨⟨Z780,Z4614,Z780,Z780⟩,⟨Z1732,(R Z5205 u90 90),Z1732,Z1732⟩,⟨Z2418,Z6398,Z2418,Z2418⟩,⟨Z3380,Z7624,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3696,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z4835 u76 76),Z1088,Z1088⟩,⟨Z1974,(R Z5398 u90 90),Z1974,Z1974⟩,⟨Z2629,(R Z6936 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1234 u84 84),(R (R Z4943 u78 78) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2131,Z5753,Z2131,Z2131⟩,⟨(R u117 Z2854 117),Z7197,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z638,Z4226,Z638,Z638⟩,⟨Z1581,(R (R Z5077 u84 84) u90 90),Z1581,Z1581⟩,⟨Z2269,Z6138,Z2269,Z2269⟩,⟨Z3071,Z7497,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z827 1),Z4730,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,Z5271,Z1756,Z1756⟩,⟨Z2438,Z6470,Z2438,Z2438⟩,⟨Z3439,(R Z7738 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z268,Z3750,Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z4869 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),Z5515,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2655,Z7048,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z430 65),(R Z3994 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1374 91),(R Z4976 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2186,Z5791,Z2186,Z2186⟩,⟨(R (R Z2902 u54 54) u64 64),Z7224,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4295 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1606,(R Z5124 u84 84),Z1606,Z1606⟩,⟨Z2322,Z6214,Z2322,Z2322⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7528 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z885,(R (R Z4751 u76 76) u84 84),Z885,Z885⟩,⟨Z1817,(R Z5330 u90 90),Z1817,Z1817⟩,⟨Z2472,(R Z6550 u28 28),Z2472,Z2472⟩,⟨Z3500,Z7827,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4759 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5335 u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2481,Z6574,Z2481,Z2481⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨(R u7 Z1139 7),(R Z4875 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5546,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2665,(R Z7058 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z452,(R Z4014 u76 76),Z452,Z452⟩,⟨(R u91 Z1379 91),(R Z4982 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2196,Z5801,Z2196,Z2196⟩,⟨(R u116 Z2910 116),Z7247,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4372,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z5148 u84 84),Z1637,Z1637⟩,⟨Z2330,Z6242,Z2330,Z2330⟩,⟨Z3257,Z7547,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3608,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),(R (R Z4786 u76 76) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1903 117),(R Z5365 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2515 57),Z6674,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3789,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z4903 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z5607,Z2064,Z2064⟩,⟨(R (R u117 Z2769 117) u125 125),Z7090,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4068 u78 78),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1461,(R Z5020 u78 78),Z1461,Z1461⟩,⟨Z2228,Z5840,Z2228,Z2228⟩,⟨(R u121 Z2953 121),Z7367,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4562,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5182 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2396 u78 78),Z6350,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R Z4819 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z5385 u90 90),Z1957,Z1957⟩,⟨(R (R Z2585 u54 54) u58 58),Z6895,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R Z4929 u78 78),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z5640,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,Z7147,Z2832,Z2832⟩⟩,⟨⟨Z559,(R Z4154 u84 84),Z559,Z559⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5060 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2248,Z6082,Z2248,Z2248⟩,⟨(R u57 Z3030 57),(R Z7449 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4646,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u100 Z1740 100),Z5227,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2426,Z6418,Z2426,Z2426⟩,⟨Z3388,(R Z7694 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),Z3715,(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1106,(R Z4857 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R Z5405 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2640 116),Z6966,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z387,(R Z3895 u76 76),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4949 u78 78) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5760,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u117 Z2863 117),Z7204,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4262 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1586 91),(R (R Z5082 u84 84) u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u100 Z2276 100),Z6158,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u116 Z3105 116),(R Z7512 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4738 u76 76) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z5284,Z1779,Z1779⟩,⟨Z2446,Z6502,Z2446,Z2446⟩,⟨Z3447,(R Z7749 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z4767 u76 76) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5341 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2487,Z6606,Z2487,Z2487⟩⟩,⟨⟨Z296,Z3760,Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z4882 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5551,Z2030,Z2030⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7069,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z461,(R Z4026 u76 76),Z461,Z461⟩,⟨(R u91 Z1386 91),(R Z4986 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2207,Z5806,Z2207,Z2207⟩,⟨(R u116 Z2923 116),Z7267,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4390,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5155 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2339,Z6294,Z2339,Z2339⟩,⟨(R (R Z3261 u125 125) u128 128),Z7558,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z4791 u76 76) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1919,(R Z5372 u90 90),Z1919,Z1919⟩,⟨(R u121 Z2535 121),Z6698,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3823,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1189,(R (R Z4908 u78 78) u84 84),Z1189,Z1189⟩,⟨Z2070,Z5617,Z2070,Z2070⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7096,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4084 u78 78),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1490,(R Z5026 u78 78),Z1490,Z1490⟩,⟨Z2234,Z5856,Z2234,Z2234⟩,⟨(R u121 Z2961 121),Z7402,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z770,Z4568,Z770,Z770⟩,⟨(R u65 Z1701 65),(R Z5197 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2407,Z6366,Z2407,Z2407⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z4827 u76 76),Z1076,Z1076⟩,⟨Z1963,(R Z5390 u90 90),Z1963,Z1963⟩,⟨Z2596,Z6900,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3861,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1224,(R Z4934 u78 78),Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z5710,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2843,Z7163,Z2843,Z2843⟩⟩,⟨⟨Z599,(R Z4170 u84 84),Z599,Z599⟩,⟨Z1553,(R Z5066 u84 84),Z1553,Z1553⟩,⟨Z2255,Z6110,Z2255,Z2255⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7479,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z809 u76 76),Z4666,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1749 100),Z5239,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2430,Z6434,Z2430,Z2430⟩,⟨Z3415,Z7714,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3725,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z4861 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1992 7),(R Z5410 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2645 116),(R Z6996 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3967,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R Z4968 u78 78),Z1296,Z1296⟩,⟨Z2167,Z5774,Z2167,Z2167⟩,⟨Z2868,Z7211,Z2868,Z2868⟩⟩,⟨⟨Z654,(R Z4276 u90 90),Z654,Z654⟩,⟨(R u91 Z1591 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2291 u76 76),Z6182,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3204 126),Z7518,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4743 u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5297,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2451,Z6518,Z2451,Z2451⟩,⟨Z3471,(R Z7759 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z4774 u76 76),Z924,Z924⟩,⟨Z1873,(R Z5345 u90 90),Z1873,Z1873⟩,⟨Z2498,Z6626,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z305 7),Z3776,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z4887 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u36 36),Z5557,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2749 117),Z7079,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4046 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u91 Z1390 91),(R Z5011 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4414,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5166 u84 84),Z1659,Z1659⟩,⟨(R Z2346 u125 125),(R Z6310 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R (R Z4796 u76 76) u90 90),Z1044,Z1044⟩,⟨Z1931,(R Z5376 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3827,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R (R Z4915 u78 78) u84 84),Z1197,Z1197⟩,⟨(R u100 Z2074 100),Z5625,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2812 126),Z7113,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4114 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5035 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7410,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z776,Z4594,Z776,Z776⟩,⟨Z1712,(R Z5201 u90 90),Z1712,Z1712⟩,⟨Z2412,Z6382,Z2412,Z2412⟩,⟨Z3375,Z7615,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z4831 u76 76),Z1082,Z1082⟩,⟨Z1971,(R Z5395 u90 90),Z1971,Z1971⟩,⟨Z2611,(R Z6922 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),(R (R Z4939 u78 78) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2851 u53 53),Z7188,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z621,(R Z4190 u90 90),Z621,Z621⟩,⟨(R Z1578 u27 27),(R Z5072 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2266 u36 36),Z6126,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u121 Z3058 121),(R Z7491 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4686,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),Z5266,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2434,(R Z6454 u28 28),Z2434,Z2434⟩,⟨Z3427,Z7724,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R Z4866 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z5510,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2649 116),Z7040,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3979 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1370 91),(R Z4972 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2177,Z5782,Z2177,Z2177⟩,⟨Z2888,(R Z7217 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z663,(R Z4290 u90 90),Z663,Z663⟩,⟨(R u91 Z1597 91),(R Z5113 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6202,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3211,(R Z7524 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z877,(R (R Z4748 u76 76) u78 78),Z877,Z877⟩,⟨(R u100 Z1793 100),Z5306,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2459,(R Z6538 u28 28),Z2459,Z2459⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z942 u3 3) u27 27),(R Z4779 u76 76),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R Z1897 u53 53),(R Z5350 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2505 u128 128),Z6650,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3783,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z4893 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z5570,Z2058,Z2058⟩,⟨(R u117 Z2761 117),Z7086,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4059 u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1427 91),(R Z5015 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2223,Z5827,Z2223,Z2223⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7302,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z745 71),Z4462,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z5176 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2382 126),Z6330,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,Z7583,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z4815 u76 76),Z1051,Z1051⟩,⟨Z1951,(R Z5381 u90 90),Z1951,Z1951⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),Z3831,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R Z4924 u78 78),Z1205,Z1205⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u126 Z2818 126),(R Z7132 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4136 u84 84),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5041 u78 78),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2242,(R Z6062 u28 28),Z2242,Z2242⟩,⟨(R u57 Z3019 57),Z7419,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z782,Z4616,Z782,Z782⟩,⟨(R Z1734 u36 36),(R Z5206 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2420,Z6402,Z2420,Z2420⟩,⟨Z3382,Z7627,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3707,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u30 Z1090 30),(R Z4837 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1975,(R Z5400 u90 90),Z1975,Z1975⟩,⟨Z2630,Z6941,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z4944 u78 78) u90 90),Z1235,Z1235⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R u117 Z2855 117),Z7198,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z641,Z4230,Z641,Z641⟩,⟨Z1582,(R (R Z5078 u84 84) u90 90),Z1582,Z1582⟩,⟨(R u100 Z2270 100),Z6142,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7498,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5275,Z1757,Z1757⟩,⟨Z2439,Z6482,Z2439,Z2439⟩,⟨Z3441,(R Z7742 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z269,Z3752,Z269,Z269⟩,⟨Z1129,(R Z4870 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5518,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2656,Z7049,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z431 65),(R Z3998 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),(R Z4977 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2187,Z5794,Z2187,Z2187⟩,⟨(R (R Z2903 u52 52) u64 64),Z7241,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4304 u90 90),Z705,Z705⟩,⟨(R u30 Z1608 30),(R Z5126 u84 84),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2323,Z6218,Z2323,Z2323⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7530 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z887,(R (R (R Z4752 u76 76) u84 84) u90 90),Z887,Z887⟩,⟨(R u100 Z1845 100),(R Z5331 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6554 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3501,Z7831,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38162 ok38162)
