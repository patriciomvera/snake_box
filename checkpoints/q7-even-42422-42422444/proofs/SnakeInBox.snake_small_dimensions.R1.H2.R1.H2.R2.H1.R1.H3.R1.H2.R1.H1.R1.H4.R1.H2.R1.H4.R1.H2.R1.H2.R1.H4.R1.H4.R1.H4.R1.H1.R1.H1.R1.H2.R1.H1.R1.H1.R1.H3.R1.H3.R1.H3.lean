import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s39048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 3691307043) (lf 1080976068271767576) (lf 3691307043) (lf 3691307043)) (node (lf 99740291179273090748661770) (lf 136352864600136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394310) (lf 6494001588452941152268) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1663115) (lf 3441003) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 109961632350236) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1117010363385905238) (lf 5839167571) (lf 5839167571)) (node (lf 7315742765) (lf 7231844335302459260950) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190542357) (lf 900814492802809900) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 48934106505241) (lf 792721503199559712) (lf 48934106505241) (lf 48934106505241)) (node (lf 974899) (lf 7010555472807673069606) (lf 974899) (lf 974899))) (node (node (lf 88521223397517) (lf 15435874315) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 8633995066380284166208) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245099679) (lf 7231871349203642138632) (lf 122610245099679) (lf 122610245099679)) (lf 3514795))) (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 7046832137) (lf 14362001432) (lf 7046832137) (lf 7046832137)) (node (lf 12249124504285601153092) (lf 1035940071327137868) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528037642341) (lf 720658405899026452) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 963856088607408156) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 8855491117547673960538) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906480301) (lf 7305793441184017317910) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782210711) (lf 12214919222) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806208975238779502624) (lf 1080958476085887020) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1117012018962530504) (lf 999906877670932548) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 8121147479) (lf 8781650069469870669862) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596059) (lf 954848888546885656) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1053947873035288640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1117021358502264856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803301) (lf 999887084514967572) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 8855491083462813499420) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 8855473108646722584676) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407411994799) (lf 8560036932408750424090) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330573015638421454868) (lf 13422911560) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13624713411) (lf 7379562420672666271798) (lf 13624713411) (lf 13624713411)) (node (lf 122610245001371) (lf 891787497707831304) (lf 122610245001371) (lf 122610245001371)) (node (lf 1693419988130267224) (lf 7305793463174249873470) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 35736342732825) (lf 1080958476085461016) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418583777348) (lf 675616911396077580) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3244315))) (node (node (node (lf 4899086345) (lf 3408225) (lf 4899086345) (lf 4899086345)) (node (lf 11879686285) (lf 7896071240443822080028) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 14227865684) (lf 16040714439) (lf 16040714439)) (node (lf 109412288167125515646877738) (lf 1044939574134423572) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879456909) (lf 126452897726488) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220062870) (lf 105564659515436) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 136355146301546) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074417) (lf 7305766425083811184672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698143899) (lf 14362435670) (lf 14698143899) (lf 14698143899)) (node (lf 46734143692805) (lf 117659958689846) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241820701) (lf 8781325793804024987656) (lf 6241820701) (lf 6241820701)) (node (lf 761917) (lf 8781650096957661364312) (lf 761917) (lf 761917))) (node (node (lf 1335331) (lf 12885426200) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 1117002666804510792) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407277777123) (lf 7231799293808627335180) (lf 131407277777123) (lf 131407277777123)) (lf 3424553)))) (node (node (node (node (lf 548875) (lf 3309887) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 1026937269984591896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8855392030659290234956) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 3211631) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 8412634117704157593628) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 126458199326806) (lf 14698586323) (lf 14698586323)) (node (lf 7315693645) (lf 8560009908611962896406) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981046450943836164) (lf 94564442800139) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575607) (lf 8486457131592242069548) (lf 12953575607) (lf 12953575607)) (node (lf 53332287332377) (lf 792724801734443046) (lf 53332287332377) (lf 53332287332377)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059))) (node (node (lf 87971467575436) (lf 16107233392) (lf 87971467575436) (lf 87971467575436)) (node (lf 7822338331541218279556) (lf 7896161332227578953792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610177917086) (lf 8560036922513145774088) (lf 122610177917086) (lf 122610177917086)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 162734700625928) (lf 126450683084824) (lf 162734700625928) (lf 162734700625928)) (node (lf 13758980293) (lf 13690994764) (lf 13758980293) (lf 13758980293)) (node (lf 8121032805) (lf 909809593067159572) (lf 8121032805) (lf 8121032805))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 8412697168098940895260) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 136354072559706) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856929839) (lf 8560181045397803286550) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386419851398) (lf 963875882433953856) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575585) (lf 8855464070661142249516) (lf 12953575585) (lf 12953575585)) (node (lf 136354006221000) (lf 5903588682303826657288) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986667575) (lf 7305793455477668479024) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 1035913683047514136) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 125357211287616) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789603) (lf 8560172030501967134728) (lf 15369789603) (lf 15369789603)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 7084324429206577840156) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731147) (lf 8634040113371674230868) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621465828) (lf 891803990382395412) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695903) (lf 94560952975371) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 136349911810076) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110882003) (lf 9150639028225121796196) (lf 122610110882003) (lf 122610110882003)) (node (lf 1080995317645164718) (lf 8560262112390119358490) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 13690830859) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 7822320307239519846454) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253801626) (lf 1044909887320129544) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141303956185305) (lf 7969885260326791331908) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 87045020344130017658339344) (lf 954863182198259736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745221) (lf 8634031099575349706824) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 765688905285664780) (lf 15906709733) (lf 15906709733)) (lf 3440925))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 8633941003393546321948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174932169) (lf 8855473099850629562452) (lf 16174932169) (lf 16174932169)) (node (lf 131407411962027) (lf 972886377069330452) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187977) (lf 1105944) (lf 1187977) (lf 1187977)) (node (lf 2040001) (lf 8412616112101741101100) (lf 2040001) (lf 2040001)) (node (lf 9076770979996205891734) (lf 693631316683603980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057856689) (lf 8191237162221244547104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236565) (lf 14630469643) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 8855464076158700388406) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853149) (lf 8559982879317617229832) (lf 14832853149) (lf 14832853149)) (lf 1941725)) (node (node (lf 1859747) (lf 981894675969933336) (lf 1859747) (lf 1859747)) (node (lf 13490495625) (lf 8855464086054305038408) (lf 13490495625) (lf 13490495625)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1117009263874179096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 9150548943038434689100) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500755045) (lf 7305703363693911605260) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 112160655638556) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 136353804124246) (lf 14430134467) (lf 14430134467)) (node (lf 15906726117) (lf 7969741119849947774998) (lf 15906726117) (lf 15906726117))) (node (node (lf 84022336846697872777953286) (lf 11543830572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 116559775957036) (lf 12819292335) (lf 12819292335)) (node (lf 66526963769417) (lf 882798993707925546) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 8560172046994641551398) (lf 2023635) (lf 2023635))) (node (node (lf 120957017759884) (lf 16644104312) (lf 120957017759884) (lf 120957017759884)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401457348696) (lf 7231916385199915925512) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1035953265466703896) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 9150611993433217990732) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161865) (lf 747682203089190932) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1026906483659112476) (lf 132504104607917) (lf 132504104607917)) (node (lf 120960776315090) (lf 1080990361923141728) (lf 120960776315090) (lf 120960776315090)) (node (lf 13503521126143398363182) (lf 8781623039076013375510) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48929945346069) (lf 963880280480464968) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460897) (lf 8855473077860397006892) (lf 12953460897) (lf 12953460897)) (node (lf 104576584825608357357961290) (lf 7969624018563054534664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 8191246178216592326704) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 10469212184) (lf 10671579287) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 9150666030031676768320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772442819) (lf 8560181037701221892104) (lf 15772442819) (lf 15772442819)) (lf 3277079))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 8633850931400998748188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695947) (lf 8634058127770183745620) (lf 1695947) (lf 1695947)) (node (lf 1117024664621449416) (lf 909820588183601172) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1140957193) (lf 109960491499544) (lf 1140957193) (lf 1140957193)) (node (lf 12819292327) (lf 100067101294636) (lf 12819292327) (lf 12819292327)) (node (lf 135804653084887) (lf 136354743648356) (lf 135804653084887) (lf 135804653084887)) (node (lf 1657386792662171752) (lf 8191102054232423186464) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (node (lf 8338874188302428700867) (lf 9150485880549023481910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321755) (lf 6124994647185017716744) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315186392) (lf 8560289157077627813956) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 106113677910173) (lf 900825483422728216) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101532535098123534344) (lf 8634040106774604464200) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1892455) (lf 891789696731086860) (lf 1892455) (lf 1892455)) (lf 3211553))) (node (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 7527172387765978988572) (lf 4228259887) (lf 4228259887)) (node (lf 16174882961) (lf 131955623329876) (lf 16174882961) (lf 16174882961)) (node (lf 1071986469458690218) (lf 1044953867785797652) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1204243) (lf 954848891969896476) (lf 1204243) (lf 1204243)) (node (lf 1556634) (lf 9150485875051465343020) (lf 1556634) (lf 1556634)) (node (lf 53332287348821) (lf 882782501033508876) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175145137) (lf 8560181050895361425440) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537051025421) (lf 1106016) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377182403) (lf 9150666024534118629430) (lf 125908377182403) (lf 125908377182403)) (node (lf 995415378645057692) (lf 7305631303900850290696) (lf 995415378645057692) (lf 995415378645057692)) (lf 17248952513)) (node (node (lf 1417379) (lf 1053952271081603096) (lf 1417379) (lf 1417379)) (node (lf 14564270217) (lf 8855473093253559795784) (lf 14564270217) (lf 14564270217)) (node (lf 128108608413863) (lf 7969687071156861091852) (lf 128108608413863) (lf 128108608413863)) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1035945568885194776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 8634058123372137234508) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161895) (lf 8560181039900245147660) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703087) (lf 8634031075386093895708) (lf 7583703087) (lf 7583703087)) (node (lf 8043744303020015894674) (lf 14630518874) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177933) (lf 7305703369191469744150) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546408279781031942) (lf 963870384875814966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356260897) (lf 8634058105779951190060) (lf 35738356260897) (lf 35738356260897)) (node (lf 119311441764553) (lf 1071953476190060592) (lf 119311441764553) (lf 119311441764553)) (node (lf 958565) (lf 8560199068592405823526) (lf 958565) (lf 958565))) (node (node (lf 4228128799) (lf 819740897712504856) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 981890278326222912) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401323098144) (lf 8560081958509419560968) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 15301640216) (lf 15772000427) (lf 15772000427)) (node (lf 13758931085) (lf 8855491109851092566092) (lf 13758931085) (lf 13758931085)) (node (lf 128108608659657) (lf 792721498568917012) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 10469769244) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 15704342624) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 7231844337501482516506) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143619751945) (lf 1117002667811340360) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 128654404042796) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350219) (lf 720650709317615624) (lf 122610379350219) (lf 122610379350219)) (node (lf 2039929) (lf 8191327243009885143088) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 954857684640038936) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 8412634141893413404744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280644) (lf 8560262102494514708488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490073))) (node (node (node (lf 1630343) (lf 3539291) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 8855256896282189807644) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1035944469373648980) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 909823886718533652) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 119855827861528) (lf 3288473609) (lf 3288473609)) (node (lf 16577388711) (lf 864785692898099244) (lf 16577388711) (lf 16577388711)) (node (lf 122609976631495) (lf 131956831289446) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107241) (lf 7305703374689027883040) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407060603027) (lf 1035945571099918422) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 7453160220494521352200) (lf 6510321749) (lf 6510321749)) (node (lf 1007709) (lf 8560289158177139441734) (lf 1007709) (lf 1007709))) (node (node (lf 105563922088092) (lf 105559559241752) (lf 105563922088092) (lf 105563922088092)) (node (lf 110514274869385) (lf 9150566955237920948296) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808365639) (lf 1044912086343385100) (lf 61029808365639) (lf 61029808365639)) (lf 3227943))) (node (node (node (lf 614411) (lf 3359079) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8412616103305648078876) (lf 7449468971) (lf 7449468971)) (node (lf 131955221430416) (lf 9150566962934502342742) (lf 131955221430416) (lf 131955221430416)) (node (lf 1941613) (lf 7231817313704694988822) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 10469212167) (lf 10403111059) (lf 10403111059)) (node (lf 4362575917) (lf 918828888426643500) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 96765278027796) (lf 53332287348809) (lf 53332287348809)) (node (lf 958547) (lf 8560262115688654241824) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 15301927012) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377215173) (lf 7896107289032050409536) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690034719) (lf 8560009900915381501960) (lf 53332690034719) (lf 53332690034719)) (lf 3318163)) (node (node (lf 1876141) (lf 954875276826345496) (lf 1876141) (lf 1876141)) (node (lf 1663051) (lf 9150639012831959007304) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 7305631306099873546252) (lf 135805726941383) (lf 135805726941383)) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3195197) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 13690830872) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385788735498) (lf 954875277631717452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394278) (lf 7305658327697637818380) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 7822338307344378200092) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 14362083414) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 7305631311597431685142) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182728842672787832836) (lf 918828887084204043) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11732417495893667069982) (lf 9150503889449974857772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882073) (lf 792721503602212896) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007715) (lf 7305703377987562766374) (lf 1007715) (lf 1007715))) (node (node (lf 121506840682651) (lf 15704580202) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311429) (lf 8855355995265201438784) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610177982670) (lf 7305658325498614562824) (lf 122610177982670) (lf 122610177982670)) (lf 3547567))) (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 162734700625958) (lf 1053962166686400536) (lf 162734700625958) (lf 162734700625958)) (node (lf 12249124504285601153036) (lf 1053954470105055308) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129454227529) (lf 747680004065902612) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583834161) (lf 9150548916650155622428) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726246480931749908) (lf 9150639022727563657306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1957999) (lf 7453367393773962166294) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 12214255627) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047604256) (lf 1116987273641721900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 119311374647496) (lf 630578715964833800) (lf 119311374647496) (lf 119311374647496)) (node (lf 8121147447) (lf 8560199070791429079082) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 963856087935844376) (lf 4228112407) (lf 4228112407)) (node (lf 113812943986883) (lf 1080969471202164800) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023779) (lf 8560145008904202862600) (lf 15504023779) (lf 15504023779)) (lf 3326223))) (node (node (node (lf 1155205) (lf 3473749) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 15704342552) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 1044923081459761172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 34638307680279) (lf 9150638988642703196188) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 9150621013826612281444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796814) (lf 8560081968405024210970) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573011789929414664) (lf 981896878281670732) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14161584323) (lf 864791190456238134) (lf 14161584323) (lf 14161584323)) (node (lf 120410684874907) (lf 909801896485748744) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018103) (lf 8560172060188781084734) (lf 17249018103) (lf 17249018103))) (node (node (lf 53328528777241) (lf 1116987273641295896) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745223) (lf 7896161336625625464904) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474425541) (lf 693631310173995020) (lf 128108474425541) (lf 128108474425541)) (lf 3293467))) (node (node (node (lf 4899151881) (lf 3440993) (lf 4899151881) (lf 4899151881)) (node (lf 15906250925) (lf 8043645193033766928412) (lf 15906250925) (lf 15906250925)) (node (lf 16040845519) (lf 8855464092651374805076) (lf 16040845519) (lf 16040845519)) (node (lf 109412288176132714901618730) (lf 891820483057057812) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187981) (lf 131950455947288) (lf 1187981) (lf 1187981)) (node (lf 1581239) (lf 7527172396562072010796) (lf 1581239) (lf 1581239)) (node (lf 9076798002144061571270) (lf 136355548954736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952559) (lf 8560145022098342395936) (lf 17248952559) (lf 17248952559))) (node (node (lf 14698111123) (lf 119856096346202) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 119858981978166) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 5903651732698609958920) (lf 6241755165) (lf 6241755165)) (node (lf 14020074998952721350716) (lf 8781695132953935151192) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2886000675) (lf 918844280247222296) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 13422559304) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608643271) (lf 7453160222693544607756) (lf 128108608643271) (lf 128108608643271)) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 1035944469373550616) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206375243971) (lf 9150539935839179931724) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 7969759128750899150860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 8486421093999130017820) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 128657222615126) (lf 14295916739) (lf 14295916739)) (node (lf 7315693613) (lf 6494001593950499291158) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981046451145187332) (lf 1080958476085461003) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953575599) (lf 8634031084182186917932) (lf 12953575599) (lf 12953575599)) (node (lf 66526426865737) (lf 792724802137096230) (lf 66526426865737) (lf 66526426865737)) (node (lf 679987) (lf 8560145025396877279270) (lf 679987) (lf 679987))) (node (node (lf 120957017759898) (lf 16107044875) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412634141899923931268) (lf 954868680561950784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122609909481630) (lf 7305676339897124077576) (lf 122609909481630) (lf 122609909481630)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 131948912312344) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 8486529206778466173004) (lf 14832738507) (lf 14832738507)) (node (lf 7047258185) (lf 972859988789870612) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 3473785) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 8855419025868775440412) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785989) (lf 1035953265466703968) (lf 121510330785989) (lf 121510330785989)) (node (lf 61030076833839) (lf 8191264178321450680342) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026205551422750854) (lf 12886007872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17248559295) (lf 9150611975841031946284) (lf 17248559295) (lf 17248559295)) (node (lf 136354006204616) (lf 6124949611188743929864) (lf 136354006204616) (lf 136354006204616)) (node (lf 16712130791) (lf 7969876242132420296752) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 1053928081825431576) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 126456722931776) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772475619) (lf 7453376393276635529224) (lf 15772475619) (lf 15772475619)) (lf 3162391))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 11068316686594672508940) (lf 7379472334386467536924) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989319) (lf 8855401042256591503444) (lf 6375989319) (lf 6375989319)) (node (lf 1080992019110461640) (lf 972868784883023892) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1695919) (lf 100064618266648) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 7379517379178834346028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 128658162139236) (lf 119311441748167) (lf 119311441748167)) (node (lf 1076488969238724782) (lf 6494001599448057430048) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10404098780955983101962) (lf 13691347020) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235342531) (lf 7896107283534492270646) (lf 15235342531) (lf 15235342531)) (node (lf 990912328639266970) (lf 1071931485487005704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018089) (lf 8560181070686570725444) (lf 17249018089) (lf 17249018089))) (node (node (lf 87046200935750735069642768) (lf 963870381587218456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 792710503452540940) (lf 15638241477) (lf 15638241477)) (lf 3490077))) (node (node (node (lf 900799099506311300) (lf 3539297) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 16174915785) (lf 126458065109076) (lf 16174915785) (lf 16174915785)) (node (lf 131407411765419) (lf 1044943972181000212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 196619) (lf 11879587985) (lf 11879587985)) (node (lf 16644571318) (lf 8486403088396713525292) (lf 16644571318) (lf 16644571318)) (node (lf 9076798002144061472918) (lf 720652914447876108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177905) (lf 8560172043696106668064) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143888236557) (lf 14630871130) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 125356540198966) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832804045) (lf 6125039683181291503624) (lf 14832804045) (lf 14832804045)) (lf 17181802716)) (node (node (lf 11476983971) (lf 109957605818392) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 9150611991234194735176) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407277777063) (lf 7231817308207136849932) (lf 131407277777063) (lf 131407277777063)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 14227767320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 117661435084876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274597) (lf 8560081960708442816524) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 7896161312436369653788) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1026940568519573594) (lf 14430134419) (lf 14430134419)) (node (lf 15906726093) (lf 8191102048734865047574) (lf 15906726093) (lf 15906726093))) (node (node (lf 84023517438318590189256710) (lf 11543085067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 963864884700430380) (lf 12819292319) (lf 12819292319)) (node (lf 53332287234073) (lf 909823889604427824) (lf 53332287234073) (lf 53332287234073)) (node (lf 1859795) (lf 7969885243834116915238) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 16643981323) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 7305703361494888349704) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 1053967664244621336) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 125358016593996) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032777) (lf 891797393312530452) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 1053928081825988636) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551708356) (lf 15435874400) (lf 118761551708356) (lf 118761551708356)) (node (lf 13503516619794991923246) (lf 8560289131788860375062) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768329) (lf 109960223260744) (lf 18143619768329) (lf 18143619768329)) (node (lf 17248559281) (lf 126455380754476) (lf 17248559281) (lf 17248559281)) (node (lf 104576584825608357357961242) (lf 8559919828922833928200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 8560181059691454447664) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095707) (lf 864785690750451736) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 131954281152576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442787) (lf 7969903241739952013320) (lf 15772442787) (lf 15772442787)) (lf 3293463))) (node (node (node (lf 1122439) (lf 3440987) (lf 1122439) (lf 1122439)) (node (lf 11068532865973856059404) (lf 9150359765465805717532) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1695943) (lf 9150566961834990714964) (lf 1695943) (lf 1695943)) (node (lf 1925227) (lf 1044928579017981972) (lf 1925227) (lf 1925227))) (node (node (lf 2214731789) (lf 112159246352408) (lf 2214731789) (lf 2214731789)) (node (lf 12819292311) (lf 7379562415175108132908) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415303) (lf 8855491124144743727206) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510992432) (lf 8560036935707285307424) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671595675) (lf 14227767307) (lf 10671595675) (lf 10671595675)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 6493929528659879837704) (lf 6241869909) (lf 6241869909)) (node (lf 1007723) (lf 8781695121958818873412) (lf 1007723) (lf 1007723))) (node (node (lf 106113677893777) (lf 954868679756480536) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101532535098123517960) (lf 9150548940839411433544) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61029942616135) (lf 909804095509004300) (lf 61029942616135) (lf 61029942616135)) (lf 3244321))) (node (node (node (lf 106507) (lf 3457381) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 7822320292945868685340) (lf 7449485359) (lf 7449485359)) (node (lf 131955221430472) (lf 136353669906516) (lf 131955221430472) (lf 131955221430472)) (node (lf 1071986469458493610) (lf 1071975465952673812) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 981870489734168604) (lf 1543675923) (lf 1543675923)) (node (lf 12752076954) (lf 109962706092076) (lf 12752076954) (lf 12752076954)) (node (lf 48934106603593) (lf 891789700288266252) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952497) (lf 7969903254934091546656) (lf 17248952497) (lf 17248952497))) (node (node (lf 18143888187405) (lf 786443) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 131953610063926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 7453205256490795139080) (lf 1826911) (lf 1826911)) (lf 141303889133760)) (node (node (lf 15369347235) (lf 1080973869248479256) (lf 15369347235) (lf 15369347235)) (node (lf 15638012041) (lf 9150620998433449492552) (lf 15638012041) (lf 15638012041)) (node (lf 131407143526599) (lf 6125039685380314759180) (lf 131407143526599) (lf 131407143526599)) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 1053959967663112216) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 9150566957436944203852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500755017) (lf 8560199054298754662412) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 8855392004271011168284) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8855464095949909688410) (lf 1744981) (lf 1744981)) (node (lf 16175177901) (lf 7969786155846221561878) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615985488019) (lf 981884783385329718) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 8855419034664868462636) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043093) (lf 891820486613844036) (lf 136903762043093) (lf 136903762043093)) (node (lf 958549) (lf 8191327237512327004198) (lf 958549) (lf 958549))) (node (node (lf 6375612447) (lf 864776894657298456) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 119859653066816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 7231979435594699227144) (lf 1859683) (lf 1859683)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 1080990361923141656) (lf 11745452195) (lf 11745452195)) (node (lf 14832738445) (lf 9150639015030982262860) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803303) (lf 891800691847462932) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302667) (lf 3441021) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 125354795368476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 1117024657037197408) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192058063) (lf 7305631313796454940698) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48930482233365) (lf 13422362631) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 9150666019036560490540) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350171) (lf 747672307484491784) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466164312) (lf 8560262124484747264048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966841503) (lf 94564442800152) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8486421118188385828936) (lf 1646665) (lf 1646665)) (node (lf 13134604257418583777378) (lf 8781623031379431981064) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 100066027552796) (lf 11611234445) (lf 11611234445)) (node (lf 14966972619) (lf 1053958868151566420) (lf 14966972619) (lf 14966972619)) (node (lf 109412288176133265261609034) (lf 972874282441244692) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288604689) (lf 9060483096) (lf 3288604689) (lf 3288604689)) (node (lf 16577388695) (lf 8412580083304722071596) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631447) (lf 136354877866086) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175194349) (lf 7969786161343779700768) (lf 16175194349) (lf 16175194349))) (node (node (lf 14698127515) (lf 1117010364392734806) (lf 14698127515) (lf 14698127515)) (node (lf 55530505183301) (lf 9150539923744552026166) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321741) (lf 7969669054559328321544) (lf 6510321741) (lf 6510321741)) (node (lf 1007677) (lf 8781650087062056714310) (lf 1007677) (lf 1007677))) (node (node (lf 864779649745649808) (lf 1026926274868150296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 119860189937736) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 1071933684510261260) (lf 61029808136231) (lf 61029808136231)) (lf 3260711))) (node (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 8486403079600620503068) (lf 4228243495) (lf 4228243495)) (node (lf 131955221397648) (lf 119861129461846) (lf 131955221397648) (lf 131955221397648)) (node (lf 7584194667) (lf 7305604289999667413014) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161207443) (lf 10470088732) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 8412634126500250615852) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769431) (lf 747680009770287126) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007735) (lf 8781623044573571514400) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 15301640203) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853765) (lf 900825485033406528) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690001951) (lf 8781370829800298774536) (lf 53332690001951) (lf 53332690001951)) (lf 3350935)) (node (node (lf 1876101) (lf 112156629106712) (lf 1876101) (lf 1876101)) (node (lf 58829979623499) (lf 128656283091016) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 7453205258689818394636) (lf 135805726941351) (lf 135805726941351)) (lf 3309873))))) (node (node (node (node (node (lf 155659) (lf 3309885) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 963886874261880856) (lf 6912663591) (lf 6912663591)) (node (lf 120410416455883) (lf 8486457149184428113996) (lf 120410416455883) (lf 120410416455883)) (node (lf 8781695141208057757862) (lf 7969741114352389636108) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42334217805837) (lf 3506539) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 8043699236229295472668) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8855464093750886432854) (lf 6107619411) (lf 6107619411)) (node (lf 7584194637) (lf 7969714098252183502870) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980732527781374738436) (lf 954857684640038923) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893667069982) (lf 112161729380396) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287332425) (lf 909815093511405600) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007699) (lf 7969786164642314584102) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230797) (lf 15704342539) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 9150503900445091135552) (lf 125908377182341) (lf 125908377182341)) (node (lf 1004422578034032798) (lf 7969741112153366380552) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178761))) (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 162734700544008) (lf 14630469656) (lf 162734700544008) (lf 162734700544008)) (node (lf 100344827939107644646129676) (lf 1080976068271931468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161893) (lf 792716001010696212) (lf 7584161893) (lf 7584161893))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703057) (lf 117658213859356) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400518164) (lf 128657491050586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856929895) (lf 8560172038198548529174) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963857191810515078) (lf 900825487650652224) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187618913386528) (lf 11543511084) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136354006221012) (lf 5534653800828964536328) (lf 136354006221012) (lf 136354006221012)) (node (lf 7986798679) (lf 8560262121186212380714) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 85768349646872) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 12885688384) (lf 118210990497987) (lf 118210990497987)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 16107044888) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 963886874932985940) (lf 5302214727) (lf 5302214727)) (node (lf 136904835899593) (lf 792724797103849492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695879) (lf 9059893259) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 128653330300956) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 126459138850916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1080995317913796782) (lf 7305793443383040573466) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10330573015638421454856) (lf 112159514951756) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235326147) (lf 105565330604086) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867210) (lf 972852292208459784) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16712130793) (lf 8560181067388035842110) (lf 16712130793) (lf 16712130793))) (node (node (lf 53330676293661) (lf 11543085080) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 954873078608461896) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241507) (lf 720652908340871180) (lf 15638241507) (lf 15638241507)) (lf 3375389))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 864776896805077020) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214409) (lf 9150611997831264501844) (lf 13893214409) (lf 13893214409)) (node (lf 131407546245347) (lf 972885277557686292) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10805715081) (lf 131948911722507) (lf 10805715081) (lf 10805715081)) (node (lf 2039991) (lf 7822320301741961707564) (lf 2039991) (lf 2039991)) (node (lf 8191327264458147414166) (lf 1044909888595886088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194289) (lf 7305793446681575456800) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043492070650799079562) (lf 1117012563415990362) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 1116992771199860790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853205) (lf 7305604282303086018568) (lf 14832853205) (lf 14832853205)) (node (lf 2105581) (lf 8781695136252470034526) (lf 2105581) (lf 2105581))) (node (node (lf 1368227) (lf 954873077803057176) (lf 1368227) (lf 1368227)) (node (lf 14564270277) (lf 8486529204579442917448) (lf 14564270277) (lf 14564270277)) (node (lf 128108608643239) (lf 8559964867118130970636) (lf 128108608643239) (lf 128108608643239)) (lf 3522857)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 1053958868151468056) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 116561923440716) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 8191120057635816423436) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 3309935) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040452267) (lf 8633995046589074866204) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 9150666042126304673878) (lf 14295916691) (lf 14295916691)) (node (lf 7315497005) (lf 7231871356900223533078) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 8855392013067104190508) (lf 12953575583) (lf 12953575583)) (node (lf 48933972287513) (lf 882796794684669990) (lf 48933972287513) (lf 48933972287513)) (node (lf 111830139851395718072385586) (lf 7305793449980110340134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489084556) (lf 16107266160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 8634031095177303195712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1004422578034032798) (lf 7969759126551875895304) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 136347495694360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906480331) (lf 8634103159368411021388) (lf 15906480331) (lf 15906480331)) (node (lf 66528037642313) (lf 999881586956746772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647199) (lf 3506553) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 9150566931048665137180) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237829) (lf 1080989262411497568) (lf 121510599237829) (lf 121510599237829)) (node (lf 110620845065368920025317422) (lf 8191327228716233981974) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768341) (lf 12885426187) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691323553) (lf 125355869110316) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794139) (lf 6493884492663606050824) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 8560172052492199690288) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112095) (lf 1080949679992307736) (lf 12819112095) (lf 12819112095)) (node (lf 127008023060679) (lf 9150639008433912496192) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 7969885227341442498568) (lf 15504007363) (lf 15504007363)) (lf 3211543))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 11068532865974057410602) (lf 7527046286976412385308) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731143) (lf 9150548947436481200212) (lf 7449731143) (lf 7449731143)) (node (lf 1117020816129425608) (lf 1044926379994693652) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600842271574581133446) (lf 105557411430411) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 819749696624312364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 9150666049822886068324) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 7305658338692754096160) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 8486403093894271664182) (lf 14161633475) (lf 14161633475)) (node (lf 999919527894007962) (lf 5682272789415183171592) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018073) (lf 8191327254005001420868) (lf 17249018073) (lf 17249018073))) (node (node (lf 87046201075363972919787536) (lf 1026920777309929496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 116561655005256) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 855760899175251980) (lf 15906676933) (lf 15906676933)) (lf 3522845))) (node (node (node (lf 109960357789828) (lf 3375461) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 9150449837458353291292) (lf 3288719403) (lf 3288719403)) (node (lf 13758963857) (lf 9150639019429028773972) (lf 13758963857) (lf 13758963857)) (node (lf 129207851638955) (lf 1044946171204288532) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1319057) (lf 774704900767711243) (lf 1319057) (lf 1319057)) (node (lf 12819194011) (lf 8633977040986658373676) (lf 12819194011) (lf 12819194011)) (node (lf 9076798001593970114710) (lf 747674512212148236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952553) (lf 7453376406470775062560) (lf 17248952553) (lf 17248952553))) (node (node (lf 33537319477275) (lf 126452897726560) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289283) (lf 126456051843126) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832803997) (lf 6493974564656153624584) (lf 14832803997) (lf 14832803997)) (lf 17249018097)) (node (node (lf 15235080355) (lf 1026930672914726936) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 125357748158536) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805324288199) (lf 7305604284502109274124) (lf 135805324288199) (lf 135805324288199)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 117654187327512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 981896875395989580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 7305793435686459179020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 954848889352650780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1080983764853325914) (lf 14698569923) (lf 14698569923)) (node (lf 15906726061) (lf 8560036930209727168534) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546404981246148614) (lf 864791193073483830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864796144030826654) (lf 117659287601196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526963769369) (lf 972874284790382640) (lf 66526963769369) (lf 66526963769369)) (node (lf 16510632146) (lf 8191246172719034187814) (lf 16510632146) (lf 16510632146))) (node (node (lf 2214846491) (lf 16644137080) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 963875879816708160) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457348640) (lf 7969786148149640167432) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 1080989262411497496) (lf 11611234467) (lf 11611234467)) (node (lf 14832738501) (lf 8634112166567665778764) (lf 14832738501) (lf 14832738501)) (node (lf 132506789404901) (lf 972862187813158932) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302673) (lf 3375485) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 1080949679992864796) (lf 132504104607889) (lf 132504104607889)) (node (lf 120960574963908) (lf 1080992560946430048) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507192090855) (lf 8781695096670051434518) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48930482233367) (lf 109960491696200) (lf 48930482233367) (lf 48930482233367)) (node (lf 17248559265) (lf 8855491092258906521644) (lf 17248559265) (lf 17248559265)) (node (lf 104576584825608357357895706) (lf 675614712372822024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 7969903263730184568880) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579355) (lf 900814488306286616) (lf 14966579355) (lf 14966579355)) (node (lf 8486466154191170060422) (lf 136352327729216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8634112179769926238370) (lf 8560199052099731406856) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3473755) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410572) (lf 94568469331996) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1827023) (lf 119860995244116) (lf 1827023) (lf 1827023)) (node (lf 61030211084363) (lf 882802288551657492) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288473613) (lf 116557292929048) (lf 3288473613) (lf 3288473613)) (node (lf 16577454263) (lf 7527136367765052981292) (lf 16577454263) (lf 16577454263)) (node (lf 119311441649815) (lf 128658296356966) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662171696) (lf 7305676353091263610912) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 120407194837147) (lf 117656804655190) (lf 120407194837147) (lf 120407194837147)) (node (lf 42336097181763) (lf 8412634131997808754742) (lf 42336097181763) (lf 42336097181763)) (node (lf 6241869901) (lf 7231799291609604079624) (lf 6241869901) (lf 6241869901)) (node (lf 1007707) (lf 8191327255104513048646) (lf 1007707) (lf 1007707))) (node (node (lf 864779649745649808) (lf 963875879145439256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512069) (lf 117661166649416) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616103) (lf 972854491231715340) (lf 61029942616103) (lf 61029942616103)) (lf 3277089))) (node (node (node (lf 221195) (lf 3506533) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 7896107269240841109532) (lf 3154468903) (lf 3154468903)) (node (lf 113263389507728) (lf 981902372954128470) (lf 113263389507728) (lf 113263389507728)) (node (lf 1062978719843958954) (lf 1044957166320730132) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812111379) (lf 1035913685262712860) (lf 1812111379) (lf 1812111379)) (node (lf 1392794) (lf 7822338316140471222316) (lf 1392794) (lf 1392794)) (node (lf 66526426882133) (lf 972854493581082636) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445818464107210014896) (lf 8560199065293870940192) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33537319477269) (lf 1035953267681312868) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907840344261) (lf 136351656640566) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690034775) (lf 7969714090555602108424) (lf 53332690034775) (lf 53332690034775)) (lf 3195139)) (node (node (lf 1876131) (lf 1117002666804314136) (lf 1876131) (lf 1876131)) (node (lf 128107668906121) (lf 126457259802696) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407143526567) (lf 6272613637970259607564) (lf 131407143526567) (lf 131407143526567)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 7046832167) (lf 1080981565829988376) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 119860458373196) (lf 1679437) (lf 1679437)) (node (lf 8121032807) (lf 8191327223218675843084) (lf 8121032807) (lf 8121032807))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 9150539909450900865052) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 125358956118106) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676941) (lf 8191147084731138834454) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532435) (lf 100064618610742) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 119858310889516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762043081) (lf 909834885123358788) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 8560262118987189125158) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 900805692213133336) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1026926274868412480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 7305766411889671651336) (lf 6913040483) (lf 6913040483)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 15435874328) (lf 15772016811) (lf 15772016811)) (node (lf 15906480269) (lf 128656551526476) (lf 15906480269) (lf 15906480269)) (node (lf 132506789404873) (lf 909815090625380372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1433739) (lf 3473789) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880016) (lf 8855473069064303984668) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775720983) (lf 16107044960) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192058031) (lf 7969714100451206758426) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945329673) (lf 13422878792) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 131952938975276) (lf 5033746499) (lf 5033746499)) (node (lf 121510733373595) (lf 792708304429285384) (lf 121510733373595) (lf 121510733373595)) (node (lf 1693419988264583272) (lf 8560289146082511536176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8191210140627843104918) (lf 1026915279751708696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 8633995070778330677320) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604255219359170628) (lf 8560289124092278980616) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162395))) (node (node (node (lf 4899020805) (lf 3318163) (lf 4899020805) (lf 4899020805)) (node (lf 15906218155) (lf 7379562406379015110684) (lf 15906218155) (lf 15906218155)) (node (lf 16040714443) (lf 1080980466318442580) (lf 16040714443) (lf 16040714443)) (node (lf 109412288176133265261609002) (lf 999895880608120852) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 9328918552) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 8633941012189639344172) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 9150666053121420951658) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363561) (lf 8191147090228696973344) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579283) (lf 14362402902) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181701) (lf 116560447045686) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510321693) (lf 8191029983444245594120) (lf 6510321693) (lf 6510321693)) (node (lf 893021) (lf 8560262138778398425162) (lf 893021) (lf 893021))) (node (node (lf 105563922088080) (lf 1035933474257109016) (lf 105563922088080) (lf 105563922088080)) (node (lf 15638012103) (lf 1035937872303882312) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 5903633720499123699724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863))) (node (node (node (lf 1269899) (lf 3359083) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8633977032190565351452) (lf 7449468967) (lf 7449468967)) (node (lf 131955087179920) (lf 1026938369496318038) (lf 131955087179920) (lf 131955087179920)) (node (lf 7315742821) (lf 6125039690877872898070) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161240211) (lf 10469212171) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 8486421102795223040044) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348761) (lf 792716006044074006) (lf 53332287348761) (lf 53332287348761)) (node (lf 974947) (lf 8560289137286418513952) (lf 974947) (lf 974947))) (node (node (lf 85837127663781805736280084) (lf 1117019160485757030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 12913148743045081579550) (lf 6494001586253917896712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3449251)) (node (node (lf 125355869618308) (lf 1026932871938015256) (lf 125355869618308) (lf 125355869618308)) (node (lf 58829979639883) (lf 9150666034429723279432) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143297191) (lf 7969714092754625363980) (lf 131407143297191) (lf 131407143297191)) (lf 3359031))))) (node (node (node (node (node (lf 286731) (lf 3277119) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 116554675683352) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509478091) (lf 8634031101774372962380) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076843046387410583718) (lf 8560036924712169029644) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 918820092333621276) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 125358687682646) (lf 14430150867) (lf 14430150867)) (node (lf 7584194605) (lf 8191075027137100775446) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981046451145187346) (lf 981879282806915083) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1432179319744348190) (lf 954857685445673004) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 66526963769429) (lf 972865488697360416) (lf 66526963769429) (lf 66526963769429)) (node (lf 811091) (lf 8191147093527231856678) (lf 811091) (lf 811091))) (node (node (lf 121506840682637) (lf 15704612970) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610177982622) (lf 8191102041038283653128) (lf 122610177982622) (lf 122610177982622)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 1333122667527847944) (lf 125351037239320) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 12249124504285601103884) (lf 1117004865827766348) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66527500738633) (lf 891795194289242132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 139275) (lf 3424633) (lf 139275) (lf 139275)) (node (lf 91882494649641645491191824) (lf 981870487116922908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237843) (lf 131956025983066) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856929871) (lf 8191246163922941165590) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 963870385950048390) (lf 900825487919087680) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575601) (lf 8634103141776224976940) (lf 12953575601) (lf 12953575601)) (node (lf 1117012018962530504) (lf 5682227753418909384712) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 7986798647) (lf 8560145030894435418160) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 1026906483658555416) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 8855464081656258527296) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789635) (lf 7969876220142187741192) (lf 15369789635) (lf 15369789635)) (lf 3195157))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (node (lf 33538124898317) (lf 16643981336) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 8412679184486756958292) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803273) (lf 882796790993436692) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1433759) (lf 85770966892555) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 131951865233436) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511405016791359471638) (lf 8855491123045232099428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1080995317913600174) (lf 8191327230915257237530) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10330573015638421438472) (lf 13691314252) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624729795) (lf 7527172402059630149686) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867162) (lf 999873890375335944) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16712130777) (lf 8560262132181328658494) (lf 16712130777) (lf 16712130777))) (node (node (lf 53330676293657) (lf 864791188308672536) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259986953) (lf 8486457146985404858440) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789637) (lf 747674506507747340) (lf 15369789637) (lf 15369789637)) (lf 3391773))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218125) (lf 8412580074508629049372) (lf 15906218125) (lf 15906218125)) (node (lf 16174932173) (lf 125358553464916) (lf 16174932173) (lf 16174932173)) (node (lf 131407546245291) (lf 1044942872669356052) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456905) (lf 136348502523928) (lf 11879456905) (lf 11879456905)) (node (lf 16711688375) (lf 900814489917128748) (lf 16711688375) (lf 16711688375)) (node (lf 9076798002144061571222) (lf 675616918174089228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 7969876233336327274528) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (node (lf 112713432342723) (lf 12214599734) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853197) (lf 7969687068957837836296) (lf 14832853197) (lf 14832853197)) (lf 2105565)) (node (node (lf 1400995) (lf 963880277192015896) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 8634103157169387765832) (lf 15638012101) (lf 15638012101)) (node (lf 135805726957799) (lf 6125012663782550487052) (lf 135805726957799) (lf 135805726957799)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3440961) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 1080980466318344216) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 8634040108973627719756) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454243941) (lf 8560054939110678544396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 8855355975473992138780) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 131955757547606) (lf 14698602707) (lf 14698602707)) (node (lf 16175177963) (lf 7305658333195195957270) (lf 16175177963) (lf 16175177963))) (node (node (lf 47832447000599) (lf 11543085063) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372703) (lf 9150539918246993887276) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426865689) (lf 1044926381270302758) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023651) (lf 7969876236634862157862) (lf 2023651) (lf 2023651))) (node (node (lf 120956816408716) (lf 16643981319) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172895966150788) (lf 8855392024062220468288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018337) (lf 7010555456314998652936) (lf 53332690018337) (lf 53332690018337)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 786456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980237) (lf 8855464088253328293964) (lf 13758980237) (lf 13758980237)) (node (lf 8121098345) (lf 1044917583901540372) (lf 8121098345) (lf 8121098345))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 119857237147676) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573217476) (lf 15301640288) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13503521126143666798638) (lf 8560262110191096102934) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 13745439023113) (lf 954873081225707592) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744817) (lf 8634112148975479734316) (lf 141300197744817) (lf 141300197744817)) (node (lf 52232909840411) (lf 7305541231908302716936) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712130743) (lf 7969885249331675054128) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 1116978477548142616) (lf 14966595743) (lf 14966595743)) (node (lf 127008023109831) (lf 128655746220096) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331)) (lf 3227927))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 774704904257503260) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 117661971955796) (lf 7449862223) (lf 7449862223)) (node (lf 1117024664621465800) (lf 1071947978161569812) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187857) (lf 109960223064088) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 8855256905078282829868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881991) (lf 131956697071716) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 7969741125347505913888) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404368998033136959498) (lf 1117009264881107028) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 8633977046484216512566) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 5903633718300100444168) (lf 1810525) (lf 1810525)) (node (lf 16712016089) (lf 8560262135479863541828) (lf 16712016089) (lf 16712016089))) (node (node (lf 87046201075363972785569808) (lf 12214255640) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57730333745161) (lf 963880277863219272) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062977070778040516) (lf 882782497342128140) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178785))) (node (node (node (lf 109960827576454) (lf 3391845) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 105563585773596) (lf 3288719399) (lf 3288719399)) (node (lf 16174915729) (lf 128657088397396) (lf 16174915729) (lf 16174915729)) (node (lf 1071986469458690250) (lf 999917870841004052) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1450129) (lf 819740903148535836) (lf 1450129) (lf 1450129)) (node (lf 1556650) (lf 8855337969871575646252) (lf 1556650) (lf 1556650)) (node (lf 1777753) (lf 855760903269236748) (lf 1777753) (lf 1777753)) (node (lf 141303419314353) (lf 7969885240535582031904) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15944730714125) (lf 136348502524000) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 128655075131446) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832738461) (lf 7231844327605877866504) (lf 14832738461) (lf 14832738461)) (lf 17249018049)) (node (node (lf 15235113123) (lf 1035937872303685656) (lf 15235113123) (lf 15235113123)) (node (lf 15638143177) (lf 8634112164368642523208) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288167) (lf 7453178237092054122508) (lf 135805324288167) (lf 135805324288167)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 1026938369496236056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478226456714) (lf 8412697194487219961932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129454243913) (lf 8560172032700990390284) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 8486457122796149047324) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1117012562409160794) (lf 14698569875) (lf 14698569875)) (node (lf 16175177957) (lf 7231916392896497319958) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279848181766) (lf 954863185621057590) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581121) (lf 981879283209945132) (lf 1581121) (lf 1581121)) (node (lf 66526426767385) (lf 1044931878828441648) (lf 66526426767385) (lf 66526426767385)) (node (lf 991349) (lf 8560181054193896308774) (lf 991349) (lf 991349))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 117660629778496) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401457315872) (lf 8191147077034557440008) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3440973) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 1117018059967332376) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906480325) (lf 126457528238156) (lf 15906480325) (lf 15906480325)) (node (lf 136904835916005) (lf 747685501624123412) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 3391869) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 1116978477548699676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960776315076) (lf 1117021358502264928) (lf 120960776315076) (lf 120960776315076)) (node (lf 132507192090831) (lf 6125039693076896153626) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48929945346057) (lf 1053952273296474184) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231053472) (lf 9150638997438796218412) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 104576584816600607743361050) (lf 693629111150739464) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1117028512710705334) (lf 8560199074089963962416) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12819095703) (lf 918828887084204056) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489772093574) (lf 918844281589432392) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 8191327221019652587528) (lf 1876069) (lf 1876069)) (lf 3408153))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 7379517370382741323804) (lf 11879686315) (lf 11879686315)) (node (lf 1958095) (lf 1026937269984690260) (lf 1958095) (lf 1958095)) (node (lf 61030076801099) (lf 891809487940616212) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731785) (lf 117656804573208) (lf 2214731785) (lf 2214731785)) (node (lf 12282290327) (lf 7822284272944942678060) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415255) (lf 9150666050922397696102) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792527921200) (lf 7969759139746015428640) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10537361555) (lf 1026938371845161046) (lf 10537361555) (lf 10537361555)) (node (lf 46734143692867) (lf 9150503894947532996662) (lf 46734143692867) (lf 46734143692867)) (node (lf 6241869853) (lf 7305586267904576503816) (lf 6241869853) (lf 6241869853)) (node (lf 1007725) (lf 8560262136579375169606) (lf 1007725) (lf 1007725))) (node (node (lf 88521290514576) (lf 981890277923356696) (lf 88521290514576) (lf 88521290514576)) (node (lf 119310502125765) (lf 981894676372734024) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273252903) (lf 999876089398591500) (lf 57731273252903) (lf 57731273252903)) (lf 3211559))) (node (node (node (lf 352267) (lf 3539301) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 900805693824106524) (lf 4228243499) (lf 4228243499)) (node (lf 1080977173958426768) (lf 8855419057754612645974) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1071985919098699946) (lf 1071984262045827092) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 1116978478555529244) (lf 1812127763) (lf 1812127763)) (node (lf 12752076954) (lf 8043699245025388494892) (lf 12752076954) (lf 12752076954)) (node (lf 48934106603545) (lf 1071933685383413772) (lf 48934106603545) (lf 48934106603545)) (node (lf 958563) (lf 8191327234213792120864) (lf 958563) (lf 958563))) (node (node (lf 33537319477261) (lf 15301640199) (lf 33537319477261) (lf 33537319477261)) (node (lf 112713432342661) (lf 7822320312737077985344) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034767) (lf 8191075019440519381000) (lf 53332690034767) (lf 53332690034767)) (lf 3227907)) (node (node (lf 1417349) (lf 13422362648) (lf 1417349) (lf 1417349)) (node (lf 8560262138234951729288) (lf 8855491107652069310536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 127008828350631) (lf 7231844329804901122060) (lf 127008828350631) (lf 127008828350631)) (lf 3522861)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 7046750217) (lf 1117010363385823256) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 1026932871938179148) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274569) (lf 8560262104693537964044) (lf 7047274569) (lf 7047274569))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 116558702215196) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 126458467762266) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906676909) (lf 8560081966206000955414) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 1116992772206690358) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702560) (lf 1053936877919010860) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762026697) (lf 972885279906660420) (lf 136903762026697) (lf 136903762026697)) (node (lf 8121147495) (lf 8560289140584953397286) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 918820090991050776) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1035933474257371200) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 7969849198544423469064) (lf 7181475939) (lf 7181475939)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 15771984035) (lf 1080992560946429976) (lf 15771984035) (lf 15771984035)) (node (lf 130305886822541) (lf 9150666036628746534988) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 972865486348091412) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 3506557) (lf 1695883) (lf 1695883)) (node (lf 1080969475564863632) (lf 126454307012636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106488855) (lf 16643981408) (lf 48934106488855) (lf 48934106488855)) (node (lf 131407411994831) (lf 8560009910810986151962) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48930482233353) (lf 13422362635) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 136350985551916) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066907) (lf 882780298318872584) (lf 122610245066907) (lf 122610245066907)) (node (lf 1693419988264583256) (lf 8781695110963702595632) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1318945) (lf 1053936877918584856) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134604257418382426180) (lf 8781695088973470040072) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195163))) (node (node (node (lf 1677860873) (lf 3375457) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125901) (lf 7527136358968959959068) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 1117009263874277460) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261412394) (lf 1044931877552914452) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10805715085) (lf 125353386082328) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 9150449846254446313516) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 131957099724906) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194345) (lf 8560081971703559094304) (lf 16175194345) (lf 16175194345))) (node (node (lf 120407194820755) (lf 14362001419) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 8855401025763917086774) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 8559964864919107715080) (lf 6241820749) (lf 6241820749)) (node (lf 892989) (lf 8560289168072744091736) (lf 892989) (lf 892989))) (node (node (lf 105563922071696) (lf 1080969471201902616) (lf 105563922071696) (lf 105563922071696)) (node (lf 13490512009) (lf 1080973869248675912) (lf 13490512009) (lf 13490512009)) (node (lf 108203214755541699262988326) (lf 6272568601973985820684) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408169))) (node (node (node (lf 1400971) (lf 3391851) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 9150485866255372320796) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1080981565830070358) (lf 1728595) (lf 1728595)) (node (lf 7315742797) (lf 6493974572352735019030) (lf 7315742797) (lf 7315742797))) (node (node (lf 115459056910483) (lf 900814492534374444) (lf 115459056910483) (lf 115459056910483)) (node (lf 1423172670715166748) (lf 8633995055385167888428) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 66526426882121) (lf 882787998591647766) (lf 66526426882121) (lf 66526426882121)) (node (lf 974931) (lf 8781695102167609573408) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736280076) (lf 15436144742) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377247941) (lf 918839883542921280) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245099727) (lf 7010510420318724866056) (lf 122610245099727) (lf 122610245099727)) (lf 3482023)) (node (node (lf 1368103) (lf 1053954470104891416) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 131954818023496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 8560009903114404757516) (lf 135805189808295) (lf 135805189808295)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p39048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c02782c520fd434e2e5838aa1a31b7c23d43b980b20ee2867c5890b164336247854aa1971a54134480990ba2022418c80b10611ef645887bca19303cc0968110a18f01f40da87aea18b06ac06650c383ca07f2860c3ad09d142fe14686ca8f3f037c0ee40af8f3e02ba827c03d00a6413a7d9c03f1f653f7601f8fdca09303bc22980cc8f5f03bc3cec4550199022e824808a858f012c057804b0f3a22843d782c7022142f603b904ca177206c3c2489d913a205c40a8324a1731efc40e4fdb9fb6182a85bc4570d8d42d625c858ca167015c1ee85f1076d1c3619e870ca16303bc85650af903a20ae459882aa15b01fc14080cc882f020420b50ab80c6289281bc2b30199207e057903702251e6605787990f3a22c44508785103e0194001839a8837020420d50a980ae0a0c06650a788b61622851c19f00ea428a182c3170609429607780cca14703dc162904ca14302e415e509f8066022a84ec1c314491e8e3d180aea137012c09981128e1b196420142c785820842161c2c705861c3284cc29b1765425e3cc80aea12b012c01b83cd00c9225e06380c1112d201e4458806a1271bc415d509184860ada3e0d0390f811fb642e87eca11f1bc47d4481991422062846c6e11f51208e4058822a0934124057479b8f3602ba845c33103b91e1e01a804b01ae05a40328787020542268368324a10f038415b508586d63e5a841c2d1066d42060f29034a0ff03dc088507d8aa212142ba8532a0f715d4657506380ae418a116c077045941e611187e3115541de17c829b06491df63be87e0a0eb40e43e950738fda21743cb50718de20af2837c0e104c20ada836c8a7101d41ae07581dca0d30a0c10850678e7a41963b188a5117222da3f1c8990fc51cfe38b84830a1e154c39f47818f022112831c283112d214645c8850a0c3071c2cc48a79152229a3d0c7a1015d20fe45c883e8f4f18447c547878f4e22cc3c3505f807e019a82ec4570d95416e22b80cca0b3118c2c4406780a6019a815c055036e40aa82bc1b301fd1f9e45887e687eb00fc1fa505583761622829c05301d20f7c037505183c6176c10447d991421f62033c0e900cd1e264508788a09f037403341c982660722826c04d015e40dc08c4f8d81da077244fc1ad065207723c8c8b30f211c3638687631f1a227a3f4c8b30fd1412e0ca816b015e0224824c79911621e3a3bdc823015e1dec3d150478f3a02ba822c8a1103d410e19e84c10741410601f83f28ef31de4057503f810240f622880cca07740dc05747fb8ff602ba81cc8a10f5d40de3d788a10f391fee3cf8fd102211de63d082a70ef21fea3d5c8b10f5540d6147805705a20842819c19d02211efe45987be903722c440d502581b6072405790250f9d1f6e05a82b68f631ec444587daa0631eac4588784a05f072408187d1205b22cc3d347dd8ef21f7243fc8b910fd40ae1698122a0531f7405787790f41409e1f6806ca04b22c43cc502380ae0a3c44bc1e5042101b6029806c8eff1dfc44b4069808201a2400c3730ad612ba3c1c783100140860f68714a03f147c80ec63f0ea11cfe25088450e7e1e063c088aca03715740e18592a0331c7c30d873aa0131c941cc84c28b2b1d8c2ca9009116d3fe63b68ff8a02f3f04017501585462ca2809c1e7008607f2808c4870a3612c2807c487201b15b425847fd91861ff2805c591107e402645c8860a00f0bec0e2831e8efb1df440750058e2e1cfa801c5670ed5400608782ca9fff1f24420c8a91081213e42788c30f891ee63c087b89ffb20f47fdc8c3109d3fe631d87509fef191c3a84849918621227fac3371fe70ad415680cc8db31b643b54ff1805200ac2da4fef83de0a341204fed8e5213f408784c49fd70a241204fe98b2211f645388a910c511ce23980b908f93f9e2e78769095d3f9600b802b07113f8e0f382f49fc30bc417a8fdf80fe079c14582409fbb014c073806687eb014c1fa806c89d70d1c2754fdb810211641a3841a9fb302d405c85889faf02e406481d69fab01641d9873107613f4e4108fd191161ec27e7c05908b23f361d98fcb8bc617b438a4fc980fe0bd27e3c0bf018a00ba7e2c7190b823f0e3b18871115222ea7e0c1e90e293efe02c845907613ef639685829f7706ac0ea4fb988c603327dbc70f0e26139a7dac1af0b093ece07281df80a6019a0ecc1df016a07621f9c05307e601aa7d8c6a10ed53ebe22a847a9f5b031c0ed4fab80a6039c0354fa981d63e9e19882bc9f4b0a1c36444eb8102116420944e589d61c442724fa388aa11ec05a85889f3702041a08f9a8b0f114c02c83d5067e0eca2c1c5870192160a7d0c1af1f3f11542c44f9d80a6114c1ef83b280d3014c07483e900d13e6e214845108253e663b1831d116e22e44064f9783f607d40174f958e46145439f4f938ade1daa7c8c5550eaa0fec33f85311f1f1d8c4278f8d918622d27c5c7170e7a16ec7c4c8a510df22e44374f878eaa15543468f85849a3e0e3b187f5113222f27c0c7550aaa0fec29b4f7f8aa214ca7bec0fd03153dee38b87210a061cfa7bcc0fd02c93dde38987110c0e180414882109eeb1c5c31985110e813dce38b87230e7d3dc6245848d005d3dbe34382a10dad3db62a887550aea12142984f6b8d0a156c2104f6985421a1c1264f67840a088a39dc7170e75) (ReplayFast.packedGroup 6 0x474638985cf008e0d0c1c451cf890e12c28e6c23905e9472e2d2866ea393159c2068544a38f15a48df51c58f9622ea8e1c8610b2147061a984aea37f056c2a34fe786f23f9a8dec841094146ee3b8876aa3731a1421151b786fe12d28dac5a90b4e00ba8cbc55d232d46ce2838191037e16628d8c4890a8940de1559036a317154c8c5506da0da0c7a8d7c8a71ee546b61508250a35708e433851a98ec61bec80251a7a0ca1cea8d2c83910a9468e11c82eea343147c7fb519f83ce09028cec07900e6108a8cdc07900ee46328ccc8a71101465e03a8073232b0bec8c9c1c502fd464683e8853231f229c802518d8b3e19828c5c4830a6d46262b3854aa30f011404f453f88be06a426c853f0b0946160d780ed0f393f4e02684c111663f4c08c47ab80720134069918511521eac3c7518582e6021a8c1c27106360c0a8c0c5ab0cdd45fe138831b0f422024181517d806e0f041ce90bba1760192794d17d1e5e0f2c794517d87820f14795517b8d4211028bcc53f1ef145de2d586c6a2eb06c4091517383460b14088511b8d22446a8b8c2bb019611da1f8c3f100dd45be0dd858aa1bb16cc86e516d8be617e438a516b8b6a1c528b4c16703b1459e06381dca2cb15b43b5516386960d2438a5161a0920e228afc453076545762b6818ca2b70ccc3b55159890614c28abc327050a41c28aac0e7208141c60779070a2a701540db80cca2a3107423a514f8dde1daa8a6c1b90245452e3498674a29340ac8a3c01703bd45162d285cea28715444015141850e0ada89fc2870dc20aea862c055218944f637986eb0ed544ee37282bca2730adc89bc0cb08e944d634c876aa2671bc423d51318ad61daa897c19f029544b61608314a2570c340665129850a06ec3d751278d323e4a7dcc1bb1f71449636486c7224716ac33a48018a32121c40051218d6e0332870c1b700aa43823e8c7910fa1447e824838ca23b118c87f4fb985263ee288dc5a50ce944663d48792a22f1a3c33a5103835a3e3284bd10302051e263c487a92072425c032509b81b605cc01c909a87e703a41f951158ad612c284dc2452135444e22983b0a21f4434887511188a611d2887c0df08f5443637686e70ed5099e133876aa21700ec0815109867e0e22883c02d071544167e081fca0eb163c25e81cb20ea044a881c7ab0f4944062608118a1ff0a4c364414d82261f040a650fd867e0ee287dc461067e0eca87cc03f03bd43de22983b8a1eb20543b150f38d06220a878c0a10ade062a877c6930ed543b67e185bea1d70a4c06650c981ee06543c787bd0295428e19f838aa13f038c21c80a0a137021c839822ea12f04142798112a0a303b40eb504b8ec6205418f5049868a0d0c38a504385260c527e7c8bb10ce16427e6c0ed08e93f2641d88ba9eff13547b4c3e1076d230e0999032858f015c163408b80e6022a460c0d3209522fe02c8fcc917b0d1c7e7470d80f21c3245cc27b214522de02890509167111c821478781ea1e1a458c07d1f9122a60cb90c8914301648244899832e426a447c073213d019602580648cc71d4c331465f8ea6197a330c7530cc119763a9865c8cb71d4c32d45358eaa14d2298c7550a6116f638c85bc8b7f1c642df414b80ea052a046c073011908be03b822e829b01d40a6414f80ea053a1cec0510739021e0398086880301e4200439b80a20e6a1d0c05107410e7e028839e8413013c1044119809a0462089c04d022504560268114822f013408b4111809a04421ffc07907fd02260398088894b1c6c25244a38e36128a250c71b0941100e03c84028e7b1c5c39e45378eaa14da299c7550a6522363aa8f7e8e831c5c3a0449f8e36127a443c2f91ed1170638c85c08b731c642dc45bb8e3216ea426c8a91099209645488248fc322a43f04871915221c2441c8b9116d20d645c88348fe322e43f847c791721f1a008c8a100211ea645087a890d322c484b48179162221a40ac81710291fde40b87f68fcb205c3f247cd902e1f323ddc8170f75219e434886690af21a442b484590d2211241dc869107520a643488288f9721a43e5487d9132220a43dc89910f520e644c8838904f22644134873913221ca43cc8c310f9217646188789017202c44742ff90ba0bfa445c85d1119216e445885a8fab222c3ea477791661dda3bac8b30ee91d8e4608762917722fc3b148b7916e1d8a45ac8b50ec5201645e8762900722ec3b142ff900a0bfa3bbc80305fd00463bb80108eeb1dd400850e9833e09dc181503381ee013481950df832a437a859c453216541a602b9068a0fb1d5483e501f8e56407a873c56d20213fbe03f8fee9fd701fc7f54ff78eda3fda872c0ed1f5d104e0408412814b01ec05240a180f60282108c0570421105604084148833020420c421980ae086210ac0570429084e02b8212842f015c10b424180fe09021d9c0590765048e02a812282530154094412b80aa04aa037c05300dd027e03d809e813b01ec04e40a380f6028a093c055024d049602a812480d7014c0354f7980fa3de20b2c07d02c90ed602c83b4876f01641db43b180b20ec27fcc72b1ff13efe1a38fbe9f5700fc7d550e381d24102870c29320b5437e03a80f502d2052a86ec5b1005d436e3b9876a8feb22643fa50d9866a1dac34e81fca1af01540d58122a1ab14743968750a0ff)) (q (ReplayFast.packedGroup 6 0x24c44ac8ff90e5618fc30391770c114d1e02a891500b213944aa8929268e235c06080b300aa071c0ee8e86a68f015448a805909ca24a44aa80c10166077446b81c7026e3bda9a2c05500b2139402b80531e36361c749813711ad4cce06280b308f53a9e24784e8922b24549998ea6a68708243d88118a6833e4c47a5333818a03042c4874d1ecb0314059847520063d6e06280b308f61a6423a4ea7922a23a43a78f5b1da20ba4753813326653a9e02c80551d663a9c74383c712493b4602a80531aba3b446bb4f5b818202cc7ad491591d2031406080b30a3a162c1f789151eb64d0248ac2e905ca2452768c12d1a8d245606080c50b163b440618315122a3d946d0c05500a635741628da09ecb3b4402a8f65043e3aca9a0c05500a635dc7438f65818202cc09982e903ba4cca768c0c10166015c02a80531b0e3a4c0998ed11eb70ba40ee4f219eb63c7c78a85d31e413d6e7b28f590baa3d6a7b2c5d70bb63d9299fc56902b6062a48ac91d038e245299ed3271fd9249649988cf038e249299dc20511c14ce610d8f1ea66f35ac10e8d6ca277030c059913aa66b087c1108ecaa667015c0298ed11aee087c77e533184ae0ada997c5690ed54cb672f8d3d043e3912995c05900ae4ca62d18606a64f212442f5325818a02cc86853238cd619b430051838332460a990c56903211fbe01e87eea04f0104813531f80360084013802d1ee212ca40cc81910594c767e383b2a63711841d953198be249aa98bcedf04363b4a98ac0c901720772989c0b9016e1b2a988c341082520be13980d5208d1ab620086ad111620ba987c09d1f260282986c52f029d069e0d3827f060d41ce1369072a617067407b8118a6130ca4177530789224c161a78714a60709d410452b1834604620a6c19d01ee05a4096814c8fdf0374035429d80f219640f1829d045e1fbc3f4880b0f360a94356429d853e0a7495886aca603071c97fd06d0e814bf643e8854a5f7015c109802501994be6452886f0b71213e427817ea5ef1c7c39d52f58d1a1082979c48725e31cd438a52eb8d124baa87bd0f707ed4bbe1af92ed8b3e16e2975c35b0c4e16e2974c1ad246d4b9e1af91e49f930bf47e452e58ed2062a971c40d08814b362d192cca5c3108496fc83b10e947c62e7804723e13f263468085100a20e42134f6b8ab63f247b552dd8d4a168432d52db8d42026c13452d986d60df401752d78d160be414d8254a5ab01140525123810201fc89152d390ee1f9411152d190e22252967c56102024a72966c6390b9d4b2e040807d0ad21522964c5730b214b1e91c8592a58b211424f52c38d2e1daa960c3fb1ed94afe4338598a57b15642cc52bb8d6a1bd295cc6291f154ade3918f8aa52301ec03f82b125214ad63b48268a56701ec03e856d031d430639890c0a563222c3d052afa31e200a956c29f23eb4a9c8fa88aaa55702fc05d808100fa4a242c58548a0cb1c5c83252a98b3e16ea832d065254f18bc39e52a587f614c2951c5092543120c250529f810201f42b29298a0031ca4800529d890213dc250529b87f6198294cc4890a954a5e03d807d031d4a563208750a527178438a52918d3609a2947c87d0cb94a3613480bd01620af2892d1250ce54a2e402877f0da91e0e3c188aea513020403e90cca50f1e042505285804602ec09152838efe20128ded1bd100547be8f7849ea5031c5c39d88a524ff21bc44187030b7537f60b78dfca4fb0a240f58212a4f742548188110a4f30a0c9355277808a028293ac45f117d07be0f78714a4e71c540f782f4a4e33db427d857524df21444308592a4db01dc13687a0a4d7079410952698b1602d423c526781de11e2932c0eb06620ada931c449067a176c1d052618bb60e7a92fc079088e21a292ec0d501b634a292dc1ad0199496623083b6a4af1a0c90b52558e6216b430152538c363d8c78e85db1ead494631085c11f121cf2927c49109be0d2c38a42cf80aa0b3a8dfc48f237d49362cf85bea497011c88f524985f20a847cc52478da649163bf88aaa17742ec1cd4d5982623562921cdd5026e3702920c6770d26104a91fc21b1b8d1c0610d8e90859f016427242c985921c041674e4f84de09cc7275073848a021c839822ca47b067407b814aa4770a1418a523990ce22ea91bc07f0516033291ac6930ce148ce7cd8dd2a4630a3c108522f81e603dc6e1522d887a028434d8478903f013440f522b808e00ba914c5ad244f1ccc38a5225817202dc3635223855e1a84910c09304d1487e0d880f9025547fe22c91fea077065c81d8116a43b15642c8886110c620fc45384a509420efc37f873a857f0994070c0e101410ae615f80b70571486e18482eea43315bc04d8190a42f16742dd5215890213c425052138ede1daa908c7c710c1483e1b984b6a41b12bc905c7130b9d48261458314a40f122425752058eda480e347876aa403038c23c51ff868e0eca8fec5b923f721c444051f983523e321c8c76d0ed50e1e1c3801b072147de40291f58efe1b5a8f9c0e3014147c61a08388a3df211445d51ed8e1e1d428f5c5510b2547a62b284890961466e33e919aa3cf056c17a51e5907e21bc2dc8707093d478e2af83630849478624484b4a3bf190c2e751dd8ace026c8edc15b031d476639a84eca3af0de48eac4870965474e402887d0cc1) (q (ReplayFast.packedGroup 6 0xffc32a8e6d1ae2065c079812d02261eb41dd805300b235c406280b308ea442c6c58039007634bc21c8da49b1710743c8805300b201546ab80f300ae360c024914f1a5e10e46d2842f243a36ac6c5833b0ee9453e0b9914ea43b02cc009825b0139442e20e902d0f22014c02c80551aae35c409680f302ce48746978439221636923bac07703c61dd290ec039229f034c0444e6d877639ae06280b31cd64d3419a84751eb63e4a735c0c10166075a733c73505c1399619a934c926304b447448d98072034c08246578b9e1c4c25a465587fe0eec25c805900a624c46d6852905ce15cc29180551aae0314059847508f63d6c2b586551ae204b446d857511b212242a2842909690ffe02c80531cca0ffc32b8d4100a634fc1dd8e6700a60efc6a44e67818a02cc731c4750e9e395e29585291ca715ac724c4870969391e039826f01aa1e8a69bc05900ae1cc4303465780b2015c32b8e49077634dc1e68657018a02cc23d80591cae39aa69bc05907fe195c731496f8b46173a460c8ab0e8120ae13788c08caf0eec1ff83c1078e391c73343ff87fe18261dd80c5016611d21ffc0530cae0eec1a9860900aa0ffc2608d35078e391c71743ff8c12195c1dd835307fe0f1c723882a905f456c8a7896e90570ffc20e844b018a02cc02b80551c9a38bc214843908f606947368dd9067a20ac9318e770dca086c72f482b81a201e402b8e4d0186012400f881d208a20ac3c890470802223c13a86530486090472943ff80a6107422580c5018202cc02b80550092007469a8d3b243a42bc21a8429087211ec0d28d431a460cf44178d490bae22cc40e882b07fe14b42978d3702ca19540c8482f818a02cc23d805300ae34ec02493250de2352c69e9263208a20ba90ec07300f2348c2198d429e97016402a87130e1e13b232bc3bb215e0314059847b08ea10d432b4e278aea257232bc05900aa389c0298d410caa195a734c721200939967a586090ae60b3c1dd80c5016611d421a893100b2014c6a28e69078239927a5c055243a3d2c1e28e2b0c123d2c260857325413d2e3048573059e016402b80551e963c4c9ac8e8e9e97016402a8e270c123d2c2b982cf00b24d5c7979359897a25729abc21b24394d5610d8f1ca43b3d2c3048573059e0eec49883bb00ae014c6ca8d85243a08746dc52a1859e25721e4c3c3079236927a5c3bb018a02cc7a4d13d08f50f2e1e58f49079e3d2a1e5c3cb079a3d5a8bec3c1078e0f147a750af818a02cc21b917d08ed393e6d883bd1b51351e34d876a92df030c05982bc92b7154c950477b8042004c1c6869d0711195e32b8e3a8c131dec304806311b51dee17380531a8e18243bd88db0a2e25ba3bdc0530ef51826029860905ce256c6a3877b8ef63512410c821208a3f44823800502251dee1dd80c5016611d420e8f5b08f6014c02b8d3b00aa34d402c8d41009214ac294856b236e12e42438655096a34e42148439032e350c6918079088a034c85786f1264a34f46a58e4f0ef6498a857c05300ae34ec02c8d411a9242bc2eb897512f9256e17380c50182016402a84ef0a22141427c894f12b613948f48588a6a3167c33e85ba92eb186c3138974a69f1c4c38784e8a43b44349994e7590561f5a494c59d0b711ab639889288caf04cc4744655a3764d32304c3bb05ce03140598057269e4d441e083c7078a393473a8e6708f611d47ad8429086a1b3420e8e6d088a0cf485786091cee09f42ed86ad12fa195432b921d0e822534452837f10de16e44ba50af867a111406280c10ba2162c2c484b90a5a42bc1d05351a69e016402b8e49043e39aa304c6e30ed51816304870f0c094d3e1dd80c501664d3c9a8847aa6a715ac8e7535180ae01647248e578de2086c72b534f87760f04723534d818202cc0ee4e47818a02cc23a847b0de2015c9a68e47043639529a6c43522193aee09788e8820b05cc0824ded9bda3aec0b78df89bdb05cc0b48deca697016402a8e83025e38ea9a4c5c70e294d1e2b38f14a36f121c2b591b6a68b1034337533b8a8216228bec02100261a6434b838aa15f42bc1ff51778952148288cc56d096936be06280211b5d3c56060801d1f260592753c5650ed5349e6938d2902de358a693c17302d2349a082c089223204126d7c6990d1e10526d0c5590b2535de34b85ce92db1a2c2e049558902127a48ec2a30649245619c917c85cf0b9c48e8915018a030402c80550b163a9c2c449339aa604c469e493192da24cc4aa8513126124ce27e8501126525b646d88cf09f2235a494c05900aa121c274491d818a0304396858a85cf0ba448a82e71252256402b8f1b0186087c10d8f5f20e23ce2173c915125235dc173895900aa015c74980c3043e086c75990711d390b9e02b80551aee3a4c48a89290ede0b9c48e8ff90e561d4431f9332923b368427e891d040a25b26d0d33b119535de48a892912b2016402b84bf026e3c546bb876f05ce236c46584f909e2081446788d5203e23826bbc929097e24544ac805700b23c54061821f04363d648388f3092b3016402a80531b6e357425f8dae9253015448a805909ca014c4aa934512b236dc6d0892911ae03040598053038e07746bb4da180aa014c6ae82e711ae246409a8da1065235da4acc915268a015402c84e5018a030c02b934705ce235c48c8063040a) (ReplayFast.packedGroup 6 0x1e2622d933a8ef703e481546c58d2616c4205866e85bf181430082df0e6204aa361c6c301961b12304c28304250ffe27b84fd0a06317a173c6890b71041638f859d25f21cf2024c6891f15004602a8053002204141dd804905ce39ac6a742e787760314059847507760f041e38055018a02cc17380551cd610d474042e788f639ac8868e888093004408283ff077606fc173803507820f1c304877b0eea012402a80c50166016402b8f5b08f61dac88686e31bca3a5475a860502e6176c47a4049883a0eec02a805700921da43b385671e2a10d42158e8d1d4a378473c8ea30f2e01cc222882b1d2d1dee304843b07760f041e38055018a02cc23d87d5221a3a92173c3bb018a02cc23a83ff0022015402982e71a4a05cc01c81bf020a0eec06280b3083a453c3c787bd0eea3d6c23d877b0ece159c78a8d4d01ea06540a5477b80a6015402b8d5100b21dac88686e31abe18142eb88f48eeb15bc0c842e780220414029805507760314059847b08ea1f5421d8d55221a0efc6af4011877639ac1ff8789025e231408283c707821dd400880f30776031405980570ef611ec23a84b91ca614ac3a782e71dd63c440d2844b01ae086c40f8f2d04fa1b947a947eb8ad612d23c4c77500220ffc08288e9025a1fac1dd87890a511fae1dd80530e9e39ac41783bf1add1e261dd80c501661e242958487096a15ac23a478987760314059874f0e9a146c17385731eb611d47a58d3711311dee3c485288eeb00443bd87748f2b154c241849e8ef71d3c1dd80c5016614ac23d84ad22191dd61dd8011020a0ffc06280b300ae014c3ba88e9025e20bc3bd87eb115239b46b585d712fa1e544ba48a98776016402b860511a642bc45448d3818a02cc371847a915304bc1dd877b095a1daa3bdc02100260e341c4877b115222642d1932b1a6e1d1c29348a98e9a14aa44cc05700a620bc44c85d71cd635aa44cc94d02024d023f5c3bb0a360b9c26087eb12ae18ac417c0531cd635e23f5c0c501661e561bf84748f131e54173414d914a154c241814c8eeb24c41ff46ad8d061b421cbd2390b310e56296858486af15040b24259864e0c52100c43b2219053641f849e822b14bc0a6401187fe3aec008408d82e605a46f8401187fe00440828131097e016402a88d709ca15cc46d82e70a22239a008c3ff01e604141dd8053105e02346ba819700220e5c1ca844511c2235c0898db30d5a1eb41ab88d50f22369c1ac803b11a6453c2178d30802320bc02983ff011a23146ba80571b0a04141dd80c50166012408a82c51b3e08046dc83bf1b4e0d5c3ea8db31a620cf48a880108403065c02b80531b0a03cc06280c122ae365413780db103e12e4260858b12b10456462819700a6015c6c280f30776030c059804911521eb408a87fb01a6036c6988d950faa369c19c803b077e1dd46dc8d8d0de2096415d411580ae014c6c2826f04f609f46ca8d9f1b760c9c89d408d87760314059847b011a1dc43f5408d8776031405983ff020a20bc23a841d00a603cc06180c103b608040b388991a6200e43c484b9022a1eb43c8808d0112090c06a82b71b29045602980571b0a030c0609173022a44b46cf478980a6041406080b3105e076c1dd80c508ea080444c8d3102ce1e242c58db68f130ffc01c80f3020a425c3c448cb864a231e2cc88671025226602983bb018a1f548878da7077e36e2417c05307fe0eec06080b3025a35d441781dc911f1a747c9482f866a1fae06280c1016611d47ad8f9303ad081e38882e0802300e403980f3032e453c06987930f1e40e40088869040e04423eac0c5016610e423a4797818a02cc89947958982235a3c4c1a50982044a32ac21b1e2d0d5e010801308523e6c8f48388820b39b4082426585420be41924201818202cc2b781da820b19541ff8059020a0d5c76c87890c121e54132805904023bc421d882e8f2b016406180b300260274050856f04023bc441786e905751e2602c934b006a37e406887890f2a1e4c043824300b2015474180571d9a030c05982b705c60c9c46582c51dc11e5602c80551d0603cc02b8ecd269640e48b9821f1dc2455c778478980b237e402a8e8301e6015c766934b006a030c0598ded0f2a3b840d1827b058a45cc3d9880906060c5c15b824304ae1e2476a4795818602cc02c832705da3b54848878980ae016476681e304ea034403983bb00920084009822d0fd61fb40088797111e087c20e83551de2434c77243578caa041402c805704363b32100c3cd08723b92082c105032e015402c81951cf6195402a805900ae3a3c1dd80c5016611d47ad847b0402087c7544201a21a1bb49a341058caa0ffc01a83bb018a03040598059003a11d423d841d020a1e543c4856b0ade159c21a81651bda231c47887d5079a0d5c1008793229e3864378821b1c21080601a805900aa012410d82011d521bc474c4201a07203cc454820100211f5602c80551c2a3a8476290c9229d1e5606280b3077611ec23a843b0f13443489e821f00b2086c7994105818a02cc1dd847b08ea195402c83ff00ae0414701843908763c3488683cd1e2d041602a805900ae3a3c07980c5016611d420e8f5b0272035c01a8173229e04143c98795093640e43c487d511323c4c0e584b90a420b9c3a685750ed63d942b788f28cab014c02c80551aae)))) (q (q (ReplayFast.packedGroup 6 0x502e0dd82f0a8131a7498b5407829214daa02c6fd0cb51fce3f9880f063a0c9418081bf05de0644115808304a10c8615087f3101e221c12a822b01060bbc0c88301037e0c82a01c75519495006665836318794ece3aa93b2a7ff220c4068324a7fb0c047cc53fb99ba1a1c59b4c5199be1a1c59c4c398ab215446284aff95fe30e43468b34a7f3214c4268fec95ff1a143438afea7ef213442953f3a7e618843168be6a7e7331c3138bf6964f4fcc3438683164d4fd63918b6ea7e7331c3458b34a7e31d548d353ef96721a2c66551338aba44ca9f6c4850a61305e2ad8551182d4fae14186f49837306c2aa8551184d306e64b855b18354fa639985af0e292ab65568c970aae2ada556c5510aba2ab29efc7130e224f7a9f3c2f927494f9617a82f1051609029f0d3e10aa2156c60e53e38d3215ac8dd53e19852155464c4c1f983e15546494a658c4e14449ed85ba94c7298c2a88a64a7bf083430551a78e2e469a9eec35309694f6e7c4873aa7b31c8c0245193810a464a9ebc6970b4618d42e753d58e3e30da9e9c7310e294f4618882eea79f4f3c2ad855d15114f3e60f8563156122a639988a8a79b4f34614856315714f362ad855d15214f2e657855b18654f262b28489278f011c25a53c598aa155460653c38e5e1c529e0c68b11054eee2a993baa77f0d7c9ded2ed258b4b1443a4c79890231e29ddc3631ff94dae9b5873a882f114420b53b98d120d8c8f753b790e2203a9dac04707194ece24191eea7631c7c64f53af86c647929d6c2f911754eae2a9855f0ab23052983c735260d4ea63968714a31b08ac8c65383a70621d29d3c85d11451e9e2ce871f0f4d4e960e38396a747205483b52958e5a1db494a53a18a861c528f7c71b23dd4e7e42387bb028d4e76087939b908e1eec0a05399884a4b7c2df53978cfe1c6c401887112ad4c161a69304a72b141c63e538f8cfa4e3a9c9c0ef056d4e4618482f0985b30b4345868915fd30b6593868d18594e3e340867f15f5300e7c18252952b021445d883b08492a0e9c78c031506156c54a4c038aba158c601538f8abe15642b08a86a71b010c04f504b838a412a9c5c61125ed4e263e68815038a0bec17a82ef02920c048c9832101060a5c13453878cfe19f4618538581c6027a9c1c84509494e0631e8604a6ff0d3c2da537d892e058c2a3537b88a21052934c63b24d14de63988600a6ef0d1c22c8414a6eb19f4441537397363db45cb537186260bba9b7c2ef036605929b6c7530b3e19f47e1cfc30b754dae45288511ed94da60e281c1144d4d9e398860aa6cb3dc4258536388a2106a89dd13b14cd4d860648314a6bf164c23ec47d0e754d76310862317f14d6e2b5838109694d66008893ca15f1c8485751c390a2470a9abc50723661d029a5c5070e814d1e31886d0a68311b40665089a11240128c6c67d23194cee0a4918a90f321e4448533582a606328d9c56f115a219c8d946f9908a21d237bd3350dee1be433092fd0a6d4cd645a91cb1ff639b26d5c71f1b563aea995c61525ed4c96389870f09c54c5e1ba92cca61b0d4c2e7530381da11ea980c4f5255d4bbe44192e3914a1d0296ec6370b4649a24b7c63712dd4a8e43f88930da14a8607782bca4d31cac3004bc389f614445e15261805e497624987149ffb120c8c58ffd093d495e249811f23b149368f288a4a48b09fc04552418b2e217e7fd885ea473040439f522d9ff6462a90ec47d0e8148564568f74a3a706a4066503b809a40ea8e5c75323a546fe4ea839913b946760e28396a3331a0c3b1517d8a0a141c5fc5179854647da8bac35f24a145461af8ebca29f229439d513b8386276a7ffcfff02f924be008892e9fd7188c7f55133838a05f2896c28d0de9443e1f783db0c09442e282850709e22f4a869c4fb140943260d481daa1770a3436350af89f64aba7e4c5631f91426e28a9300a0eb066c83a41058c220412839c0d520e5424699a9316a11b11549344fd3834a3f4a183c277060d4156136909a92af19f44ab4e47809e391a1e5d17d07953fbe2a992a2834306849864feb8cfa4bba7cac56725c53d96071922c9eb711349304f53835e162a78ac0ef21253c36342919c9dc309dc116470d888a1c3245bc279116d22ce02888b28f0f04e43c34e6b8ad239aa3c4c1b50f110d5e0da83569dab00e48a74ecd850e4232762c1ab02493af633e924c9d7719ec96e4eb581b24972754c60f24ad3a8e2ac92149d4315a48df4e9781f245d2747c7171f293a3634891ca9cf706d48bc4e798cd23fba736c7070a6d39ae0ad85489c330bb419b4e158f023dea708c1e50421380e43885ba9bfb14642574df98c261a2c90b4df18506085a3efc225242e21bc3ef47998f32000400490ba9bcb079410a4de18d0616e26d5d19920093696385849e9b1749043384d2f8dae49143a04c35866241aa051c0e3014525f6231905492eb078c9814959907e12824abc363249925364a689570d0a1a0c6164957929a331c3448c38929b19ec33f867d185d02360468dfd1d7924c639a8733076923d634192570b76167c61a48f197ea1a945fd48e18e66168c30048db8c5e18645f940e781ce0af246bc6310c5e2faa46ac1e703f9234e0318a46918b12242a348a98e2a412444cc5af005d20be19f9112905717a498d47d583d63faa3cbc43508e5) (q (ReplayFast.packedGroup 6 0x3f82316c7492756185ca01862d10f32bd46398b11179a2e4c38b82f91636284a316c71b0e924eaca01862d15ee2e6c5ed8b1d05f22c6c512462d8e92185c0fd8fe10c5a1a5c0a493ab287e500c9d288790a0a22ec5c38b05128e0be4a2b930d276518b657f871b1fc205249d59403140a32a45cd8bdb163a18b46534a0595fe1c6c43c88bb170e310c6208b050c5b18b458f48798e3652747f48bc08c2f0ba450286170e96223a30bc7490c2e318430b8a050c822bfc3a493ab0c1a500c38d8879162e2e6464a8b1f85f2442a43cd403140a1d249d586170e3621e47f08149185228bca2c8be307f614347fe48798c822e8458f82f91969185e50286410e9218dc30b8c6f291221e4a4346178e923f840a493ab140a190431b860d0e3645e4a4a8aff28ca185a8bcc71b15fe500c99988bb18822c1461e8b8705f245e2999c71b17f65274a324a0585d228142b7945524162f3c999836f28860bbc17a81b302ae524e0fa9432940b2814a498c28a92f3fec29954938e9228146068a05183a500c1748a050e924eac5e085050e3652649d28b05170e304c50182f90aea2f5e0e392c6940b0ba43a48fe1029252645028c61083a308c3a493ab2806527c5eb8b1717320d64a4b82f92925527e20e8c2309062f8c1ac94971ffa47bc1fd8ba105f22c7aa4bc4f30a1a2852502c2e9083a1d24a4c8fe102924eaca4b949f140a2f32a4cc1fb1fc2054c0ab943f29323e5c00f943385ca50ca502ca052862313a502c4f90a262812a4fd4970e9210741748fe102924eaca0188bb293e19fc3468aeca93f500c1748749083a4eac7f08149292e22ec38d8fe9293b2df417c8af2a9331244a4c5433a87e00bca1980c3062a0bba7f4cfe9116a3feca3148bb89061c6c20e83590a0a127c7fe8845274a0fec45d949b975e0be459c54978e923154a4b8bdaa9331cb4a1d8714a92f107457b874905d24eac1ac8505292652565cd82f91639524ea1f940323de11fc24081fb0022515c38a872d18f5402e1ac850520161e527f4cfe917f5226e433889aa92351a4a47c045031d523624285751fd945e63a99178a91331ac5c98b1118e252245e65333a8aa1a7499994570b9d522e83e8c1328c6313aa41c2d105dd185e61c94031106224c66f8bfb19aa185ca4154898c2e3dbaa43cc0d18aa31ac63883fb1d754b9690481ad25c951963a98aff1176215c4418893290e5224a458f6f28c9522e5c39463173552266209463194d521ea438b10a4130bd490482f0a90f1d4c441889318d62e4c63886a5290b0a84369548396722ebc7b78cde912321744484cb598462c7c65a829f0c1a47daa40c1e50c0d51fe6149463193151f63a98ce0a8f7116c20a5479875a1a8c9bc54778b4651c28efc69723bd51d61488210a8e7079ca0f5471875a4de2980c72126014f160e38324a7574eac9e24ff582a6060c7fa546f89060feca36c50506b2127c2108839108551ae15083249fd314141ac93b2980f3fa48024af595ea1a3433f8b0a95eb301c3408af4911b120c44654698316063c06f80a0a8cf462c62183fb19c151965828b1d28c7120c7c05461803200b41c4545f8dfe47ba9a5d3ab28064e949a5545d8b46489a9a5c88328b622949a554038ea6500aa2dd3ab17c63264a2c850b276550463198be295ef504433f868115ed308e611867f0d022be2611cc230d1a2c7aa2ccc2906b22f8aa2bc5a90b4e50aa4f5c5070a16143c4f554558ade1a7400d809707064d8aa29cc610a222f32a28cc610a2a284aa27c29f049950ee0ab815302b601f42d485a71f8e50eca15544d8b524f9264bc5590aa6325aa25c71f18d5512614d831ca87b0b44a1e544799c21a0459f527788b6162a885c2a123ed2f3e05880bf08f52f0e5e7910b178649da7fec5531ff9510e0f39432a87b1f541774bcfa8862f3ca1e54458aa2314aa19d4332855510e6228c5f09fe2f125e7c4f50a162f3aa20c3b10c0950fe03e802527c950f65f084f3190149de62684f917953996391871f16d91d263a4838506e20dfc2b692970b9a07d43b592771cca50aaa18d07d0aea470aa17c717255d4d362a8859110be14d2724c529095d1d262b68e490e9212d494b82e9091612340fd8f9701664d34a1747498ada1a743a4888e9c9315b47249430a87716247a554398166031423c543381860902a18c56d096a12342459297286650c40fa81fb1f2e3f1c0598478a86f1e7c1789435835a062aa19c69d0ada12dc25a8e570e260fbc2e754318ada1a5ca1886430cad50c62b68529096d50be0508190a85b01f403f82f293cf145427d851113cd50ae017815727c950a6a1485030a2e2f3aa14c9eb09fe2852a13c0b90b0949de94b8191031649dc0ab80b3005d509606580b905751e7e0c5879f031d328e3aa87531945508e2ba8f90a8430fec65051a9915e46a29b1d3630881507e14082409cf30bbc73c8714a83b22d47fd8f80a8370d0420a54199f8e02ec2c454178b521c529d2d3a50cfe1a0458253a596721a3461e4c5198a21a0433d8b3c994315d48e18f6c95ff2bfc33f86810cf62c0258dc51327492c6658c8ca10d022c6a58cc67b0d0e2c629fdd3fb0d0219ec59d5415a82a19fc3408b02a82b2cdc3468c3aa827074c19b541196321a3460c520b8d2e0e423a4c4b7096a1d24905540f8c0e180ca06c4610761) (ReplayFast.packedGroup 6 0x14bc1528c3915fe2ce466f890f14850a963a480210a5e0a9430b8fe10292259c4a3895107f6141ca318ffd10a60d4c8c793d70e3e25fa152c02115fe0a946538b1d121e2892152caff0e924eac010852f28060a945888c711426243e28a8fe8854b2bfc0fd943f0e92141c58f831715ee0a944a38b05053e18bc3a088a5115621443f1877f0da61a8c3528fe1186e07d40a48639044650aca4581ff24a90a96283848307f63e442bb857905491dde7f48b32854b141c38b81670c5e3fa469787411226243c14c82a5114a1e6c3bb888295ef31045228bd710a62bda5ebc8a71d1e0b8c5b94b1f95fe1c5c5eb8f6b0a0e1c5c1fd8dab19423cd458f8639147a2eac9f38b32963f141c6d587390e2e344c58f89c5162a2ccc0e383ad0b324de443088630d4621fca02918e963f2c7c9f386a3144251c451e4d1397562e5c39883ad0c0e50f41754bd795fe310459e8bb305f222d47fd8af7940a518a010c021197200842978af706ea223ca2a869d17ae338257bc02119c214bc57b8c399306185a57bcaff0e9230e4a018c6f1672290c38d850927ce0ba45d7402180423264010852f15ee0dd444794550d3a2f5c6544af780422bdc6544b1f85420be49454af78e924eac57b940318aa2c74512871b0a124f9c1748b9a804314bc0108b1f28aa32fc34e888f06ea2f5e322876f17ad2c7e0108cbf0e9231842978c230e924eaca018971164a30a430b8cbd053e2c7c1748ba4963f1c6c36ac2f90da922ee38d8c2517462c8417c829b0dab22d47cc8ffb060222eca3140218a5e008436a888f0ede1dc49fd869d262e2cfc66d8ce3053e168430c86a50da6224c43f865d04560cac17746d58e92344c6398d1303f650fca0a852f1886264459f8a4728ae142458f86d50c2e338a36ac77f07f6154414f8ca119221b5430686d6963f215458f46d590fa1dfc75d86d528f2336a7c8c551238614c2689c2e9004314bc0108375111e515434e8d1308d61dca689c64517af3f842e7815702a6169ca4940218aa2500c3a493a500422ed459f8c7305f21c6c45a8ffb163f2814a334021a74a154429794030e9200846068b93162225441fd82f90c2e284c63882b9038e0a8483b880d1106105c68940218a5e07ec58f8617003e007401080c128652c7ea018551274a1c6c7b5852f05722bd458f8bd70aea3cd27b5cb87160a1cfc5014bd7a8064e9458f85750e3619142a883fb17ae14244f08a21138a0be486a8f6b0eca4c3279ac1fb287e5134a1d895d28ad2f5e9d28f3515c22c541518bd69e6b500c14f8bd7172e4f9c5104bd78e5a147438a8f350922106258fc71b0aa22c7c5c38b0514060be42848bd6963f120c38d855107f63e44298885110c2164428489e105f2271257acbb3167a291439fc2f9038e4e8c3b14617a87e07eca2b8fe123be055c842452f8e7e329457a873f0c2e14bca018749197231bc5fd8b1f22fa30f41ac8795108a485257ac73f0c2e338239fc52f0e921cfc57a8bdb163a326428886810c6645e44478771192a329a8bccbdb1eea22b443388ab104e229441f863318aa15642888c1d06b212941e9859902722892885c29f0da52bd639f861719511cfe30b852f28061d2457a873f111e1dc46288b1f28222c945f18c61197a0a7c2858d2e963f223c3b88c51062e1d240b3910b163e45e463851af89221c5258fc4830e92223c3b8910b0aa2314418b8167163e45e631985110aa21c5c3a08d2f114a22ac4568299053e0a94441877f10ce244c48782ff268e164422785790f412c7e31985110ee21d049ab88a50fde20fc25082e3066a3f842958b1f1489442e6288bcd15e62ffc805c5071fd11cfe30b852f15ea1d2439f8c2917c631841fd83590a161e547fe8845029222b49c888799ee62d9a39fd3a50e924eac30b852f15ea07ec805851122161dc434b876b1fc2060c0ab815305c614ac03681230e7e303450983fb00c6105c6d9473f8a2251bc5ac8a030e461cfc0318878a2171444885946f16223fa4638510b8a222c1462086331929402e5e68bc10a0e3f840a4946305c6214c8d78b529fd318bc64ac29f1a5d2bd63a48cbf18022cfc4c88c73288e1544a378c43111e2bd43b8860d19c60a7c36b88950fc2234c1144b1f82ae054c031812310f335d40968d5a8a5f21e430b852f111e1dcc64a8be290f31d2443c8c6f10f2185c29794030e92315444787730e9215446398b11179a2e4c58f86810a220be430686352896469a43cc6170a5e21e44478773192a2fea65ac3f9231522ee0a482f090f3156430b852f111e1dcca01887919522e6c5ed8b1d0a0e2c7c34082f90c1a18d49d891a690f3223c43c868112221bb457a48798ab2223c0fd943f10f2141c45d8c958dda2c7a5d0c3f926752c7e0088af58d3a3f840ab81fb287e515c2e7836f1f2d22ee38d949d10064ecc8c783530e3e4f5c5fa48798ab21a742b78bb518022cfc4c8850505f2515c9d98353221a173a316c30105e114be3a4852f18c214bc6118617197e2c945d282f928b514be3a493ab0c2e500c43c87492756500c3168ca509064e9461e8bfb117651b4297900a8c5b18b430687492756185ca018af515ee30746548b9b17b62c741ac851105f2517c8d34af58e3618b430687492756185c9d28af528de2e1c6218b0505f24d2a57ac71b180252749a54a058292))) (q (ReplayFast.packedGroup 6 0x1ddc6304acd959a2e2a190c2a50ade2b9c99e815702a60494172832095cf0a9459282a5258215bca238ba515ce0bbc1158b1305f219f43a98719100a1fd44438cbc95cf0c045738b139932154c6304ae78cfa1d4c38c940490fb2c4c4dd84f710f92b365ca8b7f09ee27623f9d42b0fe50c86a2393fd05720c8456c8acd16262c844dd8ae70c4a043c151926e864319f45a182f9064228ac5ef829b0c56018c9c7432185f219f4190540585f20a6c7cc4b4396862e545d189d916f6189414f810f24df14049374b7f973221f45bf5373812e1dd299ec56d286d4b06174934aa4df3a6c3a78e9ea32315642a88c549f1f18ac031935712d920a641488749ed721c44314af58c7e4352446c56f288d0a961748021269622341528af5185a501257ac021269622341528ba9193a30cc6658c8714720fec2ba81c723191b565d482f916590a9636a8021111a30b49a594031f1e4cf415290e70aa21c647b58af5148a290c5098feb23212bd68738af528aa2ce257ad0e70aa21c6417c8af51fd62c6c5fd9397179946362a884fd24de3db2152c719231a4b0452189c5054a2882960c5510e32071c9b9857509fa4b1c2c982f910c22ce442892c0a6e7154438c873f162946362a88c13160a280c2ba918ca67b3e3c38c8021111a30b49a5933ca31b071c27e918ca67b500c9f08b1d0e7e28927c7c88d2696516c7c74feb8e5a14747fb4f8f9f1e22349a58b87172e2ebc4f083fb090a15d49b9885305ca21347f68b449f1f4d2c5cd46d58e3200844468c2d26963e3c99e90e72756439c38c94031fd61b545828b39138a5156a218b108dab0be4441880d28d6071c5018a430daa284a99ec021111a30b49a5940327c2517c99e8b0516722c544e283fb09fa328299ec6cd28060be4a2a8149267a0bc2a2fcc7b163a289417c81c709fa0e5a7c7cf8f28b7439c5c38b9b175e27845c994438a1221f27c7cb87172e2e6c5d789e1090a0fec2ba84fd1f21223644680210ade511c5938f8f26965016a0190e718ce1c6ca08488da69615bca238021164e223438c9403194e2bd62a88af4a67b0c0492451f785461894369488da69615bc0109447164e3e3c446933d0aa2500c8fb8b390b3e501443786250b7550164e290e7162214240e3936d90c216628fbc55105f20a8438c862523ed4cf638c94031fd72c7451281c705f2439c62a855911062034a35488da6962e6c5d780210ade511c5938f8f288605240ab81530b3e439c5c9933d1fd615cc446862528094cf62a88fef8e3218949b64feb89062784284855115c20b9409182b91fd60a7c312887510ee4cf442287e5293a3fbc114851d28b304bc74d4feb9fd63aa4a4e8bab075a14742724b27964e19ec340867d16513e3ea2181490ade511c9a580211f1e2ea46678b2d190e327417c907d10b22054a3581c71471515e1a985be9f1f510c0a4934b28063e3ca18cb15163a2b844e284fd0aa241f42ba81c724dd3e3e38c856f288e50c47c794550ab2154462a8a25194e4ff40e382a117b6188c44e5455910622d44068ffb289a51ac0e38a2520fa2882a26cca720fa323a7c7cb9b172e15447c7907ca8631d8417c8b9b13c22e5c27e9430a89706b417854478d320e42a21c56f286d19762cf865ca8232ea451c8b2d28223272939d27327c950f62b4815b238e152ca0592768fef1fdc43b534b8ad24d2a44ec89d0dad50ee0878063028a1664a19c7bb10d50c861908625285721c49545423a5a21b5aa08c5510e7d5016701885281cb03940c8528f900a167c94753fd8ade483e28f920ea7f7168439386a527f308142ee53e7a7ee13129dfc2f91f314ec622e930508354d062329340a75b4bf432d52ed89461be497653a3821e1ff416552998ada056c94c539b87f610829c7c2290fc21fca9abc87510520f4a9a5c15b286d463617c92c69ffb3fec83e487d87f60d8c3ca8ffd1086052443e918d05e94d1e824838aa67b14149df42a5890a0a92616d38f18594cee242857527f241f2999cffb10d94c5e8b183b8a61b1c649b6528b86c61e5437c85c0a4ab0d8c9de521589ce13a422f8588a3870d4c8ef5191940651bc4fb517d838e4e6a8bcc7530d024eb2010c021210b056c7f0500b8e3615649774f358e4246423a4c0c908e9093614d87631f321fdc180874904991b5615086d49d7712447cb4d2f8c5e0a8c69748bb91763172689c0fb024d226e44d859098734cf42c84c238e361cfa5ebc0ed03ba2c7e064847896330c043a4c22b05dd185e1518ad28c2b203483b452fa7ee3db2152c2f928450086297861708d6185c34e852f262e0a940108749197231445928c61197a32cc51786150e3e1a9414f850f17ad185e152852f163225c430b4b198e920a940108cb918c232f4517862f0a1e1d044528851140a51fa3bbcb251972308ca0182a105f222d47fd947f02924ff417842a58a5e0a9423582a50a5e223c01087390e921dcc3bb8c6f167231448058cde8eef1a7498b87771632315458e8ca7193e141c61c47778d3a4c5c6288777162231c45098c6b0c5e0a7c28a932b0d4a491a3bbcc510d3a4c5c1ba8777163d30e630a871f0d4a0a7c5ebd18f112a1b4a3bbc5070eee185438f86a5231e22543684b1f83f650fc4c48a4528ae2f5c4298fe103ea0524a15907d2316323c1fc8af789220e941a842a58042) (q (ReplayFast.packedGroup 6 0x521e2b7917aa8ff236c5f8861d17f951e62b48544a8db07740c4546b932218744bf5467811e0632a32c4970a8d517e390871f191144ae14382bc97130c2c8954b7982a60bca5bbc08f055e09a2279cb7716f2143427989d496ef2e245bb850113a52de64e884f716f1516e02180a0a8ab140c507545393d6514aa21c42d0ed550fe24185530fed3126398860297932f24521850d09ee2f425e4cc49141a14045e45431a86250fc4fb84f3144150fe28684f717a950c65e68c4f0a02284aa15d19f05dd4536274914d09c550763918b7291ff004447f541182b6152a8c7c0b7016a0c52842c33f07693dbe78e8f3b043636e263bc483090231da63ec7330c052dfe3a98c6e854b0d8c15249fb93f61e5258bcf391e3622d610d8db68fef525c45a47f38aa612045bf814903151b563fb8254887f21bc4498f6e854b0d7c5df41ef890612146264105944e140c63e4021804204146578021020a332c0828021210a50ac0f786d5210a0a94082802105c63f840a4843f0fe6285e27d8a16887f15b4243933b096a4d6c0fe81e705de4c241958191087e3e4a3f9cb6b190e327458b8a388dab07bc171810500422dac1528723004204140f79085165a1a046338c9d0a0e120c8c788531fc205247c08c33272e3fa466741ef8daa0a94082802103de1d4c59686810e2e50420f7c15b091e1fcc9f282f50e6a07ba36ac10500421b542a890851939285e28a8a168dab0a943a981050042507438b86d5110622946438f7b147150ae2a88c9ca83b1a0459650af8e2e42ba152c105054a008466854058ea61554a0e52b98e26122ca074fef8e621c5444cc5ad11313a869f4802e98eb056c17844ff8a0628ba082c10519723a847f794050ada167c33e84ef020a47a48e784b1096e3f8423f8353029216fc4368ffb18ea3e046148c8306e613fc5f14c758b3e19f463a8721257150167508fef020a31849f7c50f145d3a860828cb91d424fbc2cf867d1fde15b408291cf0a3223043138be2a7df4fbc3aa852d1fde04145898b25280a2e941718b6715cf1c8c57354058cfa1c6417c8883114a18a43a0540186da12d29f7c105210a3262750cfef020a320c3908ea0a677121c8e784b50a324ade023838b201700b40fe4fef820a0a9465f4ea18cfa4b02573c59f0cfa4ae2460c8c10b751fce0ad8ea10b0248223bbc489287904163bb80211fc205240ad8ae70fe60b8c8058f350ada3fbc95b8487239e146425a8353008e04140fe802d1f820e2c38e8731272e494466c52b796c22884a028c8aa0173fbc652900b16c545e633e9178a017167c31492b68fe73f840a48ae70fe63cd42a8875502b615b438c82a500420bac7f7933b090e402a99dd33b28613cd627d8f34a677288439f8b968fe72b9c7f0815b0ada00847f78b1d17365254652829b0c521fca937cebd07f621b47fd85349f1f14648e74ae79fc2056c0a4856d054a2b9c1718b3f19522dd4523933b1922121c8e784b509de14641a98f8f18012c5e2428b1695cf0a947f0815b15ce1544654500b896a1cd4651c04722092b9e1528fe102b6328c59b8719176a291c39f8b3e940b18f4573477780423fbc937900b0eee42145024fef8cfa4fba502c2e30a0e3fbc59c8ca516de4fd4521918f1d1e214c44a88a5115621bc41f87e30f2a28141af940119162fec9cb8cdf0c5237e414f86d31f16335411186a30b361cc41d681ff0c1549be805877724de31bc1718a1316ba501628a93b38e464b02805c77700424d2c9d9919128061c5ca02900b16722ebc9f7873f1485402e28394030cfa18a48055405a9364ecc3af8fef8a0e18a47f753fd862a0a4c1478604a7672e4c38b926f28064644588873f14251dde01082a519a20a943bb8cbea71f1fc44064777a71e4ecc84282a500421dda9f3c29f04514aa624885ad27a51dde2ac943f166e33846548a4728861424621939719c63f843bb82ef03ce07f4312809725521dd443a81bf257d1dde0a984830ab2291ca218c43272e338c3bb8c0113220c2c9a053b3a71e0a9459f82a5166e1c649d953bd892248a29d9c55928fa2ed439f8a46966f1a2c33e8b36a72f1dc4893538f854a31ca502ca0520f94cf637c8794918321cc46052e58b3e4ada7f7cfef0e814b063149178a4df1a2c33e8b0aa2f31cec7f7cf8925512f7e28784f514292e5643792a8971721244514b178e52043c58b4b7f8e522dfa58bc575162d2dfe0878b169687147c5ed4b2186be2f024abc6f912ad2c5e9f38532959b21dc3f28f6693f71be475e4321a34a1082152c2a500420c8465748bb80c608a2190c321054a32e243ec76d0ea10c86566832125820a9487382e910fa4eac33e8c9918c23fbc45d8b1713f62edc1af850d27652c5e3a9939691771d4c7f588ba95cf0eb43024acd86424b0415282e910fa2c94873856f288e19f43a9871919322b345d18c5d0aa60932566d0e716263fba43ecb2505f22e923bbc67d0c460d7c28693bc86430ba49608719054a0c843bb854f0ada2b3443e917910ae2814573477786424b041528777267a05245d28b2519324f8417c867d0ea61c648bc880510ae21cc75e8353096a11fc7c08c288eef0c8496082a510fa0b943bb487d962e2be443e8b068eef0a949608321159a4eac38c917910ae1ddc1c88ae702924b941784ae7a8fe31823bbd3ab197a) (ReplayFast.packedGroup 6 0x43ae35b90eaa3d715d48f555518f0239a2963c55d258d553e2b0810109495536310868325031c6494086fd0df63f0a9cfc56907214db641f936c96474e7c2524b0788b6104a4dccb071376141c4dc49c3961e2c8c28489c2960f14542878b06a4271a4c909554b8b56180aaa4c4510d6e19baaa3c4110a89551624984e8aa870ac43b88336aa831c5c2b182fb25dd4a8e951865aaa7f011ca6b5201885e4802947c719251d54f634d91baaa77015417880f9005d30ee6648689187554e611e8231004140f60d4807d01da40f2a9bc6990d420ae2a9ad021042954ce1dc9317005a0b6410a553181d2014c0dd879caa5f01fc14480ccaa5b111419e839aa203069488050bb8cd642eaa95c0e308a210bc04f801b082554a609c81331c49549e76e8ed9098239faa92c5a50ce123162b288c49da31d3c744469f86f21a7c9664e878f160192720c5ab235538b602a8ed11d0e39040998e2c9d0f04bc09c8e86aa47156c44155218cd61052a8fc55b0b2154762ce80489b5f36bc2169438aa370de48ef5519825e04b46bc5287a50e1ceaa8bc69b0ee20ac437a51ab8d2a46aaa8ac6972a270de496655118bfa52ba899c2fb226549c62a89270860f067c18354d1825a5342a72c68f29c9521e04d9486a82315a4a08465d8cfa19727cac6931f293c362ad8f0ca8cb15a4a3252078aca481a3fdc04d0ff545fe0cc917e9043013441054d1832e534280bc03f202d4f0638c93c0a4ff1c6493f550f8aaa200aa86c2a31f31542e076905aa0db41b439e5509838a15742c94309a4360c2412b8336aa0f01140c4550580f60204220550380fa02042a554798796369ca3c8db8aa03047c9a754ff823e53f6274845f09cd53ee7af8f55078e36daa7cc2d50e2953de03e807b016202eca3654f5991632e42ba8ca4a9e71c4407f40dd81ba028246ec5a706e2173a468c139025a354a28bc5170a221454468451791ba145c49a45fb8bf61c52a78c45108e953be3998606829b07e40a650af8ab642baa5dc56d297600ba8b3c0b722cd53b60d68188a9d700bc0ab82f0a9d31d242c451af8e6a46ba497c2f1035a48222d4c2db0e290536497814d0b52063c8fc8190a9cf0dc424584b4a9cb1ad4338525d8e624972a70c1a903b95296a528c610abe30a2a6bc08129ad53762c48789281553660ab818ea19b4334a568548856f02c405e82b6a98718146248fbea8cb0564a3254c1891e4bc2a20cc492881526e06594dca2070a041438670829b05340c1892f22060bc297ac04100d91d2605a8748a5773c9c98986f4a2734c4c79348cf836204920a6c7672272008495d949b0b4a24bc2b685690b5253640fd852b00da530c0c482ef00fa05240a9815724fa162446794bd17860494a6782e10e3a05347b78a470c3a28f20a6c767257615bc2b685690a9e183436f8e8d07f2053497a8a46919f14ac02a80590022530446754df808e173aa6cc92f05d54aee34b863525754fc630e8bdca5eb1d04452883510a25384a6f868d25ea0be49f894d8a9c70a6c1145139925e15bc89c47db818e1f6a89cc0ef2271530e2d2856f0ad20b540c4871505da530aa70cc0d23163072a6fcb1123162c72a6ec0b9056d24be3b8869722ca1dc434b876b125e536e0c19136a9371adc2288e8ca26f0ca41784ff580c6369a4f5c0b7226d24be0fc85a900425374a4d89eb29b6446c74686b711621dc40c482ed125e3fd2a6ec0210b5214ac0fd806d29b6446c74686b700fe1dc40c4815302ae0bb41718ff50022048c467d4cf119d536e29585a50ade1a5c8f886350ad215bc275818902a6055c3c482e30246139439b8715069a1262a6ccbdb18aa0d6460e54d7868200baa6ac451082551be639946f197d533ea678e3f1a8a04cc71554d3800a21a2a68c0f30225533ea668d5b02723a12a66c12d025e35d2795cf0f1b4e086c79554cb832a1de2a37cce11802310ca378ca8845f196411754c38e261a5c338911b0d6e52d61a684128b5352d4a6185a8a97b3aec97845a98d2e173c2d485a50041092e17c824a9d77528475d544985f251222d4c095011e026c34b85cf0b4e16a412d82f502ae52f2a13c0b5284d53261478212a98f49dc2a554c585261b2a22fc45f076505460a8818b035603faa61d4c30ade4432a61c04303f247caa60c4ef09ca2f0aa5fc1b901fd527638b92ee829b52740a654bd9f8e11d2a3cc3bf1b59314e2b4849702b2314c63cd47b0a95314e2b494790a8e10540ac8fc683df07bc63c8c5282ab05542a354bb82ae50daa5cc6b51d193c9e79386f4a8531a3412a531d8c3a2fd28c8c33f2639279e4f3942884970a6c1254b13a3222c4aa5bc0fb0e2952d60fc909ea55f1c5c73292aea13f011484f54b381920ecaa58cb25163a15d458a4f2788ae11d2785c45508e93c1e7938da304363c2a6c3d4b11e0e08846c354b1843a087c6cb53399b7a4ce479e54af8522084aa56c4550b150a7613e829ca9571bfc24f54a98ab61662a53cc2907f63262a52c5590ab63032a37c67f28dd389e4b88e2712cd528e0a88188a9431cd492e53658ada4d92a4fd4532935399e4be85890b0606e4733549d96fa2e1c1ac8b92a93730046398505197d05365da8bab16fa2e4c5cd814d2031526651294978aea28823ccc0510f31525639b8714a927061c3b5548b82424762a44c0fd0e29))))) (q (q (q (ReplayFast.packedGroup 6 0x348cafc84491ba60d1c0c980c9018e03046918e11058249ec6e780470b0e0f54a6b85f729420ec2afcc0f700ea064c06382c6abeb09fc1398dcd2bea372aafbc2c1042157d61899062abe7077c69155f188c20ee2ae9c0ef1b9504ae0db812aa687576c6e4426d84da09e46e58ddb01de115c854526d842200a409350c581d643127cec0570e2a412407d8f71093138d61ef8e351f391f667ee8dca8d6717441448dc90506372c1488ddb009a09ac06580b724da42c444590450d621acc36686cf0cb237646e985f11ba20e7c1d083bb0672574c23b400b834601341628007208e41343ec800b0411001e0028007268557be1358283050a371c6e681e3058a57b610487b126150a76224829cabd7065c0cc8dc105ba3732af4c3dd1a46579e1108dd8a16301dc13b904684df09bc13a8dcb21623722af2c4570b1548ae824922aabc70b5c6e055e1816e02e43645531889654c46eb55df8672373aaeec7110ba2174c98b8dd0abb70b440f555d7843a086c6ec90e31a45506e214941aaa6311146e980812a61574e2148dcea9d353a4a6250d7aba6371486b80f91b86067c6e695d58652463c44f55d3832a3a5c6e152938bb60ce422683a0a47b098484f47c1a6161f0491e45e78bce4a4a4dec9bd13fb1a344fe55cd8d161a2458255998d1226daac0c4872b31315e287851518ad134e26984cb0e29552e7b98b6a8bbf16742ef4e21826e04f409f8e208393035c0e4532d8c3a2cca4e1c9b91385467639a84e682ab15a40aa438f808e0e3a465c2fb0aba232a709c16105e1380617d919c9a5b1cac410c6b52a950e6e40f8821001a0e6a695cdf103d65392549c2f503660bba264c4c9152634b410e8d2a9527087c1108e008993384cac08d3286771a3c3b695d70ea24cb419d81d909921bd454983f12b87557c99bd091266e35e27d0c0e308763c2a264c68f0eda1dac22a80ef1e16159c40c858886771db434795d70ea20cec29184c908aa4d647d086f5064e2064ae94fa18d1e575c3b6876b0dca3e8429d871529d319a417a4fa19f4225f419b532d88aa4e7c44694e89c9b162495580cc95271db43a8833b0d721ad4abd84c90a4529d69968a751a92086c7264a75ab86087469d450dab9a2a4c2868a74ab9b140427b8a7286771a3c3b695d508aa1d4428d95cd0b061d240da833a84a71a3412955d98d1e440c35c86f4abaf1cb438884551f7a162c3a481b52ab157567538fbc82f305e496b55d3a85a3fcaae8c68915c5573e17c82fb1495573628d858a926f24043408936ab97121c9e955c987aa173aae3c08100fe445a4c3c753130d38ce24084f50941251634e894492c7120c08084a0811b023471949458ad60dfca82494392c625142a8894292c715542ad8962ab8b01ec03f90caa75b0fec33f93ad0a61570e10f82211c89570634a9122ab7f1a847c952498d0e49229d1c729274538c624285329be702c423c416f82de37ca6f6cded1c6146762ae919ca17322cc85c81a0ab7b123c2a6545788fe1c1ca2b9118ab771a742e755b98d360e42768ced11d0956de54e8559156d2e66557855d1931298e531855d0aae2e62adac23505dd56ce017816305e1386670c8268ab6301fc040911aab5f0bf42ae88829f133e242de55ad880e19ba96fc23105dd49463419250884f1a2421392df0b8156ae3788650ab53056c9c855a78d4646aaad2c42f01c6114423b45958ae61652ad1c3f7230f038c21c9186ab43316428a8a0a9453141c2878a28ab3f141c2878a2aab3b1af437a5499a93228baacdc73305c1566627684e70a324c6aacbcc4926ce0eb432855958b5619c2ac9c239047e07f29fcc72727f15646aab8df10de9563e73d8e78ab1b133c7df51e5a3ca453aac5c23505e9441e00c9106ab1307e415c55878ad60dfc2575423a94200baa05d4230b8139ae2068e6a903306d4a054401891e52d21b2c19d032a353a19dc4892ab1037619d840110320d9201ec03d01b947ce02191f2ab0b121495253a1a7420bd2953c723254d53962d594e49bfb121c6fe55838d6a460276ac07f051a542a6f3c17302d2379a75cc453076d38fe2b584b69c770d6c1734df78e3615844414deb9bd605bc0b48df69bd737ac0b98eb89c6338c46e84cd799ae371a71ac01b00d538ce6ea8e3502d638fa718ce3b02d638ca66bce3102d638da660ccc119ad3afe0b9816f1d7d330630e86290c5e330266bccd7199a18646614cd78c26189466b47d18c5633320e7c0d302e63b543e881ceab03086c703557f85261b1aabed57d027e04cc74d557d9aa604d46ca557b842e084c16c9020aaf3009c1c5526f8aaa49baabbc52d02c93d5e7ab82211e5d55d61a2838aaae71ce432855718bca1c52ab7d56f078a0f0c6b4556f9ace0f1c764556d87aa20ba5a5c7230e422d2aa0dc451283555a600b9568aad700ac00b86930d220e2aa94d0ad05dd2346a9488d11a7955a6015838a87e303a41f8556783723e7a0f5c1eb05120842ab2c28305791e7e3cf95638356062a467c0f9119d55860948127016a005c0354a6188b20d1c1dc49d593aa071c0e289a293ab27540e18a60aabf557c5d289e1038629baaafd55f15720704517555f838e07144d8555d850e42847d2555b889e1642a92c6912a49177e30885deaab310348c455578522085aaaac1b70251554e2878561285d) (q (ReplayFast.packedGroup 6 0x451a445c3dd1bb117fe011801d00063ea4066888b1b9a17fc6e395d71b960b4c193918e9f5302e44458dcd0bfe371caeb8dcb1f4e45246914fa7843e455c6ec4f7f8436348a7adc01d0046000c067905a911703e431645ff85ae3dfa13bc5f70bfe1c5207bc26b0052222c07b821084db03bc07495f481ef09dc6ed80f71ba23d6c44580f10046000c1608fa70ba217d435f85fb294203ec24b8dc10b1a375c7e98dd30cd609b46e44fa7911609ac2fec029042509de445826b0052084413f8fa91b9903de4458fa701ee3d6c445802b04fe09dc6ed8dc90bfa19a4a5095f09f530b444454fa7911609ac7bfc02904213d6e445826b00523d6c1084f698342374a7adc88b1eb6376c13f80f69eb7115c135888b00523d6c10985fb8bea17ea7adc02b111609ac078800301f6125c07e84931b82106c6e18dd30d9617442fe8dd1217216346eb488b803a371c137c27d1bb6000c22b826e84db09b413a8dc6903704946e047e787ba444a3c2d3df27d109ee13e84c10bb657b2116c78510360eec8ab83dd07ce37346e88dcf04f60ce44458dc903c608b41438ddb089a176c1ce422d911637243c287e71e2a090c116488b8502222a45ccfa91b8916a607d85a890d30a4c405c00304b10ef6143905a80cb0ce422683bd0ba20e74411878d006e113c6e280651b8e08bc3e7d5d71b95019601b8339089a0ef42e8839d10461e34822805109de1f3c6e580d900ca490c84082d71b9a07ac86b90b11b911f3e1de8037089e08bc6e2444f81ae04fc032422f81de000c84541ed84f208ba0e6c0e900dd06c63ee897480bf04d46ea400d83ce095c120400380be348c3ec800d1bb2000c08bc21d1b8d003602f800d1a45017e0018dc71016376402f8dcd22ae230a02fc80b1bb2000c6e38193019202d4063827b022e37040d881b90356370c6eb8dc500ea035c02f88b91b961bc47ad844f0f9e07b40e6444f8006371c027819324be21a46e9844f0896376c6e883dd068e20aa7adc31720e122e6001923e83db163c23d83ef1ba9017e4058dd900be07b445c8dda9187086c6e548b98dbe0fbc182c0c9016a11ea08bc80b1bb2032405a811700be07b46ed83ef21a1045e0018dc7058a202c6ec8193019202d4182907f022e370c0da821b1bae372c25e84c10de237546e883db08f50c160018dc7058a09ec4058dd90326031c3d988090436372c18290709117095c78a480b80061b3e10f8dc68d631b9423d439f81b603646e28fb31a4503de1688dcc8007000c6e080c705ae3842001c0c7112e0b0407b8d230006017c09980631bb637140d481af03ca49ac9178dd72a2217446e891010982112c3da8823073d069e34a86c681ef02d487c400d816a4102004c44d1bb5000e063926b00063764691804b032602d406385d10bd617c42f78ddb1ba211340048dc1036e06c40d58dcd1b86371413f807501ae24543cd87a11b9e1fa444586b10d9a003410881eb03c237247708243053e0aec6e5400d818202ec106811b245500260018dd90bd6376c2f88dd1089a348c44b80091bae06ec0d780f71b8900266e884c11bb617440c982c1022e1ed4411880707420184004800d0ff609fc13c93431b99000e6918193016a031c36782211bae372c708926b05ae0b4416082d91b8237340018dc503520cc49328dc3245e0af412b903329ca1eb43d987bf101206840a781a71ba614b49d88dda8d9f06e40dd81af1b82000c6e2405f80be07b66ea9243027e06ac6e2405f83da017c6e241ed83da376406381331b821b3c6e382d7042e49b410885ef099a4082367c0c90d9e07b46ec81331b821d3c45c8dd101ae064c02581b71b9a09fc0d88dc300ea411c822880b118612e429483bb07d6577c1ce48c380c63d6a45cc3e109aa14a2405c5d10bb63dfc6e8405f8d9e07b46ec804b018e06ac0d481af035a37046e18dd71b9a017c6e388c3101603648478dca901709fc03a819301921e8c45c880b097213043588dd10ba23da20f6cfa71b8a06ac0f692429f4f04fc0f68dd48d9f113c3678dd70372490a0f6c60d0d46031c10f8dc700be370416b8211042e49b40f684d526f11b3e226844f089237446eb8dd307b6563202fc1331b8a0434921804d00be1b3a403c4c1073d1b3e0d68dcd04fe06bc6eb844f0352370c03a8193018e02bc3d1880710161b3c6ec88c30d62174410b927d05820c1e1838dc89187032405a86cd07de11ea367c1ad1b9a09fc0d78dd7089e02d406388c30d621b343678fa71b95230e06480c70ba2174c109957b1ba207b426995dc81ef031c07b82c11c2109c60048dc90742174493e40f78006376469180d71b9a031c0f2931924d637442f58ddb04fe1134afc8dc3036a375c26088eb2075000e69180d71b9a064c06380c1017603dc6ed95f503ca384493c95fd05b20b042e885f51ba21c541e382711bae06d46e1922f118649ec3da8fd11b9e208c3c5922b00ca125c001839d088a48caafad4d31a4503de69180f729a708846e540f79a46035c07b8dc3036a375c22795f51b9a064c06380c10176012c0f28e1104e249e416082d91ba217dc38a80fd2456373c84a927b29a61e12afec0c70bfa49aa138c0d7032602d406383c70982112c3cc827f04e209dc6ed8dcb1b921b94afdc257057503deafa8d2301ee374422681e52bf103de0f280f72bea) (ReplayFast.packedGroup 6 0x84a056cdcd0002374407882f71b8202b488087b5104640e40038dc7034a130402680f70226413485882708227003c6e180fd073e372c141957b0ba20682056c0071b8e40cc6e5839f05820bdc6e081a5000237442608029042a1acc108400785ee370400382c5033a3732003d5d71b9600046e880ad1bb6176c08982f71b82069426080f701e20684003904c833b575c6e580011ba202b46ed85db0226000c1608258822700046e882f71b8203c414082851b92373416287b1220102b6089800f1b8600ac03b80791b9202b46e94113abae372c1438f5b05ee37040d280011ba2130407b80f1209a0b0416288691b9902b622e866b02c6106a007c0011ba20bdc6e0804d01ee01d40ce80ad1b8e003c6e5827b073e17440898dd70982112c3d18823100e0e841dd83391b9e086c97a8d22822709b46e6800f1b9608240568dc7000237441818023001e372c104801d00060e7c18380cd05ee37040ce80750292013407b80f10f361efc0a780ff0a5a044a1cacd2307ea3762136c00f1b9602b46e382f71b820b14136400f801e376c00e802300060a1c8528307801e115c6ed427b801e376c22b814905ea0bdc6e08003029253cc0078ddb1b96082413d80ad1b8e0b146e683951bae008c00e80cd073e067407b8075009a0c1c3cd87bf01e24c4c3358f68872b008c00e802b002e00a4a74926122dd0c1e6e58209001e376c0a480011ba200740118003088611140668dd3262619ac17a427b9b9608240568dc7000237441368dcd04f60c0ea988f7e84f7372c1cf800f1bb60bdc6e0819d00ea00046e880f701e2000c82684b9098257946eb426d84120e7c0568dc7060600740118003088603340748f7e84130e7c0078ddb015a371c17b8dc1033a00046e880f100060a4c1468dcd1b920b143f6826d029e112c29690591bad003e0568dc70f9e003c06580011ba202b46e385db05ee37040ce80f100060a041428dc91b9a078caf782c504f612e445b8dd70fae1efc1ca814e801f00046e880ad1b8e176c17b8dc101e200740118003001e033c066845508a2375c85c8dd2801f02b46e387cf05ee37040568dc7001e0b146e683071015003e0008dd1089a0bdc6e0819d01ee01d402687a310461e843ee80ad1b8e176c07887fb0412575c0078dcb073a0eec0318fab1a450c1e0008dd1089a02b46e385db05ee37040ce807501ee03c400e802300060b040d0904d0982575c1ef8dd6834300046e882f71b8203c400e80230006033c066845508a2375c7e98dd2815b00a405681a1073e18246e541a1829202b40d08029060e0a2414782831b9237346e58ee104d90c1e05685fc834300046e882f7003a008c0018443089a112c6ed8dd70522033407f84970227124ca1340ad805240d40568dd902260e7c6e5828322aa41c4691833101ae3712089c5d11b9a02b46ec85e50bd6044c0008dd11bb6113417b8dc1033a01d402680f701e2007401180030f42413440484c11bae068418383df8f5e372a183c5d11b9a02b46ec85eb1bb6179408980011ba21134181c2f71b8201d40ce80f101ee01343d088090f361efc8bf83030296371418b916884db0bdc6e08075033a03c407b804d0f4220243cd87bf225e43a40b3917f062e07646e241a185120c1a089c0011ba2376c22682f71b82067403a804d01ee03c4015802900060b048198dcb073e08440f5879b0f46032c3df8823029e14b46c5841b1ba60cf40d083a1216a375a056c14900020bdc00e80230006183405682910226110c13680cc82270bdc00081490c1a02b41488f5b0bea37040ce80751ba2013407b80f10052000c0578fd1204244049858dd70972118c2c68497244e0842056d4f30c02017e38980fe80030bdc6e0805f0002371c1628dcd015a348c160800302260f7c29fc2591b950f7e0568f7e82270a144614001815a348c000805f058200a42f8906929a63762056c3df002e01b2055c2f71b82007401180030f15000617b8dc101e200ac22983b9076612e41ed83df1a46490c00080ad0156044c818853e800300ac22983b307be348c17b83dd1bb2370400e8023000617546eb81a50002033c06c80cd1b960a0c36745d588a6017c17b8dc1003a008c00185d51b961e2e89480ef1b9a42a41628dc68bab00ac22983b307be57a2000c02b08a60ecc1dd83b909720bdc6e080f701e21754089881f1fa2000474345d58056114c1d9805f05820bdc92183e11bb21b3c014821480bf114c00b805f0baa01b469145d58baa372c015805f0766086c6e385f12bcd017e17b805f1fa21e2c1ef8d230baa372c1cf853f87b60f741ea92431bb242546e7405f85ee370481d8dcd00be065c2ea8dc51b963ecc691923f051e14fa02fc2f71b8203c402f503b85ee370407881a300bf044402f8d2307b6490a02fcfb307c6017c6e245d585ee3704078802b20760a1c14182850502376c6e38dcd1b9241041ed83dd1bb217544ba87dd07be1ecc691924322e541061d883b30972174495887b18f6225d281dc0230006228229fc2f71b8200a40d28197033a375c6e28dc30a7e09dc10950338506408601495f69f534134770c2c104291fb63e188090fda078c1628ee1053643a22ffc21b2be50bde2ff8fa91b9603e4142828105ed3ea6aeb8dc71f52348c01480fb0442376416b82150bde55c27d4c5ff016e))) (q (ReplayFast.packedGroup 6 0x4443d9880923050136160800f019e045c691804b01da03bc6e2917f1b95000e10d95d28003003c0778dcb009a000400182d70245007619f83b0801f003c026801d0522376c00781171a4602ac1108dd907ba0fbc1f38dd11baa373c03281128157003c08b8d232bce02ac6e885f12166457c1a591af1bc902ae00e80f7015602f408c41a185ca193208cc057000207946f282d9245503de08b8d23015600741488ddb0196003c7318112815700741488ddb0512372403b828f1b9a09ac06580bd00ae003c2f785e5041603dc6e981191b9e0ce4055411984b25394a0d40f79bb6372403b833d01571744226839f022e348c0258001000648ac6e783c100ca0e746ea9045015a411c0d18dc0803b015c007839f022e348c0258003207e374c03c801d1ba2111419e82211bb202ac6ed926b2102384416b82d904e617442f28dcd1b821c540d19047208a0e741d083bb078a0f0425c8dd51b9e1d3c8bb401d80ae000c22988b10199003e6e5800f1bb21bc400e845307ba11ea00ec1a1001e37646e8811901561bc46ed80f708f60f9c6e78339022e348c1f38dcf006e0fbc6ea83bb089a0e74411878d003903de0078dd90de203dcab28dc681ef003c6ec86f10232374408b8d2303da374c12c8dcf078237440078dd902321bc40f68dd304b2373c19c80ab1bb611340d081171a46012c1ce90451f4e08b415e8dcd1b8a0a0406b80f684b30f9c117c42908ed08b600181dc83db374400780ab1bb611346ec86f10232068419e822d073a20743f482bd05720a041218dc903c607b2116c3bb08f5082614095fa83630a0499841199ba2003c6ec80cb036241c40d0800f0232371c08b8d230662371406b84430196031405f804b0002000c05587af08a209bc6ed8dd71ba6066c03c9047208a498c45984b91035046610482b1001e068422180cb1bb2418c45c81171a46035c08c89151b9e0f9c3cb4209801e032c8498dd88363003c0658dd903620aeca4d86e922b506c6131800f019637643b586ef22b60af20d0c1a11b8e003c6ec81b1045a376c2ed8dd104121bc4229847a845b1b8489541b1801e376437881a11b8e003c6ec81b1227e0aec6ed80cb0bb6374423d8209801e222a00ec44f003906c60d08dc7001e0aa42e88dd9000602ac6ed85db1ba2114c45083dd004e0eca0d0c5d124f1003e00785d10341003e08b8d23001e015c367400f9162045c69180010006087c6e390a920c6079416c8443001e48ac6e784531ba2245408c8c351b89068608b8d23043e49e46e341178fb203a40d08ddb21c6376445880530006115c08b41a58082077a08bc0cd0522045a0d0d0e31bb206842e885d31ba203a471a41a18342371caeb87d8834306844c090531ba211348718dd900d2373c1df8339073a208c0288fb31b8a49f46e482791bca57ac3d1839f24f2372a0d0d0531ba211348718dd900d2373c1df8339073a411402886a311623ecc6e280530002000c302803f03ca00bc2d6860105be1ccc6e0906303d6408c0cb8dcb1b9237341cf90b0833b205c3fc41198266578a089c44d04e60e7c0898dc900ee01346ea83c5210237946e682d71b82490c25f81a30735044e93e804c81ef37240cc90b0815b049426684d70e2902ae05680e91a4602ac6e58dd908ae1b7c91f80b70bd61b22056c0ab1b96376422b8003009a0a442f592fa8157376436f845701de02ac23d85eb1b8e455469183bb07de0f9c6ea8dcf006e3b346e2822d089d02ae6ec86df0153115c7d2401d86623712007c0d71b8a0e7c1178dca8017066c92f400781de0ef2000c0011ba2003c6e18007089611146eb87891ba5001e0038dd70016003c6e1801d0342044c026d5d71b8d002e02681131b8e00046e882f71b8203dc05480ad1bb6176c00582091b9902a6065804d0226371c0038dd70002374417b8dc101e202a41cf8dcb01560a1c14081191bb637243d985db036102b602681131b8e0bdc6e080f701e20a4c1468dcd1b92068c16290bc809b044c6e380071bae00046e88003097201341cf80ad1b96032c0558287050216146ed8dc90bb625d473a819c809b0bdc6e084b9000e375c00e8023009a065c6e2918501963d4a026c1131b8e06946e6804d04130a143e7404d85ee37040898dc7009a0b040d28dcd0002374425f8dd5000614fc10d821d0729069617b8dc10226371c162804d809a044c6e380071bae003c6e1801d2bae06868638dca809b01346e580b70226371c00b85fe809b044c6e380011ba20bdc6e0804d01ee0a1c1408ddb1b92176c03b902912e9044e08981a1000e375c1448dc90522376c03b80f70506372c1cf82f71b8201341478dcd03461e8c418819d0196000c85a86b28343001c6eb8113051237241488ddb00ee03dc1418dcb073e0bdc6e0804d051e37340d187a31062067406580f10052000c85a8fa8833b003c6e180011ba214b42a0870d1ba5044e0038dd7015a003c6e182f71b8203dc078801d004600a4001918508aa3714066819701d2348c0998113097216142a08dd300f20b1a089c0071bae003c6e180011ba20bdc6e080f701e2207c3cc80790782374c6e785411f3502b600e80230006033c3ce40078052001c6e380ad051e57dc0038dc7015a0a3c17b8dc1034a00046e884c1001e370c07b80f10226413403b82ed1b91044e01481a10ba2) (q (ReplayFast.packedGroup 6 0x2894a4c8a3d090a56149fb900882ef12e40b8816d044e12b42b585650a9e1da42778177145e0d744b78a25293228e41ad832086bb50846544177877619fc25c84ef0a5225bc0bb94a7195e0d6c210859f106e21c43158e3a82ef070c0bb8c9d0b3e0d6c031862b07a620a4173417787f615d49208f6c82e305b411384ad0ad615943b484ef197230f46528ce10a3e146c5fd8a430b06322c0e18575090a165c430886310a2213483e8fed201205245b78cd512de4e4466581d906b63ba20b6c227094e15ac2a7816d197230f452184ef038605c4430886310de229c7478b6f1ef6322c28c8bfb20323354979945d0b364bac665417189de16620b6c717044e1594a0184ad0ad6153c3b484ef02da0d742618721182614645e081710e82229c0bb8c330cfa11f2261c4ef200a15942b594a728060d7450181c3183a1c5c27788ad114e219c8f58c130a322f040bb8c330b3e19f453241778ad61594a01854f02ee200c0fc93a482e3189c0b88c3286bb15941fd8a2507f619fc2b2856b294e1c5c2a784ef06ba2d8c1718b9b05f62c6c85784c286bb15942a7856b294e070c7478355a57e22b20b6c5650ad6089c0b6835d0cfe500c2a784ef06aa2f8c28c8c830e4250bc17e8b2503f24b0465743558aca089c0b6940306aa27dc2b29403044e05b41aa854f09de14645128ca114410d562b2856b06ba19fc2a784ef03860d542bb85190cb60bec17e8b97162a0b8c0fc8b612766321a32dc717072d15de2778739094e14a433f85770e461c7c5a98bf505c64bc45be85a32a82186e3148bec8aef153ca1782fd15e607e49608bec89872f6c28c8c7a86ab070c33f85650e4249c41aa92c119390d561aa90ae86bb30746148bc10a32304c50181c324e105b62b294030ad605b41ae867d274a07e4619435d8ad630a4256854f09de0d74619859f0c4e299423ec4ef0e462d64a4e82fb08470b8c5c3435d8ad6153c3b4817102ee469c391872127aa2d6460985a325e505de2b582fd03f22c120b8c60d0c36173c2d18c3682db1c5c2b294030a9e13bc33f817102da05dc64e8355213a0e5a1aac56505fa091e0fc8b1c82e319fc0b841778cfe1f5a0b8c54f02e21084211835b010a32bc0fc8b2482e31c5c41b8839114e201417d8ba505c621e20b6c5652806153c27786330cfe1c5c0b6842302e21bfc39d91a7115a05dc95f41718cfe05c41cb816b280905c60bb81710b32217c7c0416d8cfe1c5c41b88331072229c7fd8865100a1cec2cc816d0dfe3e02113c565280615ac2a78a91158a2abc33f83fb0fba2b241138abb0b3e091c540862706b61f3a123c56b1522159455783fb1572153c27785190fb1089e3ee8ac90ad62a442b28aaf07f62ae42a78769044e2a0428c9513154a2afc24285750b42130c9d642278fba2b2438b856b1522159455783fb0cfe23e447e8ab90a9e13bc650863308fa26c42bc857700c61d0497788a5115622b441a887f0fc6209c433842108460f442cc835506ba034c0e38227074220743c887b3010d089e6d585a10cb6198435585db048e1de411347dd8ad62a442b28aaf07f62ae42a784ef0a361f666508aa48faf189c1ad859f0f9f4b8471d47b38ad62a442b28aaf07f612b42a7876907762abc55c87b3159225bc28d8abf136207342c18aa50c3e018c2ba874f1b791ece55c84ef0e2e3dd431992ef114a22ac41a87e3084626c412488ba8f63125c24a8f968f5f1a4c9a2427184e2189c9ed45d38d0645d2261c4fb0e4212147b6857510a6229c426873b0ba6130a3d0c507234d1e76014801703f91b5636a85ba869f0d3c20c47998ad6511a3c6c6410d1e011c8a2478b8cfa4a3a386c68f2b06539427593228ddf1f8c11146e98d6a3902370c6b922411b3e1b182e68d671c0c7c5460983824bfa2ffc6290d160a6c2dd88c110ee20543f29077027e08a22fec3ad265117be2358c1c8bcb168ca5e45b98ac204048de447d8aa23e442c886ff08f90ffe1ff85b90a1e145462245d5945256822dcc3ff19020ffc2848c4c8a7f15d4647447788ee28b450884f1143d11de23b8bdf140d11de28390d2889f1a6c350847688371a0c307859d0da24b442dc43218aaa19fc1fd83212b090fd60778fae87db121cac343df85fa1a3454a43bd85fa1a34042856318050e7e1b98e3e873b0de4259871323bd0e6e3519524872b055c17a833984b60622183c691047e4b648a243038c7a545a17bc70f047209645d082f485bf1c44163d11906a61702154c56d1c910a1e2b684b107ca4462141d0f1031109ee24083630abe127a13cc81924ed09c631385c084df0be49e0426d8c5232ba135c01728d1096634a82390ce908b616a832b06290846206914a841756dc2b0855d18bd07b60178f7106da44620d1c6930d42008208ccc97288a317a08bc7670eca1104089c0e3013904463aa871b287d03de149925a8157014c1f6936480cb1d9c0c8404d836653b2007c6c30d92117433a4009880e000e3499180800301346e581171a46086c6e3800103ca003c05b81171a46084c0268dcb0442376498c85eb00123742000c001000642046e3404d81de003a001c00f022e000c6914001801e574c00081171a46086c02681e51b8d013600780b7022e348c10d82111b8d00066e6800f2ba6013400282c1000237040d1800f022e348c0768dc50266) (ReplayFast.packedGroup 6 0x12247bc49198e421c8c48c4bf3a292330c3158bf2a293187c3098beaa28f119c2378e4c8caf1a741bf856b0cad45161ba95baa28319141bc851f0ea21d943b3920ca27f56441028d889123184c7b346d38ff2224436951338ada12da897c70f0e22147c7f34e338ac204047194ea5a82e49825f4d3f319924d7466e48d780fa474a3e8c7d10c52235c3198be88fa33a943e88bfc9d4b189446b4e179c2e3bac3d58ea4a25711642008fbea2533764ac94def80e601e46f75099a1322cf2890d34f08ed44061fd93ba96770a6c1518b3aa1e31c6438d8c649ed31c847b44f318e720ffa25fcf71096911de8d7942287ff0ffc23b44bd897e12f479850e98856510a871cc8b1972338479a8ca4a1af1c54869c497092a00ba868c34d24513f463898fd08b1b118c2c64eff9dfe3bc42ed8ed2a18f4a8485ec0cb211d42ee3229052a01316946b1d009100d353612c845d23550d961b28d63032e353285cc1371d9d42d611c90ca9f5f13d4a2a4c259f5e2a3c2ae8c24a0cf1c5c83350b388ba5482858c163092e03fa615cbbb180a0d7c61550a98aea2f52852d2c92391404e8098fb6a13b123c27350958ac627e2849cc730a1232fa847c0ef08f5422e25c89e717c213f44fa507f8472549283ad1330aba471236ac2f90d160a6c36a50718abe0d8c9c186ce9f034ccc7c04b2b81361a849b14b03960630c43468b2a96071a2c3448b02966f2cdc59586811991418e206800290bf1a0c42f505ba2064a82829c3751bb1117e19f845ea09b141c4ad504b88ae11ea820c02f0b664bca81dc0152af140d638f861d0e7940ce55c8507153d40c63148abaa053187453d50218b424fe280cc45d082534d609a8d34a02f047c07f501388be4d3a804c6c123013fa61ee95c89de719647794fd38aba412a7e8c0ff11313ebe2ad856315693eb654f855d18c13eae72195191d113ea60ef83f6811700e406a808a9f4f19f461e4fa59f4a28d433e8a3e9f4b1a0c33d8a329f23557c2c94f839456277c0e289ac924b00444924f7f933a3dd652e81c714ed3da63918b609eb715ac89a43218aea0c82776c72118f53ba634394849117159444548b38d1222ca4b1c55312c52d0e3eb8b4282db15b40b64ee185d253da766c5552b09177e38f85de8393065c0e44ea1835e0772743c68f2a91314e0148c529d0715748ca46b181de1ac273ac6a1200539a612d90129a5b18ec6964e6781de4502731c56b280139262b5920e9c7711449004e3588ba42ea70ac0572a5d380628c91d69bb715948d84dd98d2245126ebc68f2b051fce27b87f29bab014c80b4dd38e364c0237bc7550ded374622d94dc9b9f118c7334dcd8cfa49526e5c717235137263468fe89b8f0be48c94dc58d124e62629c01718a5370e344928a921f1a1c487429d809e0a726e0c131299936ae2ad91b89ae711648ff8fbf099609dc45f9440845f11441174d23836648da197c32f0ed5341609a9074851f0a3c10b4ca18ab60d8c28391e4992f145490e901a988b21bc38b855b25d61a243818882980749343a048cb838a232a5efc72d0a361d425d0c69b22c92d0eadf8020964310d48ad4b1b9c760d6c9ab4a958e564b749948a6585223842514c7210a0e25d62ac8c06922b115405a858a91a737e49db9076918739ec27448bb8d0a1b4245cc1c70a12368245bd2470e7922ce2af93ae8b731c6c2dc44e3875a1cc424384e2913b0404943488ba40e506c8d848798b3a4fe2434c2fd0d0e200a431c2fb2a19217e17d8802909b15840808e151c65212e1bf93d6906f187c1028f16905312249e49104904f1a1ca27482599b6338c3528ce08d63115c358425585fa02142b18f8304a9207e2b4815b28d12076396881b88021c5240bc68d2b5d202e2d2814d10130dd48ef48078cea19bc146c28d0d91201605c80b70bf61b223fdc5a327a51fe630c93fa84330a3c10c47ed83d60bbc17a828f03660c523f4c74b0ed51f76245848d1f2d1f662ce86ce8faf1a4c7c947cf838a22723d9c2110e2655623c8c4fb1cd11de60dc858a8e4b13c413d46ab98022f8c27d8bd48cb7437488b44a389460d8c59046278c46188460045978ee2480a2bbc1910ad225f2261c5a504223e54021825b022511f62f595568843458c1d843f1816e3eb21e9c3dd22210f46021818e86bb0d8c976434fa17e53141774227a4523a820bbc6890cfe332a0b8c69b1d4d05b62b2856b02da05c40bb834f044e0fec654851b18f5089e2b5816d02ee089c2b2835d192214641da8417197e291c0e18c0111a60fc46b9435d82e215ac0b68177069e19fc11385650a3613bc1748c831442070ca0181d9172e380420b8d04869f310c28d8c1282ef05b4113856b0aca13bc0bb8c1d188630a424285751406070c1728b591fda213443191ea82ef15940b8816d044e05dc1a783fb07a232fc1ae8a4687a3147c5f189f706bb15d40e1918c869f2d0c654417782e212e41138565094e15ac2a784ef077605dc1ae8529069e326464f81c307320b945b1810f0e923ae40948e83076b3f5c7e6434f877619fc25c83fb090a0f4c2ba8cb30b420e6439283d10a6e05241a78b67021e131c425887f0cc208ac17a434f8e5e4e449e1955f03b20d3c776916307690f461cc8853104a018c30f83d087a71214ac2885310a221344309009203632ca1aec4ef0972)))) (q (q (ReplayFast.packedGroup 6 0x23ee60084f50b0923de8d18a8115e602140518cf091e71044477c01112823e5a473c8e705da5562474c463219d237e46f81bb0ea62fec3aa8bdb08e6159c20688e705da4332473c693081a084433985ab2239237e3a98bfb0eaa2f6c239839ba3921c4c1cd479397da2f345e0838706c6347a380c7590eae1d6c80388151b951ab69e4848902b64554aac881e859f15a416745858eb21d6caa6439b8ace103410882ed0a910a965e582a517d50d5611f83238022434caa3802e859f056c73583d1239a51a20d3c7570e064e2c30892f881ab1c54062c01121b9030e0fb805881831b3c37c827a8167159c877408784560e6a02cc01123ce471c11a90d2800f004434a90b5047219cc549800680af083463e4013a96e0492008c01105d2004a02ac55d2a99014e37d8705250d007e382895880274d64474805300b225c44948791115a219c452883f09f612e40098055003e149402b891b122e15a48d44057821e23fc380401f8a9e25c42b68565003e23ca02ac791115a219c451884909f615d4242901b1fda28a4477856d122d014e02c84b91252004c4b88011018a030402b805500a6239c48f810f010e25942c285751aba3a4c10d8e9d066238b2043c97111ce13f425c85650ad2253c292832311ed01664c889290026153c4b888e912ba248428a87231d1e2294456883f10ce01642b982cf1e96146469b8951010e259c2b4801f11f5021e28a89630f2a23ec1a9856f128e370c4bc81f923be2444487898880b314542a78c06803f070c2cc4013810e004c321897480270d540598dfd0182031425a84890b0a004404380130b921dac19a8e271c5a23a2009c7130e22016402b8013003e07f4324860b0186035447440c3802203140618335034d035606080c5121902ce043835512e2004406280c100b2015c02a80530026007c1a9837907d607f44ba91e9239e0b8c25886490b0a1c4438988df0c1602cc0df94cf0b1e38b2059c0c1018a16140088daf066a389c8ca8ef6810f3a6c1aa8011018202cc02b805500a6004c00f897f0a320b8c3568a751eca07f44ba824320de0d4c46f91c523ca4cdc0eb833502ce099c264803901aa021c3c987a9237203cc6af88e384363a5246fc8e711be238c48c9250a0df0314060805700a612d424485851c4e4ce27b2c0110cae50e4774c77125853a6e1aa860d12fe14641aa860d12fe0314060805700a61ab41f284b5091216147138d869b5f031406181a7834e1daa356c01112fe1ab48ad497f818a02cc02c805307ee0de41b9847912eb00443b88013003e351c0fe46ad818a030c059801307ca1bac7b28daf057645ec23c435591d225441aa801105c624821aac9710ab2264428a86ad037e0d547b9492ba4060082356c92912561494277897100b2015c47489751e96264449089511a6e1ab4351936712fe08141f7805900ae01540298d891d2a04cc77f4d378c1a34dca3546ad9ee6228c3fe88ab0efe21ec3f188a50ab21c8c7a5805900ae3a6c102897f0e62181c31c863d12f21ab44c44e9b907e016402a8ee927f225fc39884ed08fe3a6c2504ee980ae014c383870909420b34096812f1ad53a6e02b8055044a04bc09c8e7c92eb25c4494892b09de15cc4c88975124138ae195876a92eb1c8c4ba8950927b1a648dd492b91d225c474d85150a12253a494c2e3002124962b1906691ff004402a805311fd1c0602a80530e02356a47fc331299d231e3098928901f13dc4aa432380aa043c0808e2a8023231c837874f1322231c837874f101e45a418084ef0c1a00444958741115e205447f8323127a24ac15188c7101e18f44c448ff9256231c837874f101e45a4180860d09de1d0445788152892004c00f892511fe18e40fe4925918e41bc49283ef118e41bc3a781f90ca1249640788c70c7a24924c1c573203524e62b291e0921b12242c28e271c59203e463906f0e9e203c1f7864c901f203c463906f0e9e13bc30680111256190c49c8741115e20540fc88ff124a41da407c97f118e41bc3a78649018602cc15e84ef0c1a23a4495805500a6262415181f90b92171446890890646203440788110fe2229c3bf932b121a221c774822b0d4619c44c150899256231c837874f0c9226241518055018602cc15e88e900a623440fc82eb018a015c18082e10d92260ca92822b21122434132938f110d4226837871d12560a8c277908905f224424c1c92b0546231c837874f0c1a26448c189829cb7516472d4e25827a04dc712506f91d224ac06080b312e207740e3919511d2030405981dd1d37015402994ce8e03015c02a87011d353b6e6b68e7f026e3b6a463c8e923a603048359201232a231c4b8892b052e232c47d48c7925625c490080c323a60304835829711d202cc8ca906f036206442a782ef0602231c1915201925623a40e38970a3cb0154029812d0272357a8ebd33702e613228e9c8e912560304059805700a625c40ee81c7266d471602a80531b3204bc74f51bdaa32390a8dcc525093604228d8c52d082546a671988eea32b01540298e212327353c0988d38a31b1a543b551858c920fda8c1c71f0cf61a9445b517f8eaa543a8bbc4c11d3532863448ca0a2e713d4aa8856122e545d6ac982ee972b19f45ca517389ea25528b4c05700aa566c175515783a6519a8aac15b2399452611f82f49987) (q (ReplayFast.packedGroup 6 0x26460088d228cb7004432d430780220c1a2f2c0110bc91ec600887b09133004444c498980223fba113c011044d1b8600886e092ff004481f4979802248aa4bac0112a7d03de00880f683db00440f64971802256ca4b3c011236925960088e4c92bb00449304959802254a24a8c0111da9253e00894ea928f0044a5d493b8022535a494c0111d75248600894bc923f00445c4491b80224d9248cc011268122a600888a8922f004496c491180224ba2487c011215923fe008923691ef004481b48f380223ee2477c0111fe5237e0088f96819b0044066402f802200ba444c0111ee120c60088f76905b071448e480f85f6070419247c986c6278a3d1c0c523551e4eae78a5d05fa2b4a3accfb10fae0082380c875108a203a2fccfbf0c15161634595d08af71a2433e8bbc894715842ac8a76888f0b4caaa44038022026c90c9487207a063a1fac6210ec20d8c10c86fd0dfe4b146f04383a3de1bfca1743558d32400a173c55f06c6328437e86ff258a0b9a10cc8b3229d04ae287812a833f026ca43818f07f2501a0a7c8710e0e16ea095c8b325c5014e00887550ea625045ed8bfb06aa04ac05980530912159447f814f02c6067c208802f047e0bbc008875317f60d54095875517b6053c0b189410166014c2b285a50d1e122447f819f082200bc11f95250d72056c540816123762df41808315072253045f186ab0e0230020cfc01102c61594347848911fe446c746823f005e3a9c36e88dc829f0bd4008875517b61d4c5fd894106aa04ac05980530aca12242a5840f0822169447f87151faa47345798bc10d9a08fc33583f529d600bc54080a301e202146748cf719de33cc226827f0d5e067c44487bf029d02ce00885a5081a452c3d7823f05ba434c05983830dba3762029c12b0eaa2f6c223875517b6100c2b48a8117821d4c5fd812b0b4a0d54029853d223652e412c823d05da2bcc0518715010a33bc25193c30e5a085c5a9921f0431128ea4f852b19e9086667382c519d9014e3aa8bdb080615a45408bcd0ea62fec09585a506aa1a3c3ac84a323e218343208c01293e086402944a38eaa2f6c201856915022f043a98bfb025616941aa8e8d04b2153435b8af3010a028c178871522de1cb4268949f19e9100e095875517b6100c223c495092e23ba201c12b0ea62fec5e0875517b6100c0b188f30eaa2f6c0ad8a8102920d54095875317f61a3c8dd8b7d179a16943ac854504b215cc579839117c6527c0e28dc724223682201c35502561d4c5fd868f23762df42d2875517b61bec2a591f10c1a1904600873d115e20548e68af30c5a5122095c3550ea62fec3aa8bdb128204ac24482dd0806111c177801102561d545ed84a30ea62fec208840302c6250411f93c9005d128e3aa8bdb0806056c3a98bfb088e04ac6ed91a315e60d546eb8bf50ae62a040a48bc10aca1a3c8dd8b7d09122fb43ac86fb0e060e445f18c01038a371c30887c926be21c427791c105cd111e3aa8bdb06aa04ac2b2875317f61a3c8dd8b7d17da1d6c18082ed072253945f18c0117ea184484d89f688070bc43aa8bdb0ea62fec095835505ea0fd646281bb0aca12242a5840f0d1e46ec11e866d22de530418a412b80221d4c5fd83550eaa2f6c4a0812b07ea1c4c24787af0d6e100c0b0846f0dc1100e3aa8bdb0ea62fec20685670a9245bc17843f592821d545ed875317f60d5409582dd802255640b091c9081a159c347846f228e1b8411e8672834f0044aac91c9081a1a3c176867308de3ee2095cbed070e04ac5e68bc106c61d4c5fd88f70eaa31d45ed412b979a1d545ed812b091e2f545f184f10a461e4a095cbcd17da2f041aa875317f61d64382870307ea2a0409581a7067618343678875108a128c10cc10113ed04ae1fa8387179a2fb45e083630ea62fec3aa8bdb0b0a2f8c095853d034e0b7400c82190cda0bd210cd3c304321cac38a421996a62fd410c82051a190b765408bc10ea62fec8e68af3014a09d60428cf0834f2f345f68bc106c61d4c5fd8c01293e1e4c0d3852117ea16ac9e9412b802234843a98bfb06aa1a3c3aa8bdb127e250449d8dd70a9a34740b1816105da111c32d86731a22006c875931b019e346c19e8403105a20c4822952d097213042bd8cff0f4604ac16e82751a1916163a98bfb06aa1a3c3aa8bdb0a8e0bb41c894e51802527c0d38bf487eb1d4c5fd83550d1e1d545ed939f293e14ac3c943558eaa2f6c3a98bfb11be0fd42c2894106aa17e42a082f08bf3004424485650b4a23fc63a91a322363a342a5823f047a563c2318163005e1b242fc837106a1243611f82ee91ff0e1425a45858eaa2f6c1fa84890ea62fec4a08bed08e64724aac81630b0a24349ad80c491f74b5425a458597fe1d545ed83f50b0a13bc8f445858b0a30021aac75517b60fd42b288df0ea62fec4a0937d05de4f241aa43f58022237c3a98bfb0eaa2f6c4a083f50b4a11cc206914b18ea08fc261838306de434c01781632ab10fd63aa8bdb0ea62fec2398bff179a2f8c5f688fb11fe237c63a91a315e62a042b3921316fa071415090e507ea340a486c40d22961ebc11e871508c61cac36448ff9802527c2c248fb8ea62fec3aa8bdb081a159c4a091c91cd61524389848f150205848a587af04b22f5411e8af311f6484c5be81c505420044a858e671a05) (ReplayFast.packedGroup 6 0x503c106905f18fa00bc2c1945d1f3a03f40ec8ff31dee39bc76381690c663dfa7b5c2871ec3168c4588920898f131c9ca8c469de7157ca174ed7a0be0fda602c5590ab63012719c5751c65289e2ae85989413289c2838a089d631a24a914e7397d61532719c2fb258d32ae016801b03f92f963b884570dca11c446b8336850f0a1c5c5c6290c3a33121c9c61d195509b61368515072523be30e85d4915318a43198be48ef3444ca3c428785c60a1a2fac77111621834477959d0199129e4778336872718a451c4287850e1de439983931116160c243871487270a1c3bc861b0e26129c1b98392894f12cc25a85190aca160a1c9c7790c361c4c14388b106f622a41c98583075a1464a80439391621de430d8353050e166c2b9856523d238cc7c784ef1ee2401445288ad10de219c1c98f9104d90a1e4588a730c3611a414384711fa10f561ea84b287271d742df93ce850f29cc3bc8733050e1b8c36d83930bea129a445c4890e29129e38a84a70ed517d653987790c360e4c1f282870d6a1c4c1ea43938e661de4539861b050e22c435e8dcf0bea1c54271888b041a0e4a445c7790e6629cc30d82870d6a22c435e8dcf0bea1c5444481f704820bba2fac7330e2617d417084b302360dec45442878c361de4399860d050e0f6c1f286010e261e462d583d582da12d2143c8b114e6186c39987790f2211c423587390c1a138c1ea86010e2616ac2d682871eca222c9bd81d91d7612cc1bd83e905ae06c45c4814909fe557c8718e731de63b5a1eac8b10e661e441078dcf041a18341ea85f71c2a12dc0fb87db1d751e4630686030c0a1c4c75843939ee218347b5826d09f61e445c58392850f1c4c1434eb1a21e0f542594e159112489a6e7c4691f2d1de630d8a7308d2186c3bc820f1c2a29cc4588471103203323bcce151b9e45bc399877905c1373e3068a730c3622c41d686050d7a373c7cb4e158c3629cc234861b0e6629cc306846b08e23ac4a7288210e1a3f5470a4eb18c361ce47db852514e611c47f78fed1162083c7d480cc9ce73d846dd8eb11ce604bca4c4fa98e6622c43068fd10e2a0bc470980fd0932006c1d383431f513fbe30d8a7308e23edc39988b11fdd3fcea6794989fdf3f4474d4fed916229cc7db861b08e21ccc7e882ef05e23a6c3ea8e1502ba07dc44c4fd186223f427eac16106260bc27e8c31301993ede30d8fb714e53ee63148b2c9f6f11a41d6925711624ef47db820d005e3ee435a82d105de07dc3ea4fb7875a22c4306860529de1af47db4fb9841e0eb4458860d26f23ede389948b1f2f11c40664f77919e0bc2426cf6b0c5221327b8c7211ed718a46434ecd867e50325f3c58b036a152a2bdcecd0af62f9a7b2c7130961186e319861a9e971c4c2fb84ec9dab0bec0e08ffe9d9b15ec33f8bb89d771da43b386f49b9f16046e74ea589ea140c509484d9472319c4268aba89ff13fc6418515144113fe27d84fe98ff114c2104a738c5229ca515cea518fe140c5154ea58a2a13ec50e4ce9823e33a212ac68d04a9131e28184f514110e4e399847f0e2653bc1708393021a131a74dc2f1119e0b82749c20d29dd38ce24493e922320dec1b98369005e489c2d58c529bc315b47c74daf97d6089a6d0c75319952f16399860329de0eac3634a738c5e333a4c1c2fb1bed227624889888947128c5e28a728ffb29ec17e8aea8e17086c6af4627923e0bba201c50f11390fd62b7840285970fd45408bed17fe1a0c5a987230c4e014c6f086271b42229443783f515022fb417e8af30e162fb45a98bff0c4e3684165898317ea27dc45187fd0d061c8c7c5859b0e12572c8008bd4930722943acc86f1d510b2e1fa8a8105fa2bcc3138da1114a21bc5f682cb0e170c04177823926a22fea165c3f51502189c6d088ad10ce228c3fe88a5107e21bc5a9875913ee2f343b087230a1e040471984a117aa11fc38587310e2a0b2c0868be30a56260c7db475997fe2fb47548bf487eb2fb45ff868316a61c8c313805307ea419c6d78bcd0f4e49447c58bf506a6166c89995cb0a510fd65ff862716a60bac6d088ab0fc622944378bed0d061c8c4a083f50ada0b7c2e083530f4e3e2c3288d11096a2fd42cd8af3090e122c14f940f03fe088a1fac76117fe27dc6d08bed179a143c1fa8bc10ade2fb43ac8be3114a2e548d98bfb012e0cac8ba4e6783ee47340ab87a29c9b0d8c2e040c382b631d406181bb241138b60fb802e978b128c2ae8bc49c4f0bf49e04dfd813615bc0c64de1a0ce15745f14dcb8ee63e4a6e3c1eb298536be2ac8be2833f15bc0cf462797da189c5ff4da18e7a1c8c5a94d378d7e1b0406645f98bf24602691d2fd1d993486345873e959b2b346fc492b974224aa68fc55d20cd34760238888925715b44954be58c3a2f92427c84f0a6d346e2438988976f22242584a7794ee158c2ae8bb694ef29dc2ad8a709a2312d4686c48d091633fe0fb8cf783e200ba67acd99063635e215fd56912f1075605c80c903a901160c88045057d07b62b6809b031e055c94b81f703e207b2679cf6b295133c60d9943499df1e740b248919bf20a6c43b87e5112112fe0e088d28023004425f48d78022235a674c01122413286008914698fb004486b4beb8022434a5c4c0111fa111de008847695a700447524a5d802241023eec0110fb9))) (q (ReplayFast.packedGroup 6 0x11a4426509b8026084a6f3c16110321522426c15f03f2379c426503f91ee095c549503197ca0bc2814c2ef05e208c40ae80cc9bcf057c0fc8de71715129e458860d094e545a6f3c15f02d6004c39c8de705d53f2640c92089bcf18341d6869b1bce17d208ec493023a3ade0ae80fe9bcf1cc440c8a93046a20c427681b719af3a5c178416f99ae379c0b78eb682bf00840af4fb98e26446250cc91723bd0e7624192a482bf28640b58fb9073a13bc0af4f6180262dac3088b6c98af145451c44a78d96531406384a694333f240afc15f02d628647b0855d08d6315a809c16327c9315e50c8c5705fa4cb262bd3a500264abc30e8bf09413315c5044fc982be23ba253c77103ae129a7dcc15f17150e4e31483929d8f2d9c2838b5c97bb06ec0db84e482bf00840af4bbda946237a5a6c1d1066d0e16235816a82bf05ac0af83852a2a11ac31493ce870b057c0b5846b150509b617d826c82bf004c0af82138e720baa0afc21302d65454a0488b127ae0df41b58469082a1a5c23885f503ea31640af85712375057e3d8815f297e1532136c2f914a9084e8188b4d02d611ac6168213070a1c8c136942e969b0bf47dc4b47a90220c2575c731075a4d3c3034acb861a0bba1c2c013070927be1b18b8692bb1d4c5b746c78ea62b122fec7310bf90e163148b6a842718a46d0416b870a1b1c1c28739168e18741c2863327e225740b582132052014c763871715d6205c4528e8f13dd1ff60e2907682d7004c1c28ec70c662b2c5de861d0946014c5a6816b0ffa2f745e387230a0e50ba763c1f911512ef63068656968f05344544acb870a22a24aec0130c3a2d321c2d0130709037e06f82688c3715b4a7384b1091a237a1c2c633207e257430d93d7070a22c40fa88890c1a18cc7638ae306a61ce40a685a300261c5c565872321364f4c3554acb8e72053438b8aca95c72d1c571867f15d92d1e340868d17792b2e0298acb14ae3f245a350ad8aba2a0284dd005211322940298be3150256bc57950838d4244c2763c5a31d8d41be1e18d9ca097444c302504581c609a2820c0e327192cc6a4c94fa92bb2574598503f8c5e2ffa567c69d2005296656782fd14b10e0e81e838295df40fc5fb868115dd40fe33d868715d940062b0855f151d25764ae86331799257630d895d27ae0d4c39c814d0c6640024aec1f51162257281ec705093d25769eb80470b461cc44ae50378ac2156455c501383f2186a800cbd522e62a027ffd56d0c093fce063830d28552576824895c9f531aec1d786049f3b14a42594ee98b8e3ea21b7c36f2b7531a630e8c6891b7187446d4b2f8086064246dcb2f11b529c62498a709d8f0dfcadd4cb197d61512597c67b0d0e2cba62eca3f0d0227025f8c75319a92fbe3a98cde978b567c62e8515141d2cc6317863317fd0aee317861d1962141c63440fb818e02d415d401381f6004c48ac62f0c3a336246dccd30d022cc2402c0b7019611e2363c6330e72236c30e8bf0850f083c36340fb8c1a0a1c48a85a300261ce44588bef281220143b287690d2211e405b922501da03a40718bc511c2015c1d683a707b63b1c46f81fb0322385407d4ec788f203b49339082922b114c22b88e0900b2fbca0483bb0b461ccc458860d0b9e544c7f4905f06fa0f94470932908ae083410786c708f2316463e816901da24544028f9d07fe3fcc07e8ec71dee39bc3c38db697df168c30684730d3a56ec21a82e321b52eee912904a9433187455f42138c3a2eea0b5cbef0d022baa0b4c5a52941004e306828702d2004ca8d83790e2612d46ec816d0965004e1438169116218340098dd906d605ac0fa81fb08d211c47e8894e82d70a1c0b4860d002622c42d281f51bb2245c2d4828702d23ba439c82e303b2183400988b10b4a2484292945f1bb20d4c477846b180a0fa4a679005114a20fc30e8a0b12aa286208dce1d1d8e05ac77b40139dd20a1c0b4873905c623bc23586970c1a07ec0fc81f518b200ac7ff85252002084c46782db0236004c2e390f7209e314e7d9818884271a5c62c802b18a61834234847123e60ee40ef83f70426077406381a90fb61b2c75d94908427160c3068065299e084ca4c90079e36087c6db50018e720a1c0b48ee905c63ffc292869703f607d462c81f911de11ac0ec8fe102c6233c2b88583116211a4238913d03be3f44a6782ef293249f46c34fff850e1a5c0b481fb03ea316408f8ee903f20b8c2358c050e2e42c4a0193a50c3a2eac5998a3d0e7e32ca62cc8b10c1a245c4b385ce98431adc9884c05984218746024c2198b2157c30e8c209ec318746594213842652bc9f54c598c3a3162774c28702d211ac30688b10d2e4b3439985a306fa07e40fa8c7d0e1a00843998739050e05a423588b10b461a5c966837d03ea31f41b588df03f2417ca8a92d50ae23ba47b0852501f70ffc0ec945d01f603f47f7d4cf1fdb02344d84fb78e661af4107860294e31cd4a7f4a4b94961a345384fa989521c52290d38d04d105a60b485209f2f22c4306896712f235da7c8c8df0b4e24827bfc57519653dc62d390129ed711bc23380cc8a4318cc98e4169850e1a5c458860d0e664f5c2d180471ed605a446e940f041a38520b4c2870d2e05a430691d128b905a67b58739050e0b8c9eb80470b461ccc0a688b10c1a0dfc1b785211786) (q (ReplayFast.packedGroup 6 0x3202551c37f08e5284634e913091e351e4239853f886e44c2105c8f117fd051e29f8cbc828750c417182e91422082c5518143148e051c5644a11a8622f4c53f8bcb17c227d45a881c3259e04049ce4143945a2adc81492cf0202050a105c20b153a284462f81c31422317c626943b16b52a8e50f8c81028e2a8a818ccbf03862b22814ca2d16cb043c5b2453f8a7e329a44dc89b0dad4096993948c964f0de40fd8b269e872ebc1748ce099bb2fe43188cdc8b733f5c981414f8d061c6c17e8869029e16e20a3c1c300c6040495e9433028d050e42387bb00c6050a307c60f0b3a41c2553c55b0aaa158c55341f3928a0dfc2b5869d29ce4d8c021801103e6044a63cc48918f20d042a54a878aae155454349d99e862762800cb5d0ac2296a559c2051a152aae55585590ac22aca7f3c07f00f64a327d7c685117652a4a8f86d72ab609cc0cd902489eb13d410c419f833e1e52764c6812939283e31c8a0e9927253c764802e92874a7c4a14ab19926155c5584ea386fe24e255ac753156905d6751817529513dce1b788de98f3122463c88c49ee30bec17c89969eb34d4451c49d993a6141c4ec4f4b8cfe3d2a7a8c67d1e97167c7c54f438a1e2e4a55ec1fb15792b660e18ad89de7168cae54d2f838229aa3f7c67b1a5d039603787ef01c93b260ab8cf12411182617d86089d43408c0f582ee9ccf1574a4e4e638ac240026f7c129243e558a0d5ceaf025255840d58c059ce236e409c8ef8956b1a04ad74a85980a2a12535ca6b038e2ad2533ca6726d244ec5ce4dd3804640a26e6c5a31ee10b2e39c82ca9ae722c47334bf38e1e3d2a02cd2cb00b10b9e28382e6915322a45f946b38df61aca5b4d2b316d1334e31c94768bfb18e42fe461ba566186a02bc5af00ad331e2b491da995b191489745a781da3a821b7c5a706dd326e03a8dee990b1c5c8784c778916398a4acc91f12b131a608c946e98c70d1c6b947a18aba4e221aec68906b90f7e2b183de815715643d04041808202aa62dc67b254524a63898928952b18dc54a430780fe0c1a3c5c7530f151ace3ab86b2984b15549d64971a85a25c260fd42d2a752c2e2af8dcc8fbb56c43ee4a6794ce269c0e38ab095bb0bf45854ad58e4645e2534c99b05fa26ca52fca6914be0bf456a4a6985f20bec526426d84da29bc17e8ae094a3294456e82fd14d1294617c82fb14a1306655d82fb1751305e7a88f59078236f25f7cf451b460f047a14b99982e307a4fcc35f06b627e25afc1f7268d2cd639883ad090e14648a64ac1825e3aba4c4d289091e2622555cc5b0aba2a62554d3dd0b812a3e7bc920894b3319c2ac8cae943b2e642a885571571285e0488774922b15442ae8aa88f0f3b247388ef90f0e36e219cc5570ac6306200fca1703f20ce448a8021003d05ae17e8ac6803f0ce400f862f142e05aca048a8f002629640fd88b10c1a1ce459a8bc503ea28747b98a0f27ca22942928149107e21445af876118ee128455582fd02022702555cac128c62aaa5afc163122e00bc1d3806780ce0fda59ac1fb11620de4593d5130ed22af60fa8010833f0d4c0cf4a9b95820bf459a4a8f951e0bf45804a1d95360bf45864a17867229ca082ca170209007e317801e941f17f4a3a9476803f0ce40b58013003e2af46f08b5f141e007c55e856d067205ac4588a1d129a2c9c1b98d10943b05ac19c801f157a283c2b68f8f145632146638cad0ea650bc857855121ba0dcc49c8a1c96d31f7488c4abd803e0ce45078c6316d2331c82187230ea6143c65685591d1e2af4a178b27013646ca55eccc70ea60ce45b48723129a3bcc86e4a1d8c52326a507c01f11b707e401040e184c203821c9c02d069220c200fd09b003e0ce40b5837903ea07ec4588889157a004c50e851916be13bc46d8393285e1d4c5074abd8a9e12d250ec3790965283e19c861d19a50e4e0b581fb116207d444488db067218342d194091fce30942778bee803f426c46d833902d6004ca0e801f135a2a6c5608abd0a1e1d4ca048393285d007e0098339283a426c46d8a0f143a31a42b0850f0202554c00f9004943b426c46d833902d6004c3069409143a438c7d74a1d86720e4c009941d17dd283e84d88db067205ac009860d147e283c81887530ac2374c50e90e38bfa2994a3b48db867205ac87181f911b5438ea0481f915fd007e00f88a4a1bb18a46174c858c52321284dc3390c52333a271c51909c5410e3148a3498c718a46314bef97de50ba656c6291959331e19c8629198d2af63178abca063187451d50018abe267a7d7cfaf1896143c50e47818f023a3a602c551150d0e4e8008392957b187455e4b69802618a45b44b5f8e421c8c5af44a7a5be03321c9cc090ac62a6a19cc16b1162057c19c83930ada34441bd81f107ca246a1c9c16b02be0e4c2388469094e426a477c51923a917d60d990428727057c0b5846908e222c4306909b2a2e247c35e9030870b0dec25b4339870a0ce218ac2ef15260c5219cc33902be05ac009860d08d2301484d95171cca531447790052a8607e445681bf257e0e4a19cc16b08d2057c426869b02d622c423883390bea074448f9542867305ac238815f109a183400988b103ee07c4869833927fa48241d390d782ae00ba19cc153152606b419c50d385e20bbc0a99539019921360b5847102d6) (ReplayFast.packedGroup 6 0x4e410d8e8906623a7a713c221043e3ce48348f1a9c3b00345e48d4511620ba46d9804711122d3c25884c30ece15ac85188f09b672f24551800c9a8b0ba466ec5cb0ca1317e2b18e2697ef357c1628d88979300345a78b5b9c7e11ca5a7c2e90a51078e0f19054969707ec4448f9c94fb1a4c1004a338d1e1ad42fc49f59f7e4964746447d83d611f4a9246ab85963002261c4c30d55279e17488a9240e13e4261865889f31aac5a385831ebd130e4f384f8840315ac22041e1859627d2006c1cd040200342618771240607841988ebb0d6e1ae407683b791ae44da0f0c201001a130c3b8920303c20ba475d83370a4e2f0c17186b521021cdc1db8dd9088f22a47b743b7808e2aaa0f0c201001a130c3b882b1055a0b8c1748bc30a4e384490181e1116a533c39b83b703f62aac6ec43b79786149c1db89f68403130c006820105d21b7c3b8920301da29f45198e8d0c99080626186df001a130c174852717861dc45a58337088e533c840920316622d3c0fd85cb1d1a0bb4100842b133d2d3e5988bc30a4e19347348dd708560e1c176899e96971bc42614b31a9ca54943264a7d9466375a51fc8d5144527ce6a28d7502e634c2261c143098526d651f8db88f2f1f447b744c38986003417182e90a4e2f0c45a94cf136a1e5c7df89f31bb23b3474649f39786149c3e885d31df239c40b98e1f008639a453e914b04b202924dac9f513e60b2c31781f913691e5e00684c305c60ba42938bc316963a84a3c9187008e42d45dd85a50d222cc43cb82f1179e1cdca444b31801a22d4a6786050d7e0c145e7858b21622cc23cbd4790f2e38aa5a5c32705de03bc104400f801e19c2261c143001a2d3c174864f169622d45e1852705c607e430694cf098626d25a5cfbf0bd23a324dac05313ea27cc4da899d13ca2d2c34382fd0ac2419a261c8b505d22f0c29382e31d422d3c2e5800d16b6130a45ac4471eed130e0e794cf08e6130c2c19499116a3ce25a7c2e90ca129f638785ab223e19622e9c9ad134e26bc4cc89a10e46174a511c6710ce602040624a1b840a05ba506cef91b7204cc75743b7a27a288c1db947893d341a49188336801b073400643b7a226114c1db93d71955278e5e189f513da27944f18b4b043126ae4d5821b1cb526ae725812f1d211b6ea4c8a1b1b6d00360068143a0a206a489b403b93da27944f18dc313d100360a188b105d2149c5e1803b001a1dc419b9081088e533c4d586db1d72128ca3c8047141a2eea251c4a3053928363b886970dea0a4c82e46db82861dc4006833711620ba42938bc30076420422394cf13563f7c36d8ebb08ae247c07189f102be291a4f8ce711e4a3be46dc8e1f1e3a3cec0f18173006641ca36dc1430ee21dac96186db1956412a4d5c771066e07e4a8b829308ae1a6c3b8830d123e3dac0718bc8801b050c19382ad001a0bba14ec9f502be27c20f0c6e50c0a29f47ff91130e1e35dc655403b85d22f0c29388b102861dc45a78337088e4204a678bd11fbe00ec00d804703f619342e8860d221a07842a789f083c31b7c88691131356073c50d8d751b2a356c6c68dbb1b66065c14e403b82860ba4458852717862d3c3b883372102111ca678bd1141a183418b910d0402153c4f881e10c6a3ae40e78a1b1aea36546d38d5b1a62351475a803b156f065c0b980f3205d07860a182e90a4e2f0c100910d0dbe22c45a78771066e420422394cf17a228347ef81fd1956078488989ab039e286c6ba8d951a62363455b90551a892f463b88337061607dc0fc8bd097d3096c17a4bd18ee20cdc186869b04023dac5e4ce19070e267a100c20127092d3e378814293e3014c4f8899d136a27d417e8ec88237046c4ce4aab886a458253ec6e518fe1812519c42b29e1288e21a83868bdb17b43f34a1b84363ca2506c5cb177526ae215937a839f38746c24143839a050a0d5c2fd1589050e0a18bc914460c5c55581cf05c60ba451981f914fa2d3c6dc8fa306a63d0c73881ab1356286c8b98a0c969f007c66e4a339446073c17482e302862f245f48db9146628fe0d58e709467290451f89f1141a28cc9fa85d295df0c1409449bf947e1a1c4df4aeda7ea469a53ec05314fa2fdc5e88aed15de2d3c5fc82fd0e524192511c2e90a4d27fe5068a331446370c4ff4bbba0160e320a1c1cd0285196675c9478835704bc0d541439e2a07d40a181cf03f2317c17187391786149c00f8bbb0cb23c925ddc1eb04820a047b74659a8362eec7ae86591ec5317e0a18f1505c63da40fc87391786149c0e78c5f1f4751e4239836f22253c560a187391786149c00f82e31ed245e418285b90252533c51c499f811a3cac4ce89a106b2267a0e7c5b91e2a050cab985c90b96073a62fc01f18bd073e0fc81fb05c6050c39c8527178611cc1828129299e073c19b811708a211ec05b942a9e273ca410d8e1d9e1e0f0478941cf88e610741718317065638ac567854f08763da47d194991dee38747378c07039d075e05b81d69e2b050c39c8b5a83af031c0eb4bcf88e62f3c7b94e4f916231f262fcaef0e2e422439d4c4d84ae51ca5f0d1631f8e10822f6c5ed22c52d6e32881f9217a3c525a3cbdb21522f8a019c0350066000255bcd8d1b7619646d94a2d8796393a50fc7130e222d1a280c0ef22e113e6280851309f2287a280ca2d0a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c40fb8bd11a8e0544a6785710b3617842f193251d2e14e47d08f0b011a326c067804f0af60652027c1cf1e26013c6dd8d671b2a36b46ba827d089a532a23ec38720461e74655902b299e028c4cf81b302ca123c84e927522990b2600682e90c9a1cc445882c9089755a48838978859300341748109090e12d432681158e6205b408a419594f2230453f411589661c54023957482130ed41748109293e14ac171800d022a050c0fd81f90b4a1a446ec91f122c2029433a871d07120cfc7f28a83293e14ac23987710e920cdc09182ed09ca533c0468573134a301c4d741438286379422341438b56225c2394115821222c417482e3001a04540fd81f503f21694348847d0b9602940a8864f0ee246ec19b8571091e31f40a188bd09be445c17695bc8287193c2b883010c1a527c29584b9028606540868e97011a29ec53f8a5725ee08143c182c8832b1394a67853b133d050e0e786df16620bb44cf8f2b00c636ec6b38d951b5a34c46ba844d252606540a14151a4ba227401741158c9a19443988dd70b563a1c40d4109876a003408581150d22054446e83651162237c6ec84870b4a1c540fc81fb014a0b8c6f28109089647a48e78767066e134474b8a7509924cdc26b81730272267226bcd2715011346a7984e505da25f43384365a3fe4c6c7464109822a22c4348815111ba237c0788dd9001a121c2d2871503f207ec05282e30216379424d836509ae3a5c0848a7509924cdc03181731361042653a84c9266e349c01c81090f4a1ef486f956f1ac90d960068365089712b48dd847286cb47a4272816f8e923e7a0a8c00d090e04542d2871503f207ec05282e302160ba425c864f0b963a1c8ea84d309a2135c6f28fcd0c9e1dc419b86df16620bb40a889f702de0d9409781391cfa086c73f436586ca38e410d8e3686cb2344099821b1c4505be1b28a8082a305444d8816f1bda0d9410d83c11bd639521b2c3651a4e1b6c69e415180c60d940a88d6d1af635bc6b58d710cb234a20a8c8d10db604b46ae8d571aa235546b08d250896054236dc0011a76352c69f8d410cb311340a8d2930287208c723411585c6003408588b105d2193408a870f02862d7c68884730ece1a5475d8f270cd241120a1c5b10e1e19343ce933b105211cc3b387691d763c9c22b80b502461624ac0411585d20034085864d05c6045423986950ee23c9c07190b4822b121c38a810b1bca12e495b933b23aa24e426984d109ae11cc3b3876919564adc3ce88a90c9a3a1c7938413016a038c7e6816514ea132475f811514f229ec53f8a4b0f4d045653a84c91d7e4cdc60b811500c626c208acd691b6a04546af410b8b56572a048c02b071900360e682e90a520ba445882e3001a19642b786db0122050c26187a90216223c7b981f5066a3df40a8818b02520564a67858329323d7c7138db68217130c02387d1177626d408581e08f5315bc0e4d219066a3ec2085cdb91ce200d44da80470ade059c18b849b06da12c4085891b0e221c4c24687a903ca503c09387d3210a3abc0e488f1066a3be2450c7752432427a3bcc4f9070e40ec8838d1d09611b6e048814319b917b6486802081230b8c2f68091001a44cc5e188b10db607e40fd81f50cb215bcadd8f7321b21c4c0a8818b13ee04a40ac86aa8db7050c7d146ab8b062d1c6db8ead025e39ba048c143001a11cc2b785ed0d3a1dac19a864f03f20194ad2809108f6115c00180208bdb003489986db178617b40a187650ece1de4a3c82e30d551de62398fbf08a61104048847a8db700345a18659828611ca2f6c65102872d3c174814289f315b42b783868287050c3b8800d09f205342f68b4b096117b6006814d02861dc489a838689f3050c006856d0ade0ab60a683868287050c3b892031a8e00840064143801a15b4291800d02860a76174814c82870a74174800d0ada50c42b7856905c622c40a184f928f2444c156839322d913e62c1943109f22d1c6db8ea1043e3c6a14ec2e90c9a0b8c306800d0ade1d2409486590bda0a7232cc56d286215bc4f194db299d0a76006856f0e921bc42b6943105c63a840e794db0ad2160c09494cf0db5050e454865909f100360e68b4f1142011c3bc8771001a050c258848b1eb64b0c1c54143801a228425582e305d21de40a191e90ad627a42e3871506e2444c0fc84c30a9e1d240949051299e1cdc26188970b065264a7d829c93d3130cab492b7024e545c22b91870e923f344f449e7aa32357a450c1430ef20ba4171800d0a524c7c25987131aee444c50f89e6855b3aec15687491141225e35a8dd71b8e53920a1c8b105d2003444b84c302852d2e245804715e33d6c1c5489783ea172c5a541438ef21dc4171800d112e050c6a3800d0ef2225c3b88f5b256d050e2b58565095a55a409391870e92050c4f4c1651fdd225e174864d0ef20ba4171800d0a524c7c25987110e262bc43b8889703ca27a2578c6df0fcf1f9c30549e9a0a227a23bcc2e905c62d4401481270ef22f4c0fa81f103ca079c0f082cb15e20bbc9848bfd053e0c9c468933697a72d4417481f50ca11de60068b5105d207d40f286510fa21de4883856b169e10dc8ad8bc989863dba3bcc2e916a207d4328802d169e130c3bc4b5185d20b8c5e48d451c3a36cc3e881e1059622d47508b5117a6043c7178d5f1d2a) (ReplayFast.packedGroup 6 0x1e5c66644d78d8603143348665017a135a199c33319651e9617d8a528b0b16145dc868d15d10e8e2088350868f0d1c1d188068f2f1a0c3448c3e8f071e0c632835906be30c23c1c35b06be302a36dc68b13f91ac617e82f914d919661d284ec8be71a143418c308bc3157460a45d38e323f0a2dccf7114d114e63a48165241114064e182fd2065118683d8c9c88b3118422c867689af16c45118fc70d911346205914a888f116c33944438d4a3312216d4c70a8d10ae1d390491dad105e8498a4688032a5c17e8b0887a7547c61943cb82a60eda1e4c3c90d0e1a143418afa87930f24594868d185d0f26344868b16010ede18682f08667327c2ba8c88856b399480242af997e32a42ba8c90853b15d4609428189ce0f84276427d9cca1cf2001c1cd000508268b184e882871a4c00740a5911e11ca022d123021100ce2e5864c801b237c46e876929cd000e01980030ade24f445882e905c600340a1888f066a228434e856f16d214ac0fd81f50316029474b8044828700cc001856f127a050c19995bf0501050e00180330286068c00180331f260cd4450414385d200cc001856f127a1f44328800d006e14aca4f8db91e76068c3d4856f1f260cd459790c326a900ce1748003028600ca022c64f1b9a173a019c0330662000c10484f9008a456a104c03308e60ad4888800d000600dc174852b064e22c417182f11d2e10aa0ccce71158236e20a1c14d08e500ce0018033053a11ca019c00300660e1c239808d8ee224aa019c00300660ba4006852b006f121c88c403380060b8c00684730ee200cca0983b6806711cc3b8800d0006403c174949f05c60ca401980372222038c0a1819103121da4046403780660ca40068003201e0ba4a4f82e32046050c22380210e62287c1ca914c80670ca401984730ee2000c174910d0c9a1b7c3738dd7006e0f4c0718189011b386401040378652000c171800d20464d9c9a793251d2e3e840c44033801a0b8c174800308e600cc228847501c6403ca4f81432642105a019c4510802443432685690e62104c275802b2299000e019827d000610dc590400384fa0234019833305d20034001836f14222b3cadd852b0b4637348af95672649000e13e808d00660ccc19882e900060ac435087d1226214aca4f8f4f1df236e406b804b006e0cc477c83271e8e066415782b10486107423d83cb0d62110c70f92451ec5000e001827d00660ccc17482090503509484742099eb614aa001c03305c60c9c66b803304fa0f24077800d19560c9c458842b22be0bbc140919f04121ad4001442b81de139440c845512b10f2e21e843b22b50f26216842b22b509f61e483cb04fa00cc17485cd22b612b429543cb84fa07e41e544a3a2c6457a1e5c033011a09f41e4833305d214046ec92c302da14aa13ec03307920f2c1c384ad04f90f2e01983cb05d20f2401983270f3a14ac3a4893902ca0bc223ece77027a36fa1e5c2b108e50f2601980ef001a0b8c19383b7a2223c2c66b84e484fb44f4239408d806622c4174800d011a07ec0fa80a50de2193a122c2fd010a50a2046c03305d256aa019c08d0b7200ca046c3b70067091401988b105d20b8c006808d03f607d434e91b71ee60dbc052852b293e124c6f2827d1ede0b2ca3f83c722be3d5a165cd95043a361213ec77105960cda046c27d05d2023429580331cae0db4023817303e2307c45882e904fa0cdc019808d1cae011c295836d05c609143b28771230e05cc0f8802f01e209a40f5824309361f4420e83c9076a29d426488d9266d0ed61da8faa8793368c6af8d491a6635e45fb87aa82e72354177408d85d209f419b87710fa2091401982e3001a4d4ca4f808d1b7239c477c81390ba605cc70f8e6905dd0ed609c81331c5d09f6195803305d209f472b853f0a550b2e37a846f08ce0a4c8709057019909f61748033001a4d4ca4f82e32046091413e8796848b003445882cb006607d40fd82e9014a09147eb81d7076a193a122c2cb00660ba400688b103f607d4052864f0ee2091419b42cb85d2194416583b780663f5c0eb83b588de0eda165c2e90ca21dc419b803304fb22c4122c46f08ce247a0f0d47907960f24516408d9d4202320cac0611361057e7f08ff319dd04262d58150811b07841658a751796040453f4061a3ae29d2027c4d30c0d00ce1da82e9009e14aca4f803302120b8c0468de5088e0184239408d91620034046811583f607d4052c5a302a10236174804f0a56527c019810911620b8c006838708e61dc405281f103ee545c34d815108ae11d42f980e328f238640468787109a29fa052c0a30f3a527c2958771066e408c7ef902b299e128c4f8815f0c5628da027c473001a013c7798033021201863b886972575013e0198109001a013c03084730ee21a6c95d4061a6761da43b392bb08e5013e00688b10e62112c084800d090e045425a4033876a042445882e905c6003402781fb03ea07e42e280a5032a14aca4f81511bca193c3b883371fbe09140198e9727c900ce019949f0a560c5ca6784a30592018413e42c9939e081451e427d9d223b3c7028ab71c9509166ca8d3113e636341228a54832b013c0fd85cb03ea0424458800d0022033e0b691d4809f183408488b105d20b8c00683170c9a194439886cd0ee20cdc81182c90a56527c1c3847d0486)) (q (ReplayFast.packedGroup 6 0x2b9c6e385b707920d5a573c8b115fa000a47cc15f11f22a2eae6835691f31d7c3d38a8a82bf18a40af82128e132eac17d8abe88032e9417d8ab886af4f34516415f82be10041ab870916121bf42cf873d14862b9c562470996ce359465c435791f207dc0f891a3239a0c043848b090b36319412c856502c60d5c1914b098d12012446087230a2a273a384c6890f4e2d9c5178cb3197a1c8c08592a70092320c451870927452b9e28a8b0891f31a2462f859b0dfa167c39e8d5d114a22ac437877f0b820d8c6ce8c708803000c344879d08024f345738d3f145a2cd427f8f6922f206ae0d58b3888031a243d38003062e4f345168db30e461cf445288ab114622b4437877f1092219c2e0835306c6371449c88ef09fe23e417e8d451649057e0af84011a7e4a44001863d2a2e1af46e7830d17ca0eda69fc6890f4e39947a58cd498bf1a2402488c10e463b1a200c0030b2e0c0c73284010aca01242cd8c6488031a243d382e799660b9c63543038d6a0c0a0afc40115ce057c35988290e3a012439e859f114a2b1462f8b3895cf4f346ae930d15ce36ca35dc6bb07564e02200c77100061a2434785970a9e10047538d9b0f4e28b459982fd157d10062cb854f0d121ce43d38a2d0802140469f44019162000c2008afd8c7a351a545cafd05fa2a2a6e3ca9105fa2c1243ccb5910f230da632c239239a3194549802b02c9371654f82fd16212b7656e8a989b67296c17e8ad09b3b569c45d48f995722afc5528aaf1b3613eca4688f89b3718f46174d8d87f208ac33a44f58e4213d26bdc56314590a2e34780c7051628da47ccac711f223f47d749f99cc642544d047c993f21f22059d5b1016521e63098878950b2a9c5424c798aca31e2538c02b14e1359e3488d6693e318f44f84a878aa22a1a268c5b109a132b665691409adb0bec83a4bbd81762ef2473c6391dad030e45880c288071584201484f8aae213a1cdc8b1207d0c8e4de8322834f069c473839a9acf032c804435d8abe0d726b2c59f27b1358614f82549abb32e41738c6e9aaf1a243418c4098cb09646a6841286670ccc6324d4b9032162a6a4c695047246ac5498d37001d28b63598a2d20cd08662af8363295608626a3c5ab0ee2375c61795d92406373c29e83b69a8b52c4a8f4d418ee218f43478ea7185d34fe17382190e462d9a69ecb25160a0b9c5884d3b86c60d6c5e649bd80fa02042a446db937a1b6cacc4d338912489a693cd27160932c649d8cb098431694348867518425492698c753191532de41f8cb69a53083417041b983722312693c68d0d0a2cf21bec37d06d6253a692c23f128d347622b90be99cb08146354cdd94ee5272666c40d0f5e115c4034cb7a07a220a64bc50727dd319651e8abf192e32ca3fcc7f915a1317693e9482988f2a443468a54987f507c61dc32705dd30c614f86d6985f1ad4a728dd703d613ac3024c1f843e3c124dfcc5d0cf626fa60ac0bb00fa0b8c60a4b1f816a2c7a60bcb291051305603d80b128d9302e8248b4a98131b7c0f04c078d2a01122f1c5e3269d2ff6312935097f3158c2e94bf7ab62237a5f7d04f1fba09a25ecd049071d2f4e40292a097a347fc98d867297972fdc6d14b3b85f63f4a2fcc5ab0bf12b7e59d8bb116762b7a5dfc4070199002e0058f5e972329845c8424f853e093a5dcc68708a12eb69f289e51ef12e46af8867296bf0bd45498cee96a3343c68b821b19c92d3e11e80cc96973f048b5426b87a251a20acc56902b209aa598d2b31a220dec1b48cf681c3010c0704b2b8a0e3722594c61b1dd22da2590d38718752c3e1fd8dc495bf0a7c56f443b8d3602dc155828b0a4210ec1344b09838622b443394a88ff34a9c9d387f8960312042788b0a95f7184c58547cf85461f3a574c3bb00052b3e3448c0895831c4c33741f39d4607ca50cc1f5106f259c50c4399873220da51fc1c51c6522de3ce8a3e88a30a7c45b40e987ee11440744ab183ae0cda500c60d1bb2007a4dbca0113821a144db4a018d1a1a1c5004915922a2ac255bc56f16552a7611889188f074c1422042a58f060a9254bc71921d91bde1fd86f695132c3c605808515392a0e0968ef894f33ae40f04a6d800234a40978ddc87d724e48f483eb0a5129a61bd893894a719c433985b10825292e3468687187d23464688e391ada04bc73f4a378dc219c21d1cbeb07450d661ac835f151127b6ae689ec94232844ae349f3838e27ca4f3d29f13cd28b637e85d2945740dc7d64a118e26540a4fec483188d27ce0e08a4e93e31ad42d5947091b32eb456188d920ea32da4f6cc330d1a2cb24f4c75519511e965c882f9161d1ac635887a515bd279e062888a8f4b1ac43d249e5818e090454949e397f22efc1fd8bd8936b056c7e482ce935f280c50982e7145d269639e88a5134a419a0dbce97241206dc17849a5a7821a0c59e499f8abe4ee24acd19f062924f65159251020923c68ff90fb0cdd237604c802e91b32eb417d8ac2917b3244523810f16e9228625891cf0e224ae21dac3b513ce352209ccda31dc604e4730489d8ad643ba447cbef111e366c1e38f40911f0f341df8d9c8f9327943e489ec89af16cc06284d700fe288a426d1631f8e4c5a40dc38703c11ef60ad8569092a10442a547ab81964d823cbc49127511996a268cbc81d303a423c45f38be6) (q (ReplayFast.packedGroup 6 0x14340e681f900060bac4ce85a50d2237643a2871518fa06dc54780c7016a032440c86c9013a268c47c81d928622d1c07e84f30235268ea5a8806933b000c0fc82b903f607d42868de5134607340db8959016e0fc4279899d013a01824d1c00303ea07ec17587450b8a1c5463e8bac8a1b222425944f3a99e13cc710850d0382464a1ccc9a90732268a468c8d1076a29d499b8221043a04b46a84b7b9eea070c0e08b7a9917005c88f4c5f88ae1b22616d18d1695301e14d901484ab0a6c12a4a61838a4af21a3c63914c2190c1a395f11d19300e1bc8fb90b9d2f1693e94c905dd0cb619680df81be14825dfc1a920d52c262ba8c2495fb1a742d28ccc947f1d5451f4af793d251f42d294c095ab1a1c941910a954307045504aa786a62a5a545ccc10c922b7c15c86c3104a3cfa32dc3f90cb52a1e3098cda93af1c6475846f98df24b3a43cc9d310f2275c1af933c950b4c1420c4a378a52130c7af49dd8ada523c88c455986f64462216ccbf0ab231ca0dcc8cf037210b24a3d35b128d26be08f8a5c931b246c1c084b6927b44541c584b28227010c089482f9f7e20bc22048e998860d8c639442d8aca10b245bc699146e1b8411e8bbf0cdd178655385e0885b122421648979a6e180a2f0ca85150e178243dcb250ab22c4243cc9b31bf227723fecd37246919963478a3681ef288c33a845d01ed177e24990168a0301fc03d8268894343446eb43e18b56225a1e4c5b324690c8e0ab82f485cf057c10942198ffa1c4c2ef415f8c52057c02a808d08a2057c3b8800300aa08642b692031f1e3da439d88a5114621bc424939726a230f457e868909122aa210cc15f0ee2000c02a89a50432480c2b48d9b1cca1cec455887b114a21bc02a82e7242e1a24ae688790d4635ca10cc15f134a26bc2808ad50941057e0af83c903ee07c4001805504324acc2b6888900223e3c1a98f6924a21cf4452886f06462aa210cc45107c208640af83c903ee07c402a8d571182166c6b991a31a9a301c87f43e182be1d04452886f26a21402191c689188108660af8741114a21bc9a888a3109220fc1e481f703e2015428089af09420864846856928ca0c8a10cc3e1043230a4609948d18390f866308c4f291a31521e4c5b700aa057c1e484ef08a215b499d91331ed20d4c49e43c982be16dc1e487a700aa000c46087410b361bf445288a310de214442485c106a622dc2b6933b22660b7c135893902923a8447486650d460f8464f8cb31e6a322245bc15f0b6e0f243a088a5107e34f43d48219192a31023d4cc0d1b9231c20afc0550f52057a357c40b06ce16c457b4451992e51420afc5b700aa15bc0018451114a228c4288849131a1a4c87786af1002057c19a8f6926e6062c45b81490d4623a4332cbb90cc923a658a89c5164a2b44a468b1c8d5f26344748a8b0e7201541ff84ef000616ac1d6873124ba1c5424783cb02461abc2724a8b8e72270c22888a510de37e42ea48e9931a1144452886f1162000c02a8b09079623a4545868b19292c264c688b100aa000c59e868307961e9c59988e98b5611b447443e18c160f843014afd9916290c5b78cb9291a3292545cb3d1bf233624c6c02100a90d1e1d383469297222406a44518e821cf4391845091f31b1491a823f005d23a669b86fe8ffb1034a0846ff8d2648d43379539177d1abe349858920b256b22efc56f081a1ebc735815b1bce23a22eecb77123d1446486894e8a03357461e44a196b204ac5ae42e785ce30da228cb671d8e144427d8b5310022d82199c68b0ba506ae5998abf0ffa32ca02ac0550425036611c831480ab16dc02a85df14e5015606c800300aa1bfc3918f6914b620048008b5d1d8e1d04452883f094204044e740558e7a2294437935101b201543508003035615ac1b98201aa0a34420d5c05501b206ac5628c6f06ae329491c8a4283571cf4452886f00aa03640d5875f116209cc2cd85ba83571cf445280550bbe23e441f80d90d0631c45e28ac70356329c4b18a44835726340d3405583563d4402a41ab8dfa1bec3918ad116ce296c6d9868b0aba174a02ac00301b2114440084ff0a0201543af81ab01b220041b985b70d26057c5af81eb1c7e39a43d38201066619ac88740558bba057c5628cb900aa337a2eec6af143a28b2280c45127c60362228c94b0356036439c873d114a20fc4a589a50ec237143af850118060d4c6d988a3109216dc5458b5f03d6177417e8ab9158e26c45578f8b0f4e1144a46859b157e1a8cacb8aa495171a4c801840d1f2a010c08b49a588d6000a4a5c5df0d5e23e63599067206e2a7c68f8c608d5f1d5c3ae89a48bbf000c23580d88bbb270c52a8b1d12c62712253c5672556069a226d30506a10d5e458800308ca11b448f8e13094d0a9e04c83771f29069e206825923461c4c0d342738472468c6a69223123d057e20684891002376caac81b52959036631482130b6e057c06c875f04e62d649728c3c84e703643af87a70b6e23e40fb81f102be252c61b85ab047209640cecc6505ea10440b1802e81b30d5c2db815f0cfa30f4341867d0b6e000c18b88f90486057c5ac8d570e460c0c39e8c37115608142ce87e310f6177411182250bbe09cc06c844d0d5e067415348f98c5216dc0af8afd11f2297c5454afd8b6e30b49e68dc7145923e62db815f11f2) (ReplayFast.packedGroup 6 0x2662005c03b02ce008449582ad1bb244a46558e690062331ca6a81cd0a56527c6ec80031cd2375c454927d1c3e3d3c6dc8f5d1e3a012c068821b083e3cec0448c2b03621f6c835878f04063f640058ef8807701fc3b6803b0d2e1904893802122ca16946ec878d23a24f0c8f883891bae1e5c05241cf839e0efc1e68d708077235418c800303620b940f5801705ca1db401091270d1e34b48888f0b0e9200ec0918f270e9e139218cc8d505ca07ac021803f008e006c3b680b708de03bc076919f031206443478d2d22ca331c176854f22be00ec66b8fd909ca13bc3a78799266e234436d89f714721f24447862b06322d447e24799800623444e8887913b51e4627d936a8de31a4c666442f8d360ac41348673085e4102355c5a51012502434e8465100d14e61bc8b6889bf137c26c8fc0889740ec22544bd89763ce21ccc3990a7226ca25dc4bd1d3a12ec74c42bd818e0af22dad4cf1c4216d46e0813b1a9d16d67108d351a7114e6151829b1381148e29182a3053e2b5a291cb0d05362e3a227c4fd09ee31821ccc29f0536277a1c9c9d514290af605a82bc8597000c175803b0a72000c175839900760b2c2278ee10e56148c0238bbf03fa430c0f483928a47446438985b4889f15b43a5874f0ed64034899848b008e113a165c00305d60e64770803b0e560b2c29187510ece3a841c985ab0b5e16b43898003192607dc4f2895901961084279d3fd1cf21812165c00305d61d2c01d863b05960e62131c26305710e6600182eb00761cac1cc874f0e9a16d438985a30b5a13cc35580470716420c88246ab80060bac01d83990e9e16d4389879109e516d639587150726287c70880cb084113ce291839980060bac01d872b09e61d443b3839911420e4425881e5008e287c2468be08733000c175803b0e5613cc0e685390732492c63f81e08a731cac63f8a9489e7000c175803b0e9614e4279453f805624f229cc6370e5614e402390490a7e0e2a29ccff916b513ce00181d905d61d2c01d81cd1ff20e6429c8aef09e514e6a188637039a1cac29c8cab276a000c0ec8c7f2abe325229cd43100063fe42398e7503b2160ca4c955f1ded0e660018398889f10dc1c543938e2a0e4ca0741cf9dca0f1c6b7417185724a84077844e8263032c850403b9162000c17581310eda05c44958523116a04c400182eb02e222340528387039a1db401d8a79162e3ae48868749265e50c460b92090306533ca4c8db71e9a0f047aa403b8262000c1758171014a07346f2876d00761d44a18934b168e3ef48038f5e807722d444681cd00061834a18934b0d5600ea0b8c00305d604c43b680a5039e1d1c378853902e220a229cc0030f3214e43a49209151e05946778fc10e2a00ac2da94d5000d1bc629181ce8a7339a49c680b70629073e00182eb026202940e7879923d21bc4ab485388de3073c8f4800305d604c43cc84b30e922a3a0e7c131014a000c17581cf070e10d4a2341cf916a07346f28131014a000c0ec943109e627dc53c8eb90dbe1bc40e78c9514ce3c4c6d38dad1b760d7c2ed8a0a992b3b9c77783c11ae930b688681e0982f509c7854b178dce29e221ecbed1a762f02098c0a500060bac21e8131177e13e458b4bbf808e07c45df874d0e8e56fc15f4bbf89f21de44c695bf0e86447a5ddc191177e063a58bd09f15460642098c43d014a192c00182eb039a04c453c874d05972d0c2394131916a10f405282cb0d92000c6f282eb0a4604c2364c56d1a2104c60e6864b00060e44a1889f70262533c83580c701d50b2e052843d039a3794325800305d60ae43ce89f70d92049c09887470a464c5460b8fb5168e361c99c413194ea12b41658131027a354c10e8d50859726ac1654975843a3652256c199026204f46af444f8196113a21ec0a500060bac21e8047095a0e1c5dd911f0d421d0c21a876a895b10f40238de5014a192c00182eb12ea07c444484ad222a11ca4bac00305721e7409392f5230e2c5a048c017012112b63a68747095a412461646c99bca0ae43ce89f7024e25d221ec6c9087a148a4d4d305082526761778285062925d632588d0887b000c17586c90e9a02943258de5039a11cc1829131025210f4a9b8b168d930294325800305d607341c88a79073307644fb88b509e503ae07582bc872312cc25b87110ece1d42052c00305d6029497a90850d921a5c3208399273e22340fc83910b0615b429194611fca50c4093897500423a3435b8fcd299e5264a7d89f693334c547e6439980060bac052899d00060bac36486410eda1a5cac880a50ea21c3c0fc83911352576464a95d90d2e564400181b7086a4bd40ec84f3210a4b544fb939300c20e644cc4c9583f24bd4001837f25aa06dc9c98b1783b2018446889b093531a5c1c881f9000610d44d446c983f21b240528003213e11cc3ba8aa3a62a4c0a364c0a500060bac364899d8e8e3ba429146c983f2379405285cb154650c400181d905724bd40db84f308e63dcc858858329322c5a08dce8d1ace317a052c11b16d2148c00182eb0d92046c00182eb133a37643a580a4933b236c08dc00305d6046c3a7899c935327ac4ac499d9bb207d40fd852302da004208dc00305d6046c364c6410eda47b46bb411b83f607d40e6800305d6046c75c81e10e8a171438a8c7d060a2a3a08dc1fb03ea)))) (q (q (ReplayFast.packedGroup 6 0xa2408b840d08122fa401788df0dda1dc404e806b08de28aa04ec09d016e2562035c76d02321dc410986b1022e1fb4235846f0dc61bcc03581e9298622a41b38cd0851306d446c81db06aa08642b392ab0ee21db400c893b05120b744f28f6b08d61bb437983f10086046410986b10fda00fc66883670c56018453f4367a61a018456141b591b2076c1aa82190ace4aac7ea836712760b7414487b307f210140da4289802e1ae20dac01927ca05243b8801b03b21db47b5846b0dda1b8c9e882890a56527c11581b50477557c77c41b5990a046400f88a90d6251f459b94410b36472c0da823a9277006446c81db0432159c95587b10f6610342a193e48f67006c3d943678166076c1aa8219022e10345d181db06aa159c95582190166045c2068be9081200bc1b381e9233e53e417748d9816624e235cc6ed1ee508ee664871911b102ce2b392ab0166122416e823b2836376a11dc0b306aa1db42b392ab07020db40ed848905ba2fa4017877110323dac11d93d105d50d9e11d93d08167011c2b392ab0166103435c8de7047a3daa059c0b306ce00b4235838c86cf076c5f480b30ace4aac017893b19620d9c1a2856706aa379c0ed82190ee21db42b98c85295a530410986b1166e26225f4c029202502ce5f485672556076c0598aef1fc12fa637683549747150c7f04a119e663c5c10d8db08f671a6423593b50226110235cc6990ace103450887b30ce6058435c8f6a931351f408c8cbf293e3f3a2a0c241283e44b20edce750ee2305c2a085672556300c0498de717d2119c4b293d10426026c04c8c071cf62e8c0b181db288e33dc0fc82ef0fda262492788f3221a336c04d846b11523bfc615cbb5197e07145644c178a82159c9558de704623daa603d1892b162faa2a0cc0708122fa42a0808117cd301e5f48409080a1504014801712e2206417a846f11fd2fa62b389bd17d2159c2a28495137a300c04c937d19ed300e2b38de70d3244f45868f6a97d3159c9be840919fd2f9e17a82351c592cd61d68731166a1464aa24be19a6e39025dfc5431ef12ef6118830b05e52e9e0fc82188c5b05243164af1a9361f6c4874a958b4a05b2520c7130b8e12d20cfc483033d25d6539874092df2dcc5b686a516dd06c60d8899c8edf025413446d395e24ed2365c96f152a011c88443d787ae2a52270c2571339137e35282a30da5136e85c8d6a88f302f405f95b10d95077e011802919d106d65208c6d02022b0a0d2cce516b9019e28e872d036a069400b84930e2a171c03341a5836a1cb428e90d50eca11e40ef934f0f1a06942e741df88f200fc0ef80b505ca048a23cc1b50a3a3fac39684df07ee0dd422a847901621e3448b84db1f81137e0da851d07ee0dac27282e5250a237a1d2cd8512ea36e20dac2e5036a0e9486a876f0e5a147445881b709ce124c46f41b583f643543b2851d0e5a0e9426c93490b9e137c270876700be4854a8190b1005d017e05d81b500be00ba5d1cbe70b052c4e21a8474917f425ca6843dd88a60f7445f4a2ba19224ba503ca07038a268208cd4a50232090c515821916252b364388df894b30b8c0af487b853e2b32216d2d31bf104665898a2b085a56a408c442d823221ec0fc8ba314b2057c2164ba385d20466a528ba717462ef408c8a2b018621ea5decba310f61a845158bbd1b952e9e43d86a1174628ac6e5887b174e0b9c5deca2b177322c4233846f1fa2434a5d3c1f914b12e8e5d1887a843308640104ba3962628ac17280c2971f1cac3a8470d8e1a3e0a58cc68724922c647c24b5b8c86202c6108dd892fb25f46e8867296a3055c5f494d8962f1c6c3b14b0d846209a2584c14d0c86300a577c1631ee52b6e06c91a3052635ca4d7c00b29c917ae24389af23390a462f5829124d512a6254838c944f121458445778386289a141d507050501ee479807b0aed2b5e296858283a7074c066453b8a76160a547c003042529e6343910a94d7439c4ed4a158b4618dc395940f1c22032c14883b125b9282e62e8e9a93b70b9416549d18c5e2ee2495cc07125527063888d2892572e9c14f8ada9143054c7c6488f8986546c1ff48798026300220bc451082d195643c86551b6208746c146558442195243ccf331b26087c78147c989763cba3ccc00305d51e3e783878f0442087c780478f9b1e08746bf405180a201e422290468f1b13a4272848f1fb11c3653581c31a5e2e8a37fc01305cd118637f8461003d1bfe173873308c2008495981f10d9207dc4448353201a13bc38a859b0dfd1b6636e86d88dff3e243a046dba7623f6a230d4e50472002a1e6c04706f223521c4d02b05e105760ae83b68633004c51642ad8c7a1c343998c2e826b462c633400b801611ac09a41a988c2321a09ac13511aa010c0059539055a01fc0d481d11b9d0ab6156800b262a11c403f891121a50ab6a9c813511aa010c005807f035306240a98dce826b002c32181e700fe00846ec836b23e611c4234953906fa373c4888bbc807704d409b8d78801700ec0a6800b009723540218cc6801700ec010804b029a002c3268cab01a316ac6eb8e870825012e02580208017002c01040a5a2be0782044c3d111a9002e005804b807611bc2b7869900fe053446a8e69008e480c0c88441031e1b8c33681a90dfd002e00587670076053446a8b2f0ee2) (q (ReplayFast.packedGroup 6 0x17ae5968caf17522aec0e2829b20ee4e3c122457b81da414446b83b703b111f6295881a888b0c2c55843a180fe020405e80bf22490cf601182ea846f047487380230f3104ee19e84450741047628c88ef1bc2461c03483e706f60da41bc83bb004607c48f48f9b1f1e1b2c458813b000e047209dcb352ace138a08ec02f05d61d9c3b48de5023a414411b92b51c3226241188cc1216e1e1c23e815f14ea4cdc09d89a688fb209423e8a46846f095c61d41b3805a1a542d982370ce105beac5802e81af22c465b802e804717ac0fc802311de1cd42438fc10a32302c860811f12f24a7c02383691f8e138c0908588819f1dc45d0405f81ae036c6cc4023804607e42f58735090e302c3648003090e1cd42f581f900460b9460581d925e62d2c1a58fc126fe166c0e68c7723aa24e427788a90c9a557c0e78ef517da15ec46089e2804707dc9798735019e420c0b7805f023e0b84350856b1c56008c1728b89199a06cc01193d11ed61dca0b7c0cf0d4215ac24392290e6a3f0468d8fc701623d2428040cf890e48a40fc838b096a17ac243922903f20e2c067405fa5e6017c2b5856505ae05bc5f9405f890e12d439a84871f8207e49e3800325e648a41c58fb1090e4f1c10782e50ee60b5c5f9805f1941333639a811f0bbe0bb417046718ce2406433a4a0d802e011c9e4911902c917ae34a8735090e07dc97885b30b4a16c42f58a0d023e177c02f8789199a564c3394ccd82c641622f5c48725e216c42d2810b03ee1a54666802324ae17ac28c8bd1ab262f42666c48725e207dc34a873509ae035403f95c50dca288a506c0d513ce50622e1ca670c4a1c3201dca0d0076170a664c5c708ed239eada802083bf0eb447386390bfa168c66981df0d7e245c16b80bb2982416427243338b3a184c1994a35941237840824a319462184c30c8a34946328c43128a3a996f079c9b78fe29963247c1784217842e032ca994c979cde3ab40968ef6960f344c38a45c39abe04fc744445f8b86117cab49107160d170e24385c322991f7e30987de91873a5c46184e4960f2c1c8c845c3892600ac00b85c323a913a62478f7888bf121c8ea84e908be139a640c5cb24952c1e00b801b2966048a2e1c7150b8624f22f4c48f22562c1c27244eb8b5617a4275866e98ff16ac895866b0c1531b607d809c851b115c1464c39890a30e2631c0c114052b661a9913293572874a01801f296253d4340949d05fa2ae45528575155d24ce4d589331b2926ae71289aa8c2f2ffc14f861694930ba4ac44a1b8a36147c4ed49f383b223424e6c2fb21ea203a3bec77d1ecd136e26d8e7c934f28c44d38a1b139926ce4f989b293770b948d0851b059526ce4cb89b3038a26ea4f9c9f315b22922503c6970d3633ba4e9ca0713a530e627e8c388d934acc364417985f21a2c3f8817924fd14fe8f48cc30a7e0592618c157018a1a4c17785f50ce117e63b885f9004111be172846e982f1cac80e4c078e3243ca601c0130e792f7e1518b2289bf19ec30c84de885b184c14d842c8f2f1a0c311835b28150f5e2d289f50f2e0d921e0c86f0b810dbe9eb83d706dd073e0e783c08f2315b42449299238e056c3c8834128f64734a484791a3ba08621cec55507390f7e35a83de895322c431341df802e077a1a1c34309511bae390879082e31bac0b8498d8ada2632145c0bd05152cc62b68b308ccb571c3324b0d8aaa2c32577c2f915dd2e8e2a991588d7f16bc74940098d7e00224a1c94302312bb600f8aec829f15840a74b8f80fe34925b2c71b196d0e8e01683a28413124410449bd937a32c2342c68518612c8e34286d6961b19fc9cd4aef8d0e46b2561c623163528660fd8a1889af16ac26b4a979162434a367c5090d9e0d8c99e4a7f96d2172c50ac2e505961b2e808876717bd0dbe34b836f27ae28541b886ca948322c486b93e494571d9c89c8eba887756e456d91a3087603624c4c2571a3a1bd249dd5911b1123667e891a2833f20fc428819e8ddb375c35a85ab1ff249a42358c6286df18ec1b78a148d7319fc94d43df8b561db4347863b0d721bd21dec3bd1b1a0f7a327c36b25990dfe1bf856b00210aae1558b0c8bf31a3c0a6800b265e2d6a2f3c40d0ace418c3d885e715de152a09cc3b505a604e22c6ce9f1b3204bc72f42918f3222c4328864f0b8a17240fc81f528ba07ec23b87b1116a23645d6858d05e2566c07e829111be0d34337458d8ca207ec0fa88b10f32171423b864f28ba17243d881f911b22eb444488b50e660734376800321020c4c2fc858d1786149c0ec85b50732526479c48d98ca2172400187b39b9611ca376c0030dda1e6215fc8b1057d1bb609882bd01de4a8448793d08d73440c9c9452f8c86414a237c76d0c761a3c35a8d2d1a561bd2202cd871e790f067788eeb078235e21f8d02523d50f3e5b28c8086cf14bca4643558b3e2a5a19bc6250b810c361868289066e28e4308846114790cde18682890026015451c430d861a0b74a8d816d14810c3651c8a2f09de2964235830d0d6627844d88a0305f61a24733430d88d614642308a3d28be547450142dd8b4a546a144c3791401076e1bc81da80cf191403341db8c7237620dac637171d045e08081c1164502ce05983cf078a3d12059d06f1b450276186833680d7236405981db06aa08642b392ab036a) (ReplayFast.packedGroup 6 0x1ef446f4133800207ec0fa81f900061ce4038807300ee1dc434b91bb0bf211c450c8643261e04cc0bf801f0a82383a0bfc5a505ba20242b841338056058c4b883b719360c2c4bf412da4363134222919e81ab24b4096800102be25ec0fc8913114a1fc434380d4825b0b8c49640d580e601dc12740a7a6a247ec8cd4001835624b400080a71225000600082fb00ea01cc03b829b01aa04b4128875d02fe1f2c409907681ab0354000412d8fea204483b4001800223f2053c0a712e503560e088ea814f000447e81ab014e0bec49640a78aba029c4c981ab00ea01e40398969125a465c0e287c5109e3fec23f8483090a14d44a9895f0ae61cb4011851b036e139a053c99312e6029c1728922814f06ac49682c1000223f417d89930aba465c0e287cd0f96204c48e898b0eda1a6c21d806b1d4e26144a489530ea619fc58b40078e324662002c56902b6479c0fb8b51046a2fac0b79411260e50f2000c99303560b940538005004201c41338157000e0004387872d0e561d0c3a2874705962d0c06a830719560e3c46a803f21ed03561778315231e0a2c40240078ada29ac50d9133070a0f341b480c505de0c543d583808003099c0a980a7000a00840008f8d02ae06dc038800701aa061402180c5025a0bbc8a5918f014104b611f8e6912f21a443f48dd881ab01e40398de31bf604b4475400780e24c14003877529a9001e0ab930511be010c734851118621eac4d4400184ce055c0db80a7000a008403880730002060402180c501aa001c982802f0a220fd424c400780e60004827807900ee38a47288e3d1a8654e40058133210e001c72c43f5847e1eac618881c84cf00141789209231e33c402687690ece010c98740a7800a008417289b4800f232446682a111c900162ee8267084a223400380a7214e0012053c07500e601dc05a80c902a637a46fe891105e1001613384250ade063c2128b4304ce059c053800500e601dc1fa82ed25b63834835877b0e9a37d46ef8d051c150fd61fa80b701962a5a1fac267084a2234003842907e9001e0fc807100f201cc03b94871c12326c1a980070462054c48c898b130a24fc4bd867b2336167c31191fc884b177427a876d174210922eec267198d17565dd826884cf026c133876d0d362e849cf8425823201d403c807312d225244a9918b10aa20e42ea842506c6140a2eac6890a0707e44bd42678136099c27ac98b00ea01e44b98969129213d478690e7106648b44a9426784ce026c2b48e3b163e4332133c15b04cd135e26b825884cf099c3b68973013601d403c8073129213d4873898b12d2254c6d591a5231513d603a807900e6262c4b4895f1b56469483e4267830a099a204cd4d0d2a08e42ee41ab85d2264a0bcc17905ca336a0bcc79702f206ac4578815114a1fc42048b3328920c04177822b1666002c4438cd88357004c39e874128be13bc80785d482f3004c458817903561cf43a08cc528be13bc7c88a711c0217520d5c8af102a10240d5879682f3102455f81791665102627a8c370026102427a850305c61acc40d86890e12249455f481b8dfa4f543848abf0d122fe2281c1f9198913d62048abf05c61c240fc8cc50f2e1c5c51e81c109ea22944578815063e0c048d1891d17e2335466c867d00d6287444144f5947a004c7bd87411912008c2ea440983f2102427a81ed193e31ac2ea8bb90aa625d40cf88a489eb004c0fc8cc5147a30dc344812b18d608dc364856d1912517c1a98b510a0609c45988bf4881307dc0fc8013116215a40ad91e722aa33145a8816f046a1254a08937f08120d048d78c370d92322427a8c6a8f2f0b8c5d547918d3a202c6e5431984721a548d191cd0bea19ca167cf3502924732137c2e705c61ce418c826f05ce004c167856b0d16090c95988c1114a21bc2e085bb06a6166c0d18021286e44cc72b8dcb02a611b445b431985ce0b3c0bc868b04861e9c55f873305c629bc1368319143a222c2cd85ff136109be345824304de01549e68013145a0b8c136426f859e1a2c12185b70e2e1e443cb896d186e156c40d8989114a229c010808d17560be4137917f188a014c64f8a690f7a056c5c782f4931328f474785151ec21d024b6c2cf08c2206e16785b714e6206c1a988c1114a21bc4b648c18e8213bc80784fe903716dc53982cf0f2e15b43458243226600dc49c84ef04d64f844ba92810292229417c8a5910a22e6c83e8b968f2f1e44167868b185232cc2308cbd0c420a7c3cb8be31bc2320c39091f48f231a2c3d343818526362a1b6cde1006e0bac95b836d07021e7452e47878f2224e2167ca591036090c3c382f904da2e5c5c98ba5004228a42b98575059e2e6a3c3c78705cd206e17382e305ce090c3c3826d0e720b9c3c382f913b2206c3b980130d1623042cd94c117362e4c6e18b43170d206e17387871036004c3a088a510de0be4121826d004237e44f88baa90371ce4a4f82e700261d043c382f916fa229408c868b25ce2e4a3c3c01302321a2c516417982ce015412185b705c60bf43458055002628b42ae855702321e9c0bc873d0e3a20a464c41798aba046434588a5115e21bc40a85bb0b3605e45318d33173d05e60bc90768bd717ac02a86890026206c3c382fd1af51e1e2f58ab90d1201542ad8786903717ac52a80550d12158c3c3c26d0631))) (q (ReplayFast.packedGroup 6 0xb043cc4397866e32a431983870e8222ac3f183bb144a018c00181f91736538c58e43378776000c19b8397078307e458e825304b90e5e1c383bb193a1c641e08ca70d062ba45cd833318aa276c50d90e7155e28740ec955f19320bec683839687830eec1e283371ff21cac19989bb18a90cde8558c9f066e0f041728b63040a327465386830fbd0f063b683c1066e327464f861f070e0eec1728b63040a000c5cd81cd06660b2c49d8c550e5a1d3c24395351b090f0664f8337193a16741e683c116390f361c3869b0d42329c5618c1c8783327c19b8c9d0b3a187c1c383c1194e1a6458d8c1c878337e443b87e527cd0cde1dd8003078207e419b43c580062e6a1e0ca2500c6327c30f83bb0eda1a5c32081cd07820b0489f43c185ca2d8a1c3ca250a263262199c33307030f0465443338666126c2db838117b60d7c31583cd078a2abc5ed876d144a018c3a79127070e07346d4438186660e041b185ee87030ccc7f58c7b07020f7c7fc8c9f0b3a184c51287010b790f7e19982e51fd631ec2408381062e13bc24f8c99144a210c42381c710e6205483b8ebd163a10ec65243cd86660d7c31583c5079a210c43991510b8216f465286890b3a30743768c9e879b13bc1af954f14490f163158ff905ca327c5b1859d040a16f443b87e5215608921e0cc9905ce004c2838741115a219c1c0906114490e0624d81188667329c341862506661d6c3818c99144a071c48e880d10de16ea199c49b02320ccc652859f194e189434185bb144a326443a8509038e4afa199c33309360c5c3498381155e15bc08c83c105f22c7411c809b0ba90f0664c8ca70546301c40693c514490e0665382a30d060bec6fb880d101e289219bc25d16390cce6538625054630741b1828b8d06502a133c687038a56bc03b425d9736090c15c8ca719321a1c14d8a25038e097450e81d91a02340c39f425d85f20a6c64c93c51026219c406886f038e1a1c12e8c5502321c6c284888329523454a018c1d0e9a1f5a12eca1b0ada12dc30d8353066e3272129c24317360f7c7fc8a1b144a500c6528c99023231543408c2282bf057c1748ca882bf000c160815f193a07e40fd8b1d04a609746f28c9f0c3a28941328ca708d6190c2388c1d19324f8468780a10d1a3a3c28a92af1c0e22ac12486ee84cb0a7c83c92a684bb094c160815f193a07d439c800312d6283c63d8ea1164e289445a8ea5021e149474842538582057c64e81f9163a07d4001896b03fe081464f8639281217f460e8c7b193213ec6e48ca70ee21a5c23882ad08d21504313422184a6086c1108f1c84a7307c79d42518e26123c3f38602849f456c15c424b81da3eea0d3c205139d05b612e88d48267071c63040d591620de40fa81fb0022143406a82dd02d90356700837903f607d400887692a2607e429c88890a1a24e4157858301aa0b8c39b8a950e29035661581d915be0ae476e40b3847216ac5f0840916f101e62b783d111422cba03bc80d04c901d60ad800b05e901ce17c833280e30bf419940578c4a0d8c1e0889317bd01267908cda807700ec7b78a1113ee02cc1e28cf5237d000603980570002012445281a718061c7c4c085ab0e4201c4490895e80e701d40008049114a03540d38c030dfa004c03986d512f501d64898001009222940d38c030e42004c3a0895f0046093a024c079009201d43f887c701aa01cc03b813304960354484919711d904ce02b868f01aa0c5c000873900e21ab4128836d026501e603c80490fe2094a03cc04900ea20d43f8805701aa0c5c000873900f201cc03b86cd15de1dcc484889d1b56240a129c0d500e601dc125890a809301d40f8807103ee222402b91a3000221bc12987150b56260428186110002015c03881f703e2222438a85ab13021c7c2cd804884a70b540d3404983ee000403881f10b7a012444483530fd62522128c0010e722c220d5c693080e115c33741a781aa0c5c109800080eb254c0d5825110a201d403c918b129225a402b8071034d0946428805700e201d403c825104a6462c1338903120e01ac2f38afc84cf1fc406a807300ee092a129c7f101aa01cc03b824b120909464bd87f101aa01cc96b8912835706ac28187f112260354039807705f2094a0d5c8350356254a02bc0571309029e1a986c880af015c000801f014d093e4a9850f11d5015e4c2800101aa0c5c109801f00f201cc02b8881110a229c41d8c030e8225ec38f84ff1302093c4a48267131636ac4b9424f89de0004a0483ed127e142c4a940578002035418b821300f201cc03b80570cf625ec33086fd180622943f88aef049d015e128898100ae262c4bd82678002035418b82130e66007c03c807300ee168c31a8fb704ce2a147918e1b04b6467a133c00101aa0c5c10980710f62517202bc98b0002035418b821304a22604038807500f201dc133859b0dfa1c1c60188a510a225ec425805702321a8c29b92270cbe1a043d881f9120d099e128898100f201dc33186a312f6015e34c800101aa0c5c10980710b4618d49eb94df00ae2384664956c84a301e403b85a10cc225ec340824f83f2244a0c0c3e108d630ba099c00100ea25a44b98f3512bd035649682e31246035400088eb1d1e25ca06ac92d01aa04cc0c041ab80f201cc34491e283030004171815f12f504ce099898a82ff) (q (ReplayFast.packedGroup 6 0x145c0568f6e82db0b6c0fa85c7008e000c172814d03b216a44bc8f970176265428b80ad1df1055601382db20924ed401382db00760b940aa8023090e328a0aac003119e05542b6879e82ab233c45492f5000614a41259187098630147f64121808e1b4a01dc5cb034100ce61589b304de299a013c2e525ea0d4c00e8003004e1c44387871d0e6a1ccc16a82d900660484454815503d205b42da803b148e05c482d84ff1f4a09c451c416d80062a8a0aac529115200cc97a800302da00ec00185a701da130c0ec81dd033253ec0aa949882db4bd40238003247a44f40778b1309f210d406481d508fa14fc2da84c31fd9048617280270e6600cc16c82d50e6a4bd4090820d029a14a4372816c841b04842e680270e661c3caf086c318be115c1178d62824307e42e682e5004e1ccc01982d905aa1cd497a800302420ae40f487b302d907a617280270e6a14a20b6c01d000607642da803b0026291a090c2e5003a000c0a6852909860764a678a4724a628f2013c1210b8e1c5409081f5000622c497a802705ca00cc0b685cd125247444bc8527178603f421a8439031e07647f7416d8b8e011c0fa88b111121c52090c04720920e2c214802705ca492c0239049071615ac454803325ea000c09090c303fa235488281e90686121c8a5843702da2a2c12784ff1edd05b62b5913d17910486925804720920e2c2b580e300460f32013c047004e447c013801d0242011c17290c303fa4adc35f85af0ad6194436c860a8243009c07181f1057e089417280230a524452071c0470006009481d81fd0ad61a847d885010de63f9a013c8b103ea25e42e3801d0b9653bc168945d01fa0bc200ec01d004d0246abe8eda803b024400e85b3024208fc22c401d812222c419f893101c6005cab5816d11e2528470a801d001244220b6d56b002e0cfc2d585a517a1024619f8931012205b407189e527ca2fa407e81570e2a171c677416d88a6048600c88b1067e0ecc1d893e9090e17941c64091867e24c404880b907660ec40f8802301c604843fd8c8a81230cfc498809101920c4c9b88dd3046a038a048c33f05ca22c4498816d05ea07e40f8804712f2024407e80230a5224f20b6c8b10462033419f8931046a038c0908017067e07e4734816d181602441c583af0ad620ba090c8b1044a07e464540e3916225e2013c0e3005a009c015801b06920d2c23b82271d71038e229911322be038c19b8359037a083409080bd041e566c26e811f28ba4fa48b6802f052a11ec23a81f7018e54e4178806b19dd083626a84d30bee566a0decfcb0be21374acd412181c6114c09088b101990486889915f01c6000c229833701760484acd820d0bee09dcae5815109b2010c1c081bd04a207621c0c2e5039a235c2da8a470026000c23a949f0eea08ea1acc8b10006038c1ac939315e24f421acc33722be444c1ac92f1294213744e08e2c86b3457c88985af0bee566c08f8e2c866f114c07188b11fa109461e881890ade3f32120c1510b4607f2071c0ef01da038c05a81cd22be444c17282c1066e090401480170926047c1ee945d2b360c040fe8ccd0bbe42c4121802304d20e5450386a10fa204e453a80611c2e0d644d04241866e02c48af9113048200bc11384cb09ba02c488982e51f2207c41284241866e07dc05891131f22006405a80b722be0b94498824104a2134c26585ab24e62834295425181de03b40e69113126247542da8a4700260944a4f8f6e84a302d405b80b122be20ac7e586510dce44341288f6b09d600842b8424185a6137417792f10b56090219bc0b122be444c10685f729420544a6082d103ee03b405a82ef05e205949b98333801611ca12ec6952b7e294a129cba913de2e4a123d18f036107fe20586aa830318f40c0415f840a0a8c781406d92ae1c92031c06d19520b9412381ff163a28945b1815f173601b4654806317b618fc39583c1193232741998c55203e147c08e91a10ece3d9463d8ca7160e043c27e86251d5d091e6f281ff163a2d8c64f8205144a057c5cd806d1952018c5ed81b7048e32741998c551436047463d810f1d2213f464c4247848e07fe5128b6302be2e6c0368ca900c62f6c12e876d04a63fac3238c9f18f60814087842d193a11ac6568697183a4eac64c8c552b221a3438d873f036e33ea036c06317b625ac03687230e3e3bb45b18c9f03fe2c741378c9d19a617f449485fa83ff01b43918b631dda018c5ed81f9023a0cdc64e406d92d601b464e826f0c520b9c58e873d114a21bc0ff8ca70d063aa47c58c9f0b361ccc38a81f1044a0cde62a833305c62e6a112c1f7111107fe64e862910de4d44652806317b611ac0318bdb183a0ab434487a7193d01b664c871700c62f6c4b581f903f607d458e806d194e286401581ff2806329400f86810e7a2294ad78a41155d07fe0318bdb0c8607e458e8c9905ba16946ec8c55023220241a98c210a0e307400590050d1a2abc45282fd16c901b60fc8b1d0c5e1a1c9564063872e327419b8ca900c609bc58e4063872e0cdc1dd800317360f145b18ca90c660e1c3a088af102a22b43dc88ab0fc607dc512806d00c60e04557880f0382182414b81450602043411281ff2b3619344f94381866e0f145b18397193a0eec0018b9b0702315401181f712d615b41e6c1f10a522eda1e2c3370776) (ReplayFast.packedGroup 6 0x1bcae5847f091e2fec5e680630db6154c01b8a81168603945e0835d16160fec09e8d58836b0a4404a800316fa00343f687650cf2014c0da82a917da286c5e689f7023200dc02b8a8116862f0204ac00316fa0a8c0068b530fda1b345fa84df040a02545fd86950d220ae43258f0885531d44048c72d13b501be148872b0e2a000c00687ed0d9a1da434a86930572185c4ed874f255227dc0db85e901220bc4037866705dd01be247867726ce08f41d7806f016a3de4072893280df235c0374091801a463c44f806f80de02420dac765036a1cac2d1932909a6276a04ac7690522184c30c8bed24162ffa047c08f012a468c7e891cd1a9a0a960ab80c4852b000c0068212852300345478c00850f2fec3408af284fb2d3c332408794f2021c4134277801a1e62138cc790551095e03f8081229509465d193ed1895092e53a812f11c61632118c7550fed08be1f983e91bb1089e3aa85571105088690e8592841f41243c140e9a6ee03a2106c1d919d507a60058b5a83bf0ba40ef41e1923e384a0efc2e503be07e40778af10fb648ec17741df8c821a5c3b686f508ae077c7fc92950ea211e4388870f0e5e173c0fa82cb122e11c41a786e1116a3ada0efc6970eda1dac34b86410eda1bd40ef851d0a361cb40fd8aab27ae115c0f041df8d2e19043b686f505ca115c0ef82cb07ca07866ec834e83bf0dbc7fc41db8c0a118c6a541d5a6fa26f20e7c1631ce506f6056827c83431d548a1417384ae002a0b8c74b0e9a36e20b6c221074905569c986f48243056c40f856907a1042e2d18733021600340ed869f165207d44458bad28b9042e2d1873300261ce400681f503f618e429283ff1ce222c463e842b0b0600bc7af85a9293212b47578fb3150502be693868d015d038e05688a50e2e220c3aa8062815b004c3a080ad09fd02be3438c40815b02bc01180130e8213bc071810b015a0342085c0af0046004c3a08515021627141378a388217038c009874109de02b2071c0130e82300c38f8cb30a2a28f2056c1df01590346657826f164902be00984510e81000600080ae80fb00043cd401da1320a7c1518ae0801b02b400180d100fa0b94006860d003a0a4407184ff13ee014c29480210f262dec0ec810b00d62b8c66e410b9356160c77b40e385ca003414880ad000601f427f801d13ee14a4071806b17722d1c2c18b7b03b23bda071c2e5015a14a4006807d03f2193400e8bed0522073445a88b113ee000c27f80e308c200143bc8b470b0610f47a640e383b2533a056c0d1003a2fec00e80e317da03444fb82e5001a1834001935110e622ac60080ad0e82008ca2940e381c6168c00e89411241038e172800d0c9a07e4001801d001a0b944fb864d01a2014c2e28c0125e6248438b8119124e240449b873f12690346172800d01c6042c068864c8217038c39a82e5001a0a4445892a90b56042ca728dd70d6a4bc411e852b02aa048430581bd06263daa090c0e302160b9400682910b56375c29594c105ae17c409041558e6a17a416b8c7e8243374427240e385ca0034148801d13ee000c5ea88b502421ccc2d586e929ca375c07187152bb60bc42a1908b0a521e245a389af03b2325a090c8b5003a2f54172800d052227dc0018c5d0c9a27d40bc814d211614a40ec8b7b1d9e3bbc74285db09823bec77b86b71a95038e2d58a3281a307ec0fa85c52b6211da01dc00316f900de341871905462732006c01d001a00dc17281cd13ee000c0ec8b7b007621e46bc8ef9027a390a01dc529004614aa006c03705ca0074006807d0026034401d8bec80fb00741728c00801b0b9400e8c01003a00dc17280130006028c3c981cd13ee014c0ec8b7b14ee35e46ff8a81076a390c09e8ebf1df2527403e80f90a5600342c240d1800607640e689f70cae14aca4f8c04815b2bcc5fd859f01a100de17281cd015a00da068c5ff16f902b600e82e510f100ee1378af2806f00744fb8003006e00ec261900f293d00de294852b0e6a121c01180371652328a01dcdb9182a066460282d722ce4c548628220804f1ccca7782870c01007617280270076007426191d5293d007601d8003003a0764aaf80ac803b00ec013801d039a078430682e52266527c0718473029a4434326856902421d04452886f02aa3d644ff84a101a1055601d82e5004e44cca4f8003003a0734071899903c211cc0a6864d0e6644342b48c09299e559c16b860b264a22d2090d133293e291c1528ff481c70784001856f185a19442e48dca815b009c00e81cd192900ee1728027003a14a4295802325e614a429581cd1cae121c25a8769000600dc0ec874913d611cc9c9803b00663bcc2e285a5145500ee01b8939039e17143268cef02163f82013c0ad00760074399802705ae172c99440ad803a00ec05682e50ca2011c39990491902112c09080e30ad61b743c281fd02aa2eda056c03b003a009c16b860529de0d1405686e3024102b601d801d0e66009c16b94ef0c0a16ac91280ad08ae2c4c7b2924a815b00ec00e802705ca1ccc16b94ef015a492c0aac0230a5102b63898ca280770b9401d80ad004e0b6c82482d30006011c925838b02aa1dcc8414155808e05ca056c5c70076172c01385a9179d00ee013803b02aa07d42e3800305ca05340fc92f505b60b5c0b68c2b002616a44bc80bb056e))))) (q (q (q (ReplayFast.packedGroup 6 0x518a0a0c71910bd001e0fc86a104d20a5c1778301021a33445da8141133a1c64564800d05f6009c18e8c73101a1584437800728fa4dd4670410d932a000c086856f01360a44100830b123108062b7809b05222a74177410d83f233441ab810c828305040df921882fb224c36b41418d420504031806b1b9505060f68417197e31cc2a8819f10c24af2003c4a7176a32fc6158ac900c6155c4f482fb000e338c35082392346473437487a10602052466d8a8710b221ac18f907d0b3a16f44068c9106a61f1c729817d18e61274530410d997e018c56486a1132a000c1718027148e105c5ba8c73020240c44b18843107a211c4398ffb10921eeca468141192204341008239234609cc17b9223095225f438983a909d90806001846b068507762da8398831f009c08c40f78a720a5204bc313177d012638c8d20804f3924013403383b2299c4958edc804f00cc0248373034611b42b59505004e12d463b8713091a025c00880f7013600842328511229223e448f85f481ef54143ba93630a2208fc07b40978ad60dcc63b81a308da025c9b9846526c6063c0a988d703ba07ce11e84a8809300cc013880100921a7434981f305ce3da427f801f03520d1439d41f380921a8434e8679006620040318aad055e291c6688719040207cc277839e83e71d544418861197e406c5644049804e0bac2b591bb065600cc40081f3055e0dcca828583004e12dc25a8d1116be3a840f38e69175a29f471a83db07de443c024432b81aa07ce2b5876b08d6009c4008f6905ce00cc19584ff003e1cec0f981a9068b22b443384ff195e2aec80d8a3886571dcc01382e70ad60dcca828033100206ec19581fb06fd0cae031856b122a06a4082954b114a214419582f1029212d423f85328687338c5fe8ce084032b2417e8b3e80670dcc49c402785ca0d0c171846b0ee607641a2820108ca0dcc2b58801022612dc25a90ef09de0f6c1f787130066009c545434586e615ac4a28abc86870b8c23582e50ee62d0a100c3730ad61a841004125824a123425a403380261ce449c87750b0600cc4d58efc867f1c4c23b43378d2a22c48d1823911b223cc22342db83ce19c216cc56700c50b5e3418ace83ab512459641698b4a1a44a6f87671bb21dc40ea8163103248240b4858a80e71a44532807285a324344b842cb8c8a1a442e742c384721a5417783150f560a4c52942bf96a22cc20c2c2b12a7a08e485a818505e907a600682ca829b07a40a642b7a72e2ee456d42a9923e2a5a148c1d126690a0e1af803a84cf153c7d885e084431784110870f0e66099c14180e2850f17ac52f4283815a22944378013050d099e1548c6513d908862f0826700260034148875f05520ab4505945f06020a0c34481a9020a299c110906d17390aa605688a510de004c0bb42919162178405688a510de004c071829118324d442dd8a510b360a860f882250e290a462f080e3001a02b4452886f00260ab4143c179242e30620bbc17718664d4461e428380262e1c5488c29038a41b2133c739067a121c39a8211994623bc006420ba31e091c29041bb8b6600a411f914904224dba0dac5eb1865057e1608212827b0c2c6e7409581aa0032039c1eb2b2901be0dd89912411015e504826f1371014e0ab918f0f562444141403b801a000c5be807305221cac037803b012a2fb40298ff908de4e7c27789bb17f6018c4468bcd087a27ea029c09517da00ec18b807305221cac0378bff0d06014c53581f715b6030c5e6911f00ae2f042b7809b041e2ada029c09517da2ffc151871900760a440298af305f229ac08c8b18812b00ec18b829100a6077c53f81f917fe04645e68af30c2e1c6c17c8b1880772f8c18b80730522014c54081c500762fb40ef81f914922ffc579861704ce0764680403b838a00ec2ae829100a616dc38c800717fe11bc09e8af3050e0252003c91d102a001a09ec1c50aba0a44395876d1ff213bc4dd89f726da2f34aa78963087a39d403140e587364cda04ac73f13ed01ce5fa8073012a04f45fd829100062df40068a6b01862d4c4fb8bcd00c6137c2418be317fe14240ef876d224e2fb457d8bc0812b2a0404a803b85f600ea04ac13d17f6168404a805301ca2fb433e86130ba504f6006800301ca01cc2e88291039a27dc11c843b23463a844ce864b231e227c0db88d081cb07e4039c07301ca169414881df17fe00ec57982a10d0e0be418b80950ba2014c15c8619001a2d4c6f283d713b60814684815f0e5a06dc56a92490e2a3a2c2ec847f05850396148807303be2ffc01d8af305420be418b80950ba2014c361820b0c322b5415c8d1880e702545f6803b00a601cc57940958a9e01bc14889db0ed61d3408c8be3201e42b2037c2910ed201bc5ff9447012a03945e04095812a2fd409e806f17fe0a4417281df17da000c02981b500e62d0209ec06f17fe1a6c57940e580de2ffc34d87690522157c2b180e5027a06d4572901113b506d6148806f17fe077c5f68891007504f604a8291178e29ac53d40e585220b945a48a6b14ad0256148806f17fe1a6c347800300420b943f6872b1ff218ec34d868f0ed2511c17289db1f524aa420a804f0e2616bc93989e5140e151426784f280df0a4404a81b50c6e2fb4306872b00062df400687ed0ed21d9402989db0e9e27dc0db85e30e2a) (q (ReplayFast.packedGroup 6 0x2912052c0a50075052e35289d082173a8450286bd1b9d0006000801f021601546578abb1472070c28a8741115a219c02a8caf052a009ca548c328217007c02a80f5995e319c55d8a390157141c3a08059915a219c2bb400181ea015405580211996333c657867b02de2dac95388a5114622b4424886703ee28e4085814b0ec20004031805902ee15cc1e9400180aa2daca468c87046e00040cf8c6682ef15a40e4416f85c603d20a5c29500aa368400f810b293a063c9e540f5815603d414a802700aa332c5d48ccf14121fba07ac0ab042602b4455877f00aa007c6198ba917be333a055c16700aa368400f802104861a6c095817702de084c18b91bb019e15a40318b6b199630cc63387230cfe141c0559005114a20fc428904d073a518c07a857902960bfc3e1416f804204ac0bb8179116205bc002806282f31a6c8dd87712722060c184416f815a22b443388a510a222c402a801f19962ea461983fb0dd6321c14a81f7046e1cd451c8c671172518c2b981490bbe3f8c178816f067e0b4c32c417780aa4e5c035821300c602b445282df03da319a095c055195d048602a8a388217015427784ff201e282206dc02102b256c40bf40d788d62a3a053c11906f2004204bc2410215015602a80db012e1224246848b024207dc06b405580aa0b9c05680db0242229443780130d12029c2e0409785ce036c02a8689002602b4452886f058e0b8c2dd859b242e2aa42a78715145a1ccc384405594b201543108213015a229443793510256084c05688a510de025c06d873902420cf427f80550d0618845c08177151a0bec47a85bb2a9a1ccc2cd833903ee07c47274177812e036c39c8121067a04ac607872100aa036c09080a724a104ae04b80db0e72048419e80551826048434a86830d9a036c39c82e70ee64734753916504ce052403180e31e6a100202ac12b01b6025c090805502ee033c5c341778256025c52c8b8280ab015404b842302571bfc06d80970242310434d812b05f62a4414a856d057d04ae04b80db0b6e1ce40908317067a304c61484fb0e421cf4452886f114e22bc09580630eee2a449e687a1250208e40bb412b812e048438b82cf1f4e068206dc2e7002602b4452886f02f205a416b828d02421a541718179015a22944288013012e355c09591cd02921acc4c18a9122aa036c65a806285af025c009828d0b6e253405688a510de05e42dd82d7012e167c61e412b82f2004c04b8b870256278216bc0ad114a21bc009816882f3025c6068097051a05e416b80ad114a21bc009935118dd0b5e09082d7015a2294428886f00261a5452c91cd22aa052406d93ab00c60fe473685ba82f3004c146809705ae02b4452886f0b76166c90b9351114e048438b81f703e205e43998e4f00c63194171917f15320bec5c6428d802602b4452886f05c622b44338097051a05a45c38a030a1e04648308c28851b004c05688a510de4d44090828d0ebe485c63786e918d50a3600980ad114a1acc04b8c0d13ae31820a0c56b2a0a004208fc8b108ce236204bc09705ce004c0568b951149025e17381210e72047c04b82e705c60a5401380ad114a20fc453814100d6018c5628a4308a2258c6374141852a009c08c81210e721dcc73a9403158a337c0a08bae846707c45a8802e823f0b8c3508bb91b95025e14a846b052a048417380130e72025c08f82e304660a341a982f708621dcc7d842f782421a8417380ad114a21bc009866f0b3616f2146c5b70c920a34a43802703b20ffc292823a851b1dcc87442338b6e192414680272aba57c4af090f904664b6c86585252b4508ce1198c5e851b1b1414684d0823f048417381f105c6048435083a105ce0a5435785b70e72025c32480ad115e2054452886f002607dc017811f234608e40bc91cd06022fbc754921702ae1d7c0ec870d076a0c7c4ef409785ce0b8c17387330b561c5409086a10e72372c8d18259012e4732153c2a718f90b7e2a88507033d0b6e2a280628243296409042b5918a018a143c93900c509be235829484d702b415a412184de0b6c08c82df0242293c2b1828715f10486173826f05b604643ae80ad114e048438b878700c60a1c13542df8232156c2a8855d00c61e1c1438a4c85b716dc068826f138a0b9c05688ad10ce09bc570851520c10a4638b88830df61c143a986c716fe100c5214287804e0a52135c1a122fe2be210cc14902ae0bb432d918a824309b410980ad114a21bc009826b0ebe16dc3ce8cab0f4e16ec0bc859b0e661c54143849904320482143c0210426004c056875f052a1e9c0bc88ab0efe1ce44f8826f0ee61f5c59e801d16462c12135c7610ebe16dc14a802705ce09bc00980ad114a21bc42882871bc20b7c2b6882928ae018c1358149296214ca0b4c6891c99014e1b585a52b621a440fa88df02b219c4029837c829b15b40138385123600b42d982da80eb01d40a641558d223a34a92840f047a05a40aa425f9d823b0c10d8d688403003417540c382024b3c27b939c800b0014061407d8ee201f20c6c25f0319066e99f806281b7055c11c84d704b219cc3b785ab2ab901f634d932e800312e4329801f151e2dac4bb8c330e46315c39d88a5115622b441f88510efe219c45d8b232a3e52a422186a70d5215cc0cd80db09c601f40008c670f7e216c2be895b21be) (ReplayFast.packedGroup 6 0xce00f8011000237940fc85a5052a014c55f8a551572296c4d882050a2a3a3c0198265114a22ac54f8119158e20fc3f191df08d6190c111835325aa311c70382490705014e00f81f90002169414a801100a62d9c56889cf037a145417e88a511561fc441f877f010e2dcc8ef82dd06a6553c5ae4053803e00446f281f9052a1c5c02989c5145e28f410281bd04ca2294522809708d6280a029c01f03f200042d280111cca0a5439c8033082e1cec452883f00a6081402c8b2518c20994aa791c3197901660088e6500b21cea04bc41d0146205c0428cec80a7004463580ab196500ce00880010b4a0a5439c87dd1c02525200fc01100aa2aec5c58a39195e06f428a80588023004402a80010b56025cae58a09002200cc0298001003e2a3c04b89f10255025e0298033003e00440008055012e0412084cc7500c5025e02a8ae7135e057c2f58b5480a7007c5478001012e16ac12b80531231025e0088055003e2a3c013873900021a4c04b8053001216ac12b8033016a0edc56581e10292235c11f81eb03022824636954b0ece2294428814b0212565c1bb80430cd611020a5c063023206a42998e3113f9025e00f821280a716ac12b80b7018e08f43fe4033803e00042d595c11c821b04019823904e60c52019c0011c821b0411c85ab04b2570400f91a3062a07dc0f884090339007e0298011003e00cc04b8055020b0414095c05518662cb46e48cce81df01540da40978066007c00880010e6616ac38a8dd707f211fc05688a510a20154077888b00c62e6404b40ef815a015426380ef025618f414a412b9bae16ac39987150a86208484082f08067007c00085ab0e661c5423f80ad114a21440088055052a009c01986b51bae418c1fc8119029500ce008805500a602b4455877f002600042d5803302561eba019c295004e0464000869300a6007c2d587330e2a11fc05688a510a2004402a873900c6160c0d4853302924e4415c8dcb0065052e04b806282571a8c5968a79199d035e38a8d4d04b2052ca5a40538002007c056801100aa014c06b84c7025603ba0a5c25904724e82095c5ab0e661c5424b95c103e207dc6d740ef915a219c02a81a907a632ba06bd5c10b561ccc1504097835214c2029c001003e0044ae086950b561ccc38a847f015a22b443388a510a2015439c829503e2343417182a70232131c03181a90a620fe46eb8dcb195e2ea4a848aba803f00042d5805304ae025c0f8801e812f014c04b80010d2602b445788150022015439c829505c627c46e58ba9199e09b44168aba80a700042d595cb00220154029829513e2025c6338c33165a2cac6674097802204aa029c0010b565304ae081b3003f07dc23b40118022000434895b10e720a540fc81fb03ea5024a8992cd012e007c06b80530ee615c43b540d783ea0004ad881fb0d220a543278109003e004439c94090b5619c40fc809700e600bc31c951302ba14941ff80d7045e05b206bd425014f03bc487401f83f60004ad88691052a193c0fa802f03f218e4084809700e61ec400f916d014e446ca048159014616ac63e95130022035ca7980e9963e04a206bc1590a7a1dac1278f690002194c39c87731e620cd48028525114a20fc06b862f02dd035e79d8f1d1c3e3c9477c81e31ce1029e33581db039d007e0fc8295000207ecad8869103ea16ac04b80730c723fa4302401180021a44ad885ab0c6a4f5ca7286b51bae537c0f38341005e004414a9409012e0ab4573815480231ad483f4001814e00040088a8f06f207ec0fa88b111120f52008c00103f200040a580a70022007c0b593f50e7a229441f829502f213fc0fa88b102ea008406b8add01d20d4c48b879517d2018a074c0212812028c54d81f509fe18e400f87390042149461f80e91e9e387c7388f3b1eba107c0bd829f149905d600080a7029605ac9fa829502f213fca04801f0e7a229408c80d715fe060c576416b81ae00843a9829502ea05dc0b58b3c82eb035c62880210ea600040a580a70232007ca04817909fe1d04a4e88a5115a20fc433817f160a2c945888a5502ea2c520bfc2fd1b922a420bcca0f03ca17f20bbc0a70232007c0bc941d02ed05e6000814b0b46029c54788090c6a4e940bc947114ca17f20bcc119003e13fca4e417798a2419a0a5c00103f2029c08c801f0042035c0de88a5114e05dc3ad814b02f22a6a0a5c0210eb6007c0de88a50e2e05fc00f81bd114e00840a5417782321c5c0bb81838042046400f8757052105fe5638cbd156a2cf20bccb390e2e21a4562414b9cca1c5c0a58b3310d22afa0a5c14b0ff1035e0108011014e000434b8a8f01ae46ec2b888b102fd029e1718011842602b44528001003e1c5c0fc81fb03ea029c33c87690d3a1a5c2e685c904c6067c00e8d171106250c0088118814f084c00081f9014e153c0bc81a1274a063c0c141a1800205e42a781f9042602b445287f10e2e2bfc0cf80e3110615a43a986c7003a2ce41228c3c833f00040fc818f804209b20bcc54f03f20a5410980ad114a1c5c2b7856708d6500c628826d1105029e14a8739014e11ac86d417798a2220a053c177000207d40fd81f9052a05e4053826d03f2084c9d2818383f20a5405688a50e2e220c071898702ff2fa450c40a79286029a0bcc73921b505de46d800082df2b1c6478c71259e))) (q (ReplayFast.packedGroup 6 0x1b3c050404f809e194c15887710d3611a4a62954300f642fc06f407b8ed62d340c389512569013e0fc80010b3e4a4415887710c7a067ca8b846b08e211a435186bd019a0274067807d169a0744870807b02960eb439884e509da1c4c811804e8297018c0a1814b184a028204ec7710c7a11c4a8b86bd252211a406682b10af602720cfc63d08e2545c35e929108d203341878be527210676019803b06b60c84031848902b609c20c4c03702ed061640781768003000466840078002001a086c0010219060e00083ce830300041a1417f800240c204ac0010129035600080d482f3000454441778002291a0bac001185505be0008cda82d70004474415f80022bda0aec0011641056600087a482ab0004358414d8002292a0a5c00103dd051e00089e882870004157413d800217ca09ac001117904ae0008b36824b000456f412380022c0a090c0011049046e0008c68820b0004a3e40fb8002505207bc001183503d6000899481df00044c740e580023232071c001176103760008b5681b7000460840d180022e12065c001184d02be0008cba815b00045da40ab8002338a050c0011885025e0008c9080af000465f4055800231ca029c00116e100f60008ac880670004670401f80022dd2008c001167d003ea32806280171224031400180020a540058739003e07e4ad880750b4a003c3eb81ab08da0aa43b9400f8e72007c000800b03f256c403a803300c6003c348829509de053401e850700021694ad880110e72270c6598f31197a0a7c49080531d8d00f639c801f0002002c0fc95b100ea00440198063001e1a4414a84ef029a0aec0de88ab0efe270c6388685181900ce005801f03f22e9c06d400f8066002c0088739003e00040fc807504d6229441f800f07f2046a019c52d0e72007c000800b03f201d42d286910022015401e82f106521e44019403d807a007a02ac01f00aa00f60ab8739003e000400581f92b6201d414a80f711be07fc01e40558002002c39c801f03f201d40c5856f0ada00f63d48b10801f14b439c801f0002002c0fc80750b4a1a44008879506a628040de88a510a2462c0a4800f0ee61f5c01e81890086028405a80b905e2201c90482d5135100f63eb86910b4a00ce178892f05aa4c544d18714802700f4629400fa26e007c00581f9031606242b791f28017004439c80130066002c6608649037a22ac3f1800f052e0ae407d879d0452048c02d812106620ed2007c0330016015c00f812107960154008873919821924009879d1d42048c00788d5007e025c1258bcb16d5003e02b801f00660f2c009879d0246002c09088b100221ce43248cc100020bbc1858097018a003c0a187690652064401e83b4812f015c00f803300160a5402a8a3506524dcc09540578e72004c175400b8066004c14a801f0002015c34789b500160bbc18a87ab052611ac5294057803e012e458800b159604f417740338026007c0008033030a2b6a019c00104721a5400f83a100662ddc025876f239a01641528d4880970c9c8d140338002004c56d801e8027000414a801f00aa004c34a86930d1e28d40954013815a2294428801f00020a5402a80970156012c00080550022007c14a80ad114a214404b80ab047e0b8c00982c102ce1ce4057803301a2015c25c87350e2a0374176800b01960b4c324892b05721f0474f40dd8e6a49f445882e1099a13744bc800b007e461202bc0d100220154000801f052a02b44528851012e02ac93e82e300ae0c04178814902a6052c2b6855906f6049410340d180aa000400f8295015a229442880972b2602aa019c0ad115e205402a800105c6007c4588017005614441808032815f000402a801f052a02b44528851012e1e7405740cba4fa002c01f86490572097a057c295003e22c400085b100aa004405688a510a2025c055823f005e00c4334866d0e1e49f417180130776194c39c804312f2002c01f864912560ae42648f371e7e3cb420f844901b902ae17182ef0602015a04bc8b105c6455411c808f239a018c9e89371216a05240ab92a111ee1adc6a687a30ce61c4c2ac83f90269015e05688af102a0154019c1d51751007e01982e3012e007c0fc8057000256c401985a5124207d40fd8691015a229c00982950e2e0ae4055826d003a4f34071880318fa345c16a83470b960e8c16840ab812e007c02b81f9015d025e01982e30156015c04b81f103f200043478033015a22944288295002201548d1823918ca47341108bc505aa0b4c4be8713029207645338bef0296476414083a901c902ae02a8057012e07e49e78033015a22b443381d914ce02ac5048599195d02ae00982950e72008c0dc91e912720fac744830d204e46f204bc057012e03bc39c80970066004c14a80012b621694490864305ba223c29281d90475025e1718032810f00ac50c8caa80af09bc02a805703f200cc14a8027002603d202bc0010d260e8414a8027006602b44528851114e004c38b811900ae018c3aa80870b4a1aac49083f9012e02ac434814704a102ae59286eb1629025e55c86eb1549021e02a8717199e2cb44348aba80af0a540138119006602b44568867002200043788afd0e26015c85280d080b3032c0f940538c3a081483c90348067004400f829500661874500828908a231ac55f8b6d06a628f465987812a9d) (q (ReplayFast.packedGroup 6 0x52c0598773231a061c0a181b500c64aa4a3d4187833a052c05987730ed6047c0c381b500c6116c8b78f53031a0bca0c3c0f502ca053c5f340b3833a052c08f809b014203dc02b80f503f200045de939122ae02cc0198187012e067c00582f519620154239823507562c043068830833f052c5de9157030e06d413c8062830f050c0c38062833b047c04d80a10156015c0fc8001033a00cc2cf83fb033e02b49c8801f03f200040bb862506ce1b3c04b823700a9067e05081f90002167c17a862517be08ac449887f0d7106768e6811f813603dc0a9815b033a08e42d58695023e353433a8b7723620d349148ada833b056c0a4809b014207e4000803307f605dc0ce823700aa105c880419d80ae032c04b84fd269903de107819d0296056c0b781f90002107411980ab01ee00cc090819f08360fe4105816a84670014178419d833a00cc04780f783f2000407b80a10d1205bc07a80ab198208cc3ac8892846708e419186950da22c8c35182970ede1e8a07bc2390d2a15bc5a180f725b61dcc19791a2833b0674107c0a1013703dc04d419d8ca6015c0fc8001083a0fec0cf804f000a083c19e856d012e2d44598819c841f05bc02a8483083a05ac33e82f102923e04463419f8ca600040b7859d015604846608c5a830f061c0cf89648373056c0a581b8813722c4350856f013656fc0fb8233041e08f4232846d152e091406688ff050a4b6a122c153152624446fe423d80061d0c3b940f7ab7e026c3b6800501ee22c417881531ed508ee102801e845f004434380aa845b22d474b925d071108860a382da84270dec0fe420b801606d2103c16f0c2600020f5d18f0f5611ea0d9c00b028e12c20b0c1eb02dd032e02b8575012d01be2a88555019501760fd82070c8616940a192f12b6201bc05b805d0342000c8c782f102c600bc11f831480bb081c3218003040e077c746864303f201d436c814700b901be0d995b100de01646588161019906ce35b81a91d1901be2d295b100de06cc0b0827c8367050c17a81e7047a00bc06681a1103206ca037c2070c8616940a192f103be00ac1b2816305e20bd4904806f17ba0ad429542078b4a050c97895b10d2e173c103837506d628640b182f105ea082c8c787ab048e01bc0d9806321663aea105c47108d232c2103c1df0f3107ce38d83bc80bb004402b803d015a527c14d88ca8077017401d41ef878e00ea0f6c3c3007507ae30f803a83cb18ac01d41e3877e00ea0f0c3610075076e282803a83ab18c401d41cf8a5a15c20e4c52d0b1106f6296841880c7151c03141b98a92018a0dac54b00c506ce2a680628357103403141a9881e018a0b0c16100c506862088062833f15fc03141878b02018a0b1c16300c5056e0ad806282cb1254031414f892e018a0a5c56900c5051e2b280628287123c03141418d0647da08fd5c117c1016605b805882371694165407380e6379207bc69b0555035665680d481bf18940a740db8c3221ea067c25711f103262aa86f6818f35b43168b3a814b04040bb409d80ae157401e408f800a468a03fc00302e901ee438935080d73b7ca938ecb0bae3222003d0f701490016003804f000a009c1004005800e01fc0fc800100f60c04027815d000a00340358323166101ae38c806a800b023c003807f03f20004019807b009e1a6c458820b0d92001417a835300c6050c0a48ebd24de21b40658ffd01b5023e003807b009e1a6c11b820a80ff001c027833d00f6001c03f809d29ca05bc34d80c711620c4c17a81f9029200042ce808f216a0acc47b9279066e199437085b10ce62e441fc840f00c603dc0a185351e42214c3068e02811f01ec00380c705ea0c44189869b0086023c7538163045a279a047c07f018e22c404781f900021c640278301028e01f2063c07b000e027402787ab231e031c9c691550632104ca7287372609031e027807b0d36031a04ec04f0d36027203fc00700f6013c34d807f013b027408f8319056e0264063c2ab062902660dd80990866050204ec69b0566488203fc1f900021a240504007800e046403d804f0d3622c40fc8001013a0014031807f062a0b0c15580330106167c063407f80f622c4549807e818f02840b58b0e813b01ec54988b1000e013c34d820b00ff0c4403f406b820a01f2003c07b009e1a6c03588b115260bd40fc809d02ca3de4840800704d2024c06380c91fa20baa064c7ab001a53e435d8ff0818f01ec34d800704d2024c549806b009e027445886e12a5619ca003c261000d027696d8bb9133901fe6e7800c80f7027411c80330ea60bb403f807b0602013c0fc80010e3219f403e8dfd000a046c12d915c813b08e401982ed00fe08ac03d804f013a07e46fe80050002018c2cf805701420fec35c88851076215c7b68097067a05ac586409d809e08e40198753060202740fc800102ba1c6403e409d83f2009c02780330ea60004642867d00fb015c0568b3b007901ee0d68f8d009f000c027803304720b8c235804f00660c0c6f2807b0192031c15890cb08e24a443b8869b0a4201f4a498b4d04ba05dc87c91530dbe234203dc471009e00cc2cb92910d361b84332842f0ce616c403e856f08d2104a027c46b08e2013c234809d2a86075c2bd404f809e05dca8b860d03f200042cf80cf00fa01ec031409da522247a03dc05500ae) (ReplayFast.packedGroup 6 0x62202dced5259d0116009802300b6011402e80ab05c637940b78055007a004400f829f040a05dc0808073066205fc71b407385c63794722405d80b602ac02d8045024a0ae4038871b00e608bc02e407382de186468b864902be1fb4559801e80e3008c02a405d824a02740aa8883101a00f40c280ac808b01742d187fb24ba050c02980710d2207ec11f804480e301742d1925d0ff6050c02987d50bfa09da02ec0110046016c0388001020a0172038c05b0046000439885ab0e2a050c3aa801100bb05dc02a80ab007a105c06f405b80e2016c4f8827680b701c4039805d0006016c2cb405d802201c4039805d0eaa169434788b10046248403c846b23be0d4c02a803d03e6028203cc16f02c202b40ba801f05361df483b407380e2008c039800102de004403c859705b21d540374079800205bc056817511a501ce0b78001013a028c1038cab071e01cc03c803d002202840b5827480e701cc0b74079824600042ce8c851f8501c601988b101020454000859f0256008c03c8155013a01c498681e508d605aa046cfe100ea02264f29576810301e408288b1004605bc040808920be11ac07d80a31fc228640fa80f9178a0bac39a82e102ee07640ba830114da05e438d807c811300cc0448681002102260aa810500fe015401e8011015a37dc30a4081820a01bc0004079820a22c4001877100f20004040806f02dd02063b8812d00063fcc085407980464b0c23581cf1fc2058c50c405b8046017429781ce809700cc08283548047016c02580230f3101d60148fe303ce2a4cabb40738eb601ba038c5bf10ee205400880ad02ea41da037c09d002201c401e405b8a32473c0a38487201a4754700811d00b30dec3ce88d500a72a4cabb82f48097146c36593530096014c31d84728097146c8ea804b0e5a121c08e8ca280a7146c9a991d50d96012c396802308bd012e28d86cb0b964752011c023009632b4006404b812a008e39a8023090e084200dc0090d22003a00ac73f02ed004e059800f00121a44010400f8012012c029800f0ade02040ab801303fe2fda009c00300a5003e0298003007e02ac00780150141003e004803f0036012c03980530b4a02cc458800f0c1a18646ec94df02de0dac02c8c590bfa14440ab80cb15ae0c9c0098d86802b00fc004801b009601cc03788950fc202c414f85a5002a088c114805b00ea08ec0b7407582ee17f431c822d0a4a0ffc0cc406f8d0a02c2029c03f00360baa025c0b3004100fe05980750011006e00d82f106024e44007801500aa154c38d875500f202c200dc00f002a01542a9871b0eaa22c400480b102ae00fc016801b001a20dc17180ad05f2093446d81ff029900fe0ab88b111be002200ac56d116200240fd8b69012a03541b881f50006324a004c015001e1d540048053009602c4000868b0e3202b417c824c802b01bc00b804b016600843b4868f002a010c0c88089024a0ae401f8ad70196365c72e8ec502ee04bc74e401581661da404480b300421a3c3b4806f002a0024029804b016200043458719008606441b68125037e023409282f902b2034407183630c4a0a2a046c7550ec6205419280ac80f302ac92480ac80df00240598021116201bc007805903f901be05980210ed202243aa804b0d1e0494004805301620004345871911aa0bbc18093bf01590166014802d0b6603da004c0b300b201bc0b7800903f901be0258b430ee602cc4d7802080b3012c03c40098346002402a800f00962d0c3b980b3116200840588001003200b48a4851104322b34429400980962d0c3b980b31162008400484870dc64d6c3628947171e0f22004c1a3001e032c56b8009004e012c5a18773016615bc0108059003200a42d980cf0db228da02cc027116214a44c64009804e012c5a18773016622c4010860d11520024a728dd7047e102c4a38711090e1084991405380de0462025c04b05c602c402c811f0ada02340bb8def0176014c057818307962b5c065829f1d3a30d4070819080a7016408f80bb011a01bc02580b100021a2c02980e50196189414f889b051613bc56c405380b2047c05d857505c602340298176817715b4066405389fa01bc059800101621644432877f00a630e405d405381ba014c3128684823f012c05982e30796149409483ff023e44dc0a88153829602220a8c17715ae032c64b411f80960ffc17183cb025214940ad8ad7019604d4756405981660164010406f816601bc05d404b8166008402580598ade068c04088b102a6000c02c8918809702c408f80b305c6012c3cc411f800202ac312829f00060a2c6f0816a81ef00bc11f8a230cea11748d840cd816602260ad808905e902fe0598693004102f68d891248177056c00589dd0ada056ca3440b18166004203ac0750041003e0ad800e8103062c19a876a801f052c0078081016202ec05e80bf12ca06e2007c14b01660084066800f035206e40da846315810336a9c82f4801f052c0c5814b001e06e40d790ce801f02cc010811f029603dc8a480cd07a2253c017918f05ea003c0a7866d25e2352a066d44b0199047e0e881d281ef05940d081b481eb1ae405040b383f2000407a80f70136028405980050dd2239c019859f023e0bc40ab81f705de226411581510d72032c6918096823f02cc0ad82328167026c07b811f033a)))) (q (q (ReplayFast.packedGroup 6 0x2d415e955f003500a65c9813313a5005e00081e90e5a458c00e800d000622c400b8cff00520ebc01e916d099621f401f40418ece1d94032943700422cbc7348c3101ed00fe551830508f611cc50b802a807b000400e81e9000600343f68c490b56256405b81b108f63aeca2389ea805300040f4872d0945005e229800103d21cb401491631162005c1d982410066000c00e81e9001a06dc24980ff02ae07640e687ed2b8500ce001800d09c10076000874f000600340db801c805713a4904401f81124f9200ec01f00021da400e81e90e8a08243a58003001a00ac0f5830505e2230c27483dc80573e4c239401f800200740f487450e961dac2e4864b0bc6497438a8143000600340f58473060a0bc40d19576803b00043a281e9041218eca7e8143003a139440c845503910076000863b22bd006e87c93368027000428e863f15d500260028d130961001600087670ada00243a88711000a00040048023002655b41c840138002002401181e920be15b400981df028e01641fb401380020ba42b6802300121d9c3a8872f0e5607a4234808107360d3c75d401180020ba400e400980020ba42b680090ad600543238b1f0966330c1729208801300042b680150c8e12ac002c4b30ad6008c002800901d2003e17280008013000417481d900d216d2002c4b30ece008c0048069000900260008c1713b5001600082e5000212cc174856b03b2008c6f281e907ce461c5e981948003003c00080d5002900060098001000a0042000c243001200040078027002b008c0f44001807a00440508085002602b4000871902ea0954009800f0eaa051c00588fb0419004e171800f000603540008027002a22c400d8013009e081c09e800f03ee008c39b816f03e200fc4a5885d00660484810801e8027003c01180150e6e006c00988b1005625e41438755001e000c06a8001002a05bc009806e807f21b43099216805701d40058fc08037003c01180150e6e22c400180d502ee00a4015879d091a013c1038649003615b436480411bde2d2c1da83352319006e0078003004e03543ce804f002a081c324848d0056008c39b8177116a2d2c34a91a304720cb45f783b4802b003c0018027002a16ac00d95c1008609646a68239239a07dc0f8803f00a600ac8d840438166006e009803d001e005400180270146011401180d50f3a049c00d80010e3204d405080110156339c6b0401b8006009c6a04015801e000c06a80150f3a004c046800300260054007802701aa0004019859f020a05740218011013a003c17e801a808b00f40078003004e004404280a080372a9c14340158006013c0bb81f1001e009c06a8001116202cc11281f7002a051c00d8369096e13bc050817f00ae33cc0c0401b805e058c0314015801e07c445882250066009c01180cb15ae22d47508015005606f405083fb026a3aaa00ac00f03ee02cc45880d5000200cc2cf802719ee22640298369074e0d441158e3501ea1814440860d00f5003e0078013007a006c022805502ee0b8c0bf80148037015402d801b014100fe0d08163005d006e00d81f900021894039855f06c605a443a886f108a224c05986d7084e00f414b8083216a012c0bd803e80b70434007401b80aa015c055801b0087004c01e401b801e05dc171804f0386011400ac01f0186025a007c01501560154007803d015a1c6c007809d002a01cc052804300ba0ae4092801b19f2218a00dc30105e20524007809d012e016c0bb400f80e6003c02a80a1003602b4002855f0e36041400881770e7e015a007c0bf001d00560028014807f105c2524015802200fc08280ad023201cc02a80570e36005201fc119015a01f404580730022015438d829b007e375ca7281ab04561d547c2403f802202b403e808b02de01e400088d3007e05d203cc0550e36004408c869900e6202c297807f007a527c4068b65044e0d4c03c407f901614bc03f9076811700fc0aa407d807e055403980a1015a004402a803d010a028c0ba9077101a08346fb407380e601f4346801080fb01f4050407380e6013c002405d8086017203ec07300fa11ac100407d934a01ce03980aa80f306ac16c8441001e044a039c683000207e4366822e80e33dfc6444063836a51ec0314005808601c40fc800100e600cc2cf867d020a001438c80b3013a01e402b817500fa002c177822b23960fe42ca822080fb015c02a80ad016600f40fc800100e600cc33e81050e3202940634071811e05240398033008600140fc800105de08ac038807d014219f4064407d816601e2038c0b300f2010c0fc80010e32023c0a480b3013a01cc019867d000a0bbc115859f239601c41fe81050f1610741218057013a08c43b187cd0af200f405680ef02ea01f47418d6d27fe09fc0454071890a120c0388096811f08cc0214073811e010e0398043216a08e417593d101ce468c18091cd26e21a540fc80b305aa03ac0989125177e1c542d58649198204e40bb404380e60bac8e6823927a21a541d080b30086005c01581630126027c05c80bc812701cc34a83a105d6468c11c80931fa2101c22b8672808708e405980430376134446e4043a3460b5406b80430189020611c869501b2468c54980b724760a4c29090b5013219ca039c1f90166027400080ad007a01cc0554079807a0bec0564073820a) (q (ReplayFast.packedGroup 6 0xcc006c9b120be0182004c00506020bbc0f3822b05e222c400180a50066003c0fc81fb01de004c006870f01ae26dc00a8307122e03642e780b70ed243e4a2d819100c200244fc80c50d8e01e44cb871b049900560208162801b000c03382f102920bbc019800d0012031400a8163291200ac2d289bf02210056001806703ce22c446f8307122e259c00f884d02ca1132009c08d0b4601cca44916311bd002e4588003014a00cc0078047016a032400a801b14ea00fc0468013009607e42d1940900e6180c38a945b22c655fc264806111be042c01c80d301e203f40058193009a1d54035902e8097003c0648d4b014a00cc05a801b002a012c51780bb005228840cd85751e79012e05280330096361c015819a807f00cc01f8a31147a00cc00781a700523c2201fc00f008e032487f80a5016a006c0fc803f2a4a008405d404f80c2013a035c00501de00247b88997135a27e438d8b18809f00844d8403f83ea07e400182ed1fbe00fc18380bf1d1a0dac8d8800a808f417c3c74041800a284c03a8a03138a1c6c17c8f868077003c0634015801e0052019c0a50086003c063803120be2342018c00f0031009e0028032804b081402d4023800a04645b58c87195e015c633810f09ee45f494e401981c2037405380d0802b02d487c4011800a0462006c8b1001a17b41be400b829e03fa004c047000b008c0f480090116001425840098012002c388803b0131002e02f8005002a0f9c25b40098ece013c25b801506d20dec0448027009e03b4011800f0012002c06a8767012e06cc2588ad70e2612340fe90c3143e00940208069002202cc05c8018804f00543b380890eca013c065802706f607c45db40278ece013c25b401980d63b62005c04f0016114c018400b802a009c04483ab1be602943b38091009e04547b2811b00321c5425b802300162b5c007804f01120024034801501aa025c1ec85b501f6430c01584048237005406a8767009e084c25b41158ece013c0f88225096102860018043221e0282089c695018e08e40668d7317de075c2da40ed800a12c4388809f004e0392059c7c9097a12ec8bb40a5814a06b4059807b01da2a5a086cd871b79042e04685ab112d037e06f8932820f022c63040778d0e07044c1807681af018c8a240b980fe035c05c8aa0820b052c05e40e981ba03a2039c08d00e64ca2019c033153d0116016802500320112018c00500460ee487e848b095d00a60188028808300c402041038062063a07dc03103b90006237800081f3077c00040f78062094a07ac031048d03ce60b800081df00c41cc40eb806206c2074c0312475019e033800081cf00c456d40e580622f5a071c03106290386018813081bf00c429140dd80620af206cc03112b1035e018839281a300c44ce40cf80621c22066c03101b1032e0188fe6819300c43d540c7806206da062c0310b7102fe85d8000817b56e400040bb8062557a05cc03113a902d6018918e816700c498a40b195ea0002057cfeb000102b64468000815700c4a1b40a580623e32051d0d5000102867fc8000813f3fdc000409d8a3a000204cc7510001025e3a58000812b1d1c00040938e8a0002048c7430001023e3978000811b1cac000408b8a3e0002044c76d000102163238000810700c45c34081806229ba03fc031172d01f60188b9280f700c40ec40798062266a03ac03113c101ce31b800080df18fc000406980620ae2031c6450001017e3a7800080bb00c4570405b80622d1202cc0311765015e0188ba880ab00c45d7405380622eaa028c0311749013e3a68000809700c42e1404780662682022c51111cd010e018800f0fd900fe00081f902364f9201ec031001e0b1418d89c68077286c0004035a40a0002019c0310002003c5ae8b9318c2071401984b903b2284c227810f0fda22d473e8ed1043a087c73f8fdd1a9d00ce0198c670002313c03380028067318401980310d062e4c17d86250f9d00ce0008c4f18e23fac001403185d20002015d497145d00a64f082a31489007661b820516b1005e21f8df8801b376446d40038006003400b899d005200cc0b982b8802f000401481cd001a000c0db8a6b02ce005c00e87ed116219540f484b9005600c474a8d89007600d48fc892e806b29d4079933711a222fa018c0010e5a07bc0f181ed1b0a00d46c0402b8002007401481cd000600343f68a7503d21cb425c80170caa06dc53588b1005600f499b88d10062087410f81e303da36546c880358e9a492c2e69049008e2d0c2e391d115a500c60008167007e03cc0cb94d10f5a40e4816805f0fa6041c08181cb0062078401a81db1b5205c45a19160807b000c00694e1125d00ae0008029000600340f4872d036e005c45880b7016a02e43c6831524121d340ab815b16860724276849119fe0cca014c0010122000400e8003001a1fb40db81cd03d228540ec802b03be492c01e93370052299c0f282831e5a36a410d8f10807b000400b801d0006003412381b1133a0bc405a8c4d09d20cec276402b83d212e400e81cd001a000c0db80170fda00ac276881924121e2486381d9266e29d432a870d03aa017c01e803f29a21ed481c8823008604ec101819700a1010e6da821b1e6d00fe3858e9e807b3a547848f19032e534414c903900a100ae001801d03b207a400687ed0056) (ReplayFast.packedGroup 6 0x2402f800f002202ec03d8ecf1a0e081401b8a5a804b1b34004805f004e003c002813f0a1201ec5b38205018e136a010c027001e01d402d80db00ba07c410a80210a120142010c00f00b60814366800900be02ec00ec07b1d9d005e00a80070c26003c002801d004a008400b804d00b61c9c10280db00ba026c041808b0abe183c3ec88b3025e21d43ff88451b4a0b3200bc6cd0012017c30982a3005201a400b802f801e2b4410280431e0900a63668613001e026c017803d16b222cc449802912de0502017c01501361b34004809300be081426f8029007230f4021836300fa3c3a014c00f01cd00960078075139e224426f89c501ce290a010c13f0042003c026803d11a6137c02080e700710086007850900a22d9c46984df164a039c65c401d803a004c0108a45003f142465e4013800602bc009808f009613c4510401d8006001c309859d003e00740268059015e02b403f80c10105007e0018a45009602bc0568c6314410076003801d0c26167465e80ad0112000c0578c83018230a200ec6130b3a071c469801d00422cf404d8c410d9e007a00ec003001e021405780ad003a00ac048803d021e010c45a8e94803b000c0578085004a1a6c082806515ae1b3c14e801d1e3d009658a80c11609001e00a8003001e2db451e803f198a014c014802519b202bc00380ad191230dc240810f0e5209ec41e8847109220542628cb300e2071c08290771665009600a8053198a1a0c1518625004a05f400a8cc50c4a00a401f88b300ce30da012c025196500a600a8003007e014c6628a3d001e2db40678abf0ac207040618c89009e02bc3068cd90d06247493f880c800f000c05780071911009600184ef003228f4284803e800f000c2778019007e13c465940058006001c2778019001e021c0028de5008d00160218003000e13bc00c8005147a001403c803b000a00d4018800f0052273c1628d7c800b00240498087006200ec012800709de14242da807b011e22c41788157008a082401781f70009021e01d800f000e13bc05a889f0b6a000c04a800709de0064007828f0602021a04ac003001e02d4012889f0192001c2778019051e00c404280af1a964cdc2c7810c8063003c07a8003000e13bc00c800f1be200c4023c003002a00ec012800f000e13bc00c8085015e023c51c8a3d0c262f2c4e584f1008d023e04b85090055009601d8025000e13bc517806700f616d2012c003004a02bc072800709de28bc01d85b4810f28f403cc00f034e35fc07480291af900d6001800f000e13bc00c82c91aa1009600380138112320c27b8a2e800f000c00a8025000e017c004801300ae00cc00d8caf038e003c5b580c307e22aec00fc14b02b602aa009c01500060094003805f00120274009804d00fe0144007805b00f206fc05d80350aea2b5c3f98dbd0ade184c045801f00a500d6026814b015a00d4041806d00a901e6007805b021e0134061814501021edc41f827b015a020a009c013001e000c0128007020e071c04e802b004e00f408783f1116a353caea81088027000c00a8025000e027404a80131906071c03c8c1306c601f40528d6e8027001c0088025001e017c004807900260d8c13d8117108e20fc40a8861010e2d9c52d81c720ee47ac0828ad0810f000c00a8025000e027404a810f116a01f46aa401396b230a40e380c307e2004c54840798006001c02f846b001100960078003002a001c02f8009013a28840258a39004a1a8c2358a030d120d8c13d884310e6231c0508a3c804b0054001800700be00244e78075145e0274510804b090228e40128a3d0002290c3a9859f005a280c513899f05f6040c08289b0805b11ac0014025800e017c2e88613040a36fcaab8d88800f010c00180070032014c6c28007001e0092003c0030032028c04280af013e023c458802d042e05b42c38007010e11a41cd402d8006028c04f808f010a00642388079005a0854053407980060054051808508d601e41fb40a781d605b2051c0030032028c6cf80a7001e0a3c6c280a9040a2dca054c0030032028c6cf80a7001e02d401d8a3b113e16d2053c0a31b3e0a8c6ca800f01d1028e00183010032003c02180c71b0a356c16280a30546365403480a9234625bc6dd40a3801e2dca00ac015000502663aa8012800b001406f4097800a113a048c0050349022e00280f6803300640794089800a318203ec00517b101e6002838e80e70014800406b800a2dfa033c0191685019600c959080c70064058406180323e4a027c01901450136002807c809700145094047800a2722020c005162100fe0028c6a807b00145ae4039800a31ba019c00518cd00ae0028c4e80430014638401f800a0064057807f023201f4079800109de255441e8ffb00a23db404183fb00a9006e0578c868033022404b8008802b03e403180088027052c082800d806a0082005c11323460a4c06640098076010c007801900660294005830105e20bbc0048e690026055c006401380160c0417780091cd2000c0528033002a007c5188013033601940518ad70056006a00fc70f0e2622c42d685ab19fe3754027401580160c0417780091cd20bc400180a5006600540cd80650322028c29d802b003628c46c3808d0c0e0f8c079401b9e7a3c7c759803d1df90056005801386020bbc0048e69014a))) (q (ReplayFast.packedGroup 4 0x1c0078003002a01bc004801909de018c0528caf00ae00cc51c801b00462dac0e3810107e2066c55d400780060054003800f002e2dac51c800b1576007400d8013003e000c00a801b00ae041465781c707e1007e00a800f16d628e402b8caf038e0fc40a9401d802a002c55d8a39001e2dac02b8009199e017c15184df1996010c07380c700d224ca005c003002a003c5b58205147200cc02b81c10186321c00d809d199e0a8c26f8ccb0086002c59680691a1601da00bc003001e005c0138021003a01d402c805b010202bc03f80bb018500760018021002e001c309800f003a29144e78029010a1a6c1028065003d00760018021000e005c013800f004a07c410a801d16e6296c03980af002607045b092cf26da2d9a00ec613040a0074563801f817600ba00ec027038200bc00f800900be0072017c003010a01ec76940258006009c012889114aa2cf40e080af01862c52012c003004e003c5b98a5b15a202bc6fc86f916c1008600b8007001e001436686830012017c01082a3004a01a4014802f14b612fc568402f8052009c38c800f112229540178561139a04dc0638cfc8053003c4e7889113890096003801700420a8c34186cd004e1c6400781f1042a00944e789b1040a137c2b082fb1486468c18080e91a163e62012c0250d9a) (q (ReplayFast.packedGroup 3 0x13bc0318005139e25745b78b61009219f456880bd001a2d6405682d9147e296a006c06d001500160018017000e002c03780090002018c0028a21148600b40368a02800b000c003800b00de0024000801100c6029400281c7001a25846988049162a010c2348012801b000c0e38017000e002c03780090002004400c84ef021e030c1f88015001a012404c86c6801b000c003806f001229540a5800c802b000c00a800f0016001c0378009014a023405e810505b22a44063836300fa3a0200bc003000e003c005806f00120004008801909de018c025802b004e00f403580890092071c02083f10209004e81f90908017) (ReplayFast.packedGroup 2 0x82f8003000e01bc004800100c6003c002804d00ea016c03f805500a20034041869900c202ec0618080800b000c007800b000e01bc0048001003213bc0318017000a28bc6418cb901421a8c35e80e304561974440884104f64b3c61480ad157100160018017000e003c005871900de002400080110032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39048 : (runProg 6 (evenMask 217) (s39048,get4 s39048 0) p39048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h112 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s39048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z919 20),(R Z4856 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1894,(R (R Z5707 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2660,Z6960,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5001 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5800 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2781 62),Z7194,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z453,Z4208,Z453,Z453⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨Z2251,Z6305,Z2251,Z2251⟩,⟨(R u57 Z2941 57),Z7579,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z680,(R (R Z4707 u63 63) u127 127),Z680,Z680⟩,⟨Z1756,Z5604,Z1756,Z1756⟩,⟨Z2440,Z6810,Z2440,Z2440⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z989 20),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1945 u40 40),(R Z5733 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2677,(R Z7038 u74 74),Z2677,Z2677⟩⟩,⟨⟨Z296,Z3854,Z296,Z296⟩,⟨Z1197,(R Z5022 u112 112),Z1197,Z1197⟩,⟨Z2159,Z5832,Z2159,Z2159⟩,⟨(R u126 Z2818 126),Z7265,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z538,(R (R Z4366 u63 63) u127 127),Z538,Z538⟩,⟨(R Z1630 u64 64),(R Z5295 u112 112),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2289 u112 112),Z6619,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u57 Z3021 57),Z7631,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4741 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5634 u112 112),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z4899 u76 76),Z1072,Z1072⟩,⟨Z1975,(R (R Z5751 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2703,(R Z7079 u74 74),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z327 71),Z3879,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5051,Z1341,Z1341⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨Z2864,Z7330,Z2864,Z2864⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4512 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1692 65),Z5431,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2336,(R Z6741 u74 74),Z2336,Z2336⟩,⟨(R (R Z3097 u28 28) u64 64),Z7769,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z770,(R Z4781 u76 76),Z770,Z770⟩,⟨Z1822,(R (R Z5662 u63 63) u127 127),Z1822,Z1822⟩,⟨(R Z2586 u18 18),(R Z6884 u74 74),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3445⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3759,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u82 Z1114 82),Z4982,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2022 71),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2744,(R Z7143 u74 74),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z363 71),(R Z4030 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1393 u89 89),(R (R Z5246 u63 63) u127 127),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2233,(R (R Z5871 u63 63) u127 127),Z2233,Z2233⟩,⟨Z2911,Z7454,Z2911,Z2911⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4620 u63 63) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1727,(R (R Z5480 u63 63) u127 127),Z1727,Z1727⟩,⟨(R u62 Z2367 62),Z6763,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3193 62),Z7850,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z811,(R (R (R Z4837 u63 63) u76 76) u127 127),Z811,Z811⟩,⟨Z1852,(R Z5691 u112 112),Z1852,Z1852⟩,⟨Z2640,Z6909,Z2640,Z2640⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R Z4862 u76 76),Z943,Z943⟩,⟨Z1902,Z5714,Z1902,Z1902⟩,⟨Z2664,Z6976,Z2664,Z2664⟩⟩,⟨⟨Z269,Z3820,Z269,Z269⟩,⟨(R u71 Z1167 71),Z5006,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2789 62),Z7200,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4227 u112 112),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u93 Z1580 93),Z5272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2255,Z6405,Z2255,Z2255⟩,⟨(R u57 Z2946 57),Z7586,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4726 u63 63) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1760,Z5608,Z1760,Z1760⟩,⟨(R (R Z2451 u112 112) u127 127),Z6816,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R Z4884 u76 76) u112 112),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u104 Z1951 104),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u20 Z2681 20),(R Z7047 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,Z5030,Z1210,Z1210⟩,⟨Z2164,(R (R Z5837 u63 63) u127 127),Z2164,Z2164⟩,⟨Z2829,Z7276,Z2829,Z2829⟩⟩,⟨⟨(R Z544 u76 76),Z4434,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u92 Z1638 92),Z5300,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6716,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u57 Z3034 57),Z7705,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4746 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1796,(R (R Z5642 u63 63) u127 127),Z1796,Z1796⟩,⟨(R u121 Z2542 121),Z6861,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1090,Z4924,Z1090,Z1090⟩,⟨(R u7 Z1993 7),Z5757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2714 u84 84),(R Z7100 u74 74),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3983 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R (R Z5056 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2216,Z5858,Z2216,Z2216⟩,⟨(R Z2876 u127 127),Z7393,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z599,(R (R Z4551 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5444,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2345 u125 125),(R Z6746 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3114,Z7799,Z3114,Z3114⟩⟩,⟨⟨Z779,(R Z4803 u76 76),Z779,Z779⟩,⟨Z1832,Z5668,Z1832,Z1832⟩,⟨(R u82 Z2599 82),(R Z6889 u74 74),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3454⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3763,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),Z4987,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2062 104),Z5780,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2758,(R Z7154 u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5252,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2239,Z6039,Z2239,Z2239⟩,⟨Z2917,Z7465,Z2917,Z2917⟩⟩,⟨⟨Z653,(R (R Z4647 u63 63) u127 127),Z653,Z653⟩,⟨Z1740,Z5496,Z1740,Z1740⟩,⟨(R u126 Z2384 126),Z6777,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4841 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u104 Z1857 104),Z5695,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z4866 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,Z5723,Z1914,Z1914⟩,⟨Z2668,Z6985,Z2668,Z2668⟩⟩,⟨⟨Z288,Z3826,Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5011 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2803 126),Z7223,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z514,(R (R Z4250 u63 63) u127 127),Z514,Z514⟩,⟨(R u93 Z1590 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2259,Z6463,Z2259,Z2259⟩,⟨(R u121 Z2956 121),Z7610,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4730 u63 63) u127 127),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨(R (R Z2475 u40 40) u64 64),Z6831,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R u93 Z1051 93),(R Z4889 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1955,Z5741,Z1955,Z1955⟩,⟨(R u20 Z2685 20),(R Z7055 u74 74),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5036 u112 112),Z1223,Z1223⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5844 u112 112),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z2850 u63 63),Z7289,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z550,Z4478,Z550,Z550⟩,⟨(R u92 Z1649 92),Z5304,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2316,Z6727,Z2316,Z2316⟩,⟨(R u121 Z3058 121),Z7715,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1813,Z5650,Z1813,Z1813⟩,⟨(R u121 Z2550 121),Z6867,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,Z4933,Z1100,Z1100⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5764,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2718 u84 84),(R Z7112 u74 74),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4004 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1372 92),(R (R Z5221 u63 63) u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2221,(R (R Z5862 u63 63) u127 127),Z2221,Z2221⟩,⟨(R (R Z2899 u40 40) u64 64),Z7420,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4586 u63 63) u127 127),Z626,Z626⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R u62 Z2351 62),Z6751,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3118 u122 122),Z7815,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z787,(R Z4826 u76 76),Z787,Z787⟩,⟨(R Z1843 u40 40),Z5676,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2613,(R Z6894 u74 74),Z2613,Z2613⟩,Z3470⟩⟩,⟨⟨⟨Z194,Z3778,Z194,Z194⟩,⟨(R u7 Z1137 7),Z4991,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2075 104),(R (R Z5787 u63 63) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2767 u125 125),(R Z7168 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5256,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2243,Z6071,Z2243,Z2243⟩,⟨(R u104 Z2923 104),Z7472,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z660,(R (R (R Z4670 u63 63) u112 112) u127 127),Z660,Z660⟩,⟨Z1746,Z5506,Z1746,Z1746⟩,⟨(R Z2396 u112 112),Z6786,(R Z2396 u112 112),(R Z2396 u112 112)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4845 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u104 Z1862 104),Z5699,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2649,Z6928,Z2649,Z2649⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z4871 u76 76),Z969,Z969⟩,⟨Z1922,Z5728,Z1922,Z1922⟩,⟨(R u20 Z2673 20),Z7020,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R u20 Z1189 20),Z5017,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2131,(R (R (R Z5822 u63 63) u112 112) u127 127),Z2131,Z2131⟩,⟨(R u126 Z2812 126),Z7241,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z519,Z4334,Z519,Z519⟩,⟨Z1609,Z5288,Z1609,Z1609⟩,⟨Z2270,Z6529,Z2270,Z2270⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7621,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4736 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z5625 u112 112),Z1773,Z1773⟩,⟨(R (R Z2480 u40 40) u64 64),Z6837,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1058 93),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u104 Z1963 104),Z5747,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2695,(R Z7071 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2189,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2189,Z2189⟩,⟨Z2855,Z7299,Z2855,Z2855⟩⟩,⟨⟨Z557,Z4506,Z557,Z557⟩,⟨(R u1 Z1663 1),(R (R Z5309 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2323,(R Z6733 u74 74),Z2323,Z2323⟩,⟨Z3071,Z7727,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z749 71),(R Z4774 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨Z2581,Z6879,Z2581,Z2581⟩,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4963,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z5769 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,(R Z7122 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R Z4018 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1376 92),(R Z5240 u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2226,(R (R Z5867 u63 63) u127 127),Z2226,Z2226⟩,⟨Z2905,Z7437,Z2905,Z2905⟩⟩,⟨⟨Z632,Z4602,Z632,Z632⟩,⟨Z1723,(R (R Z5463 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2360 62),Z6758,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3182 62),Z7830,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4831 u76 76) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1848,Z5685,Z1848,Z1848⟩,⟨Z2625,(R Z6899 u74 74),Z2625,Z2625⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z4996,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u104 Z2080 104) u112 112),Z5794,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z2772,Z7180,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4117 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1515 62),(R Z5261 u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2247,(R Z6127 u74 74),Z2247,Z2247⟩,⟨(R u57 Z2936 57),Z7484,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z667,(R (R Z4690 u63 63) u127 127),Z667,Z667⟩,⟨Z1752,Z5589,Z1752,Z1752⟩,⟨Z2405,Z6791,Z2405,Z2405⟩,Z3326⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4849 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1871,Z5703,Z1871,Z1871⟩,⟨Z2656,Z6939,Z2656,Z2656⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z924 20),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1897,(R Z5710 u112 112),Z1897,Z1897⟩,⟨Z2661,Z6964,Z2661,Z2661⟩⟩,⟨⟨Z247,Z3806,Z247,Z247⟩,⟨(R u71 Z1161 71),Z5002,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2783 62),Z7195,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z461 u26 26),Z4211,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1574 u29 29),Z5266,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2252,Z6307,Z2252,Z2252⟩,⟨(R u57 Z2942 57),Z7581,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z682,(R (R Z4718 u63 63) u127 127),Z682,Z682⟩,⟨Z1757,Z5605,Z1757,Z1757⟩,⟨(R (R Z2448 u112 112) u127 127),Z6811,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z4879 u76 76),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R Z1948 u40 40),(R Z5734 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2678,(R Z7040 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z297,Z3858,Z297,Z297⟩,⟨(R u20 Z1200 20),Z5027,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2161,Z5833,Z2161,Z2161⟩,⟨Z2825,Z7266,Z2825,Z2825⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4367 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5296 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6713 u74 74),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u57 Z3022 57),Z7676,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4742 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1792,(R Z5635 u112 112),Z1792,Z1792⟩,⟨(R u121 Z2535 121),Z6854,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3712,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1076,(R (R (R Z4900 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1977,(R (R Z5752 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2704,(R Z7080 u74 74),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1353,Z5052,Z1353,Z1353⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R Z2872 u127 127),Z7351,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z570 u28 28),Z4524,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1694 65),(R Z5436 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2339,(R Z6742 u74 74),Z2339,Z2339⟩,⟨(R u92 Z3104 92),Z7774,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z771,(R Z4782 u76 76),Z771,Z771⟩,⟨Z1826,Z5663,Z1826,Z1826⟩,⟨Z2589,(R Z6885 u74 74),Z2589,Z2589⟩,Z3447⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3760,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u82 Z1115 82),Z4983,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2023 71),Z5776,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2745,(R Z7145 u74 74),Z2745,Z2745⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4038 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5247,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2236,(R (R Z5872 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u104 Z2912 104),Z7459,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4624 u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,(R (R Z5487 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u62 Z2368 62),Z6764,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7851,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4838 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1853,Z1853⟩,⟨Z2642,Z6911,Z2642,Z2642⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R Z4863 u76 76),Z956,Z956⟩,⟨Z1903,Z5715,Z1903,Z1903⟩,⟨Z2665,Z6978,Z2665,Z2665⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨(R u71 Z1169 71),Z5007,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z5813 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2790 62),Z7216,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z466 u26 26),Z4243,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u93 Z1581 93),Z5273,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2256,Z6407,Z2256,Z2256⟩,⟨(R u57 Z2947 57),Z7603,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4727 u63 63) u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1761,(R Z5610 u112 112),Z1761,Z1761⟩,⟨(R (R Z2452 u112 112) u127 127),Z6822,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4886 u76 76) u112 112),Z1023,Z1023⟩,⟨(R u104 Z1952 104),Z5738,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u20 Z2682 20),(R Z7049 u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z306 7),Z3862,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,Z5033,Z1212,Z1212⟩,⟨Z2167,(R Z5838 u112 112),Z2167,Z2167⟩,⟨Z2838,Z7280,Z2838,Z2838⟩⟩,⟨⟨Z545,(R (R Z4466 u63 63) u127 127),Z545,Z545⟩,⟨(R u92 Z1639 92),Z5301,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6718,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u121 Z3046 121),Z7708,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4747 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,(R (R Z5646 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u121 Z2544 121),Z6863,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u18 18),Z4925,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u7 Z1995 7),Z5758,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2715 u84 84),(R Z7103 u74 74),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3990 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5210,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2217,(R (R Z5859 u63 63) u127 127),Z2217,Z2217⟩,⟨(R Z2877 u127 127),Z7412,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4552 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1701 65),Z5445,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2346 u125 125),(R Z6747 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u92 Z3115 92),Z7801,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z780,(R Z4804 u76 76),Z780,Z780⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨(R u82 Z2602 82),(R Z6890 u74 74),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3456⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3764,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z4988,Z1129,Z1129⟩,⟨(R u104 Z2068 104),(R (R Z5782 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2761,(R Z7156 u74 74),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z5253,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2240,Z6043,Z2240,Z2240⟩,⟨(R u104 Z2920 104),Z7466,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z654,(R (R Z4648 u63 63) u127 127),Z654,Z654⟩,⟨Z1741,(R (R Z5498 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u126 Z2391 126),Z6780,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z849 65),(R (R Z4842 u76 76) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,Z5696,Z1858,Z1858⟩,⟨Z2646,Z6924,Z2646,Z2646⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R Z5724 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u20 Z2670 20),Z6990,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z289,Z3827,Z289,Z289⟩,⟨(R u71 Z1175 71),Z5012,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z5817 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2806 126),Z7224,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z515,(R (R Z4251 u63 63) u127 127),Z515,Z515⟩,⟨(R u93 Z1591 93),(R Z5278 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2260,Z6509,Z2260,Z2260⟩,⟨(R u121 Z2961 121),Z7614,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z705,(R (R Z4731 u63 63) u127 127),Z705,Z705⟩,⟨Z1765,(R (R Z5616 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2477 u64 64),Z6832,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,(R Z4890 u76 76),Z1053,Z1053⟩,⟨Z1957,(R (R Z5742 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u20 Z2686 20),(R Z7061 u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R Z5038 u112 112),Z1224,Z1224⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R (R Z5846 u63 63) u112 112) u127 127),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R Z2851 u63 63),Z7290,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z551,(R Z4486 u112 112),Z551,Z551⟩,⟨(R u92 Z1650 92),(R (R Z5306 u63 63) u127 127),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2318,Z6729,Z2318,Z2318⟩,⟨(R u121 Z3059 121),Z7716,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4771 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R (R Z5651 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u121 Z2551 121),Z6870,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u18 18),Z4935,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5766,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2719,(R Z7116 u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z336 7),(R Z4006 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1373 92),Z5235,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2223,Z5863,Z2223,Z2223⟩,⟨(R Z2900 u64 64),Z7421,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4587 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1712,(R (R Z5453 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u62 Z2354 62),Z6753,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7817,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z798,(R Z4828 u76 76),Z798,Z798⟩,⟨(R Z1844 u40 40),Z5678,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2619,(R Z6895 u74 74),Z2619,Z2619⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z4992,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 Z2077 104) u112 112),(R (R Z5788 u63 63) u127 127),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R Z2769 u125 125),(R Z7169 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4090,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5257 u63 63) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2244,Z6075,Z2244,Z2244⟩,⟨(R u104 Z2924 104),Z7475,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z663,(R (R (R Z4671 u63 63) u112 112) u127 127),Z663,Z663⟩,⟨Z1749,(R (R Z5507 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u82 Z897 82),(R Z4846 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u104 Z1863 104),Z5700,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2651,Z6933,Z2651,Z2651⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),(R Z4872 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,Z5730,Z1923,Z1923⟩,⟨Z2674,Z7025,Z2674,Z2674⟩⟩,⟨⟨Z293,Z3831,Z293,Z293⟩,⟨(R u20 Z1193 20),Z5018,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2136,Z5825,Z2136,Z2136⟩,⟨(R u126 Z2813 126),Z7244,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z531,Z4338,Z531,Z531⟩,⟨Z1614,Z5289,Z1614,Z1614⟩,⟨Z2271,Z6603,Z2271,Z2271⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7627,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4738 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R (R Z5631 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2507,Z6848,Z2507,Z2507⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1060 93),(R Z4895 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u104 Z1965 104),Z5748,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2697,(R Z7075 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z324 71),Z3876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R (R Z5046 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2194,(R Z5850 u112 112),Z2194,Z2194⟩,⟨Z2857,Z7300,Z2857,Z2857⟩⟩,⟨⟨Z559,(R (R Z4509 u63 63) u127 127),Z559,Z559⟩,⟨(R u1 Z1666 1),Z5310,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2325,(R Z6735 u74 74),Z2325,Z2325⟩,⟨(R Z3092 u64 64),Z7728,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4777 u76 76) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R Z2582 u18 18),Z6880,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,⟨(R u82 Z1108 82),(R (R Z4965 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2018 71),(R Z5770 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2740,(R Z7124 u74 74),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4022 u76 76) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1377 92),Z5241,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2228,(R (R Z5868 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u104 Z2907 104),Z7440,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u93 Z635 93),Z4614,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1724,Z5471,Z1724,Z1724⟩,⟨(R u62 Z2362 62),Z6760,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3183 62),Z7831,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z808 u112 112),(R Z4832 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u104 Z1849 104),(R (R Z5686 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2632,(R Z6900 u74 74),Z2632,Z2632⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z4997,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5795 u63 63) u127 127),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u62 Z2774 62),Z7181,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4118 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1516 62),Z5262,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2248,Z6183,Z2248,Z2248⟩,⟨(R u57 Z2938 57),Z7485,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z669,(R (R Z4691 u63 63) u127 127),Z669,Z669⟩,⟨Z1753,(R Z5591 u112 112),Z1753,Z1753⟩,⟨Z2408,Z6792,Z2408,Z2408⟩,Z3328⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z4852 u76 76) u112 112),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1879,(R (R Z5704 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2657,Z6940,Z2657,Z2657⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3603,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R Z4859 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨Z2662,Z6967,Z2662,Z2662⟩⟩,⟨⟨Z267,Z3808,Z267,Z267⟩,⟨(R u71 Z1163 71),Z5004,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5804,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2786 62),Z7198,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z462,Z4215,Z462,Z462⟩,⟨(R Z1578 u63 63),(R (R Z5267 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2253,Z6325,Z2253,Z2253⟩,⟨(R u57 Z2943 57),Z7584,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z687,(R (R Z4719 u63 63) u127 127),Z687,Z687⟩,⟨Z1758,Z5606,Z1758,Z1758⟩,⟨(R Z2449 u112 112),Z6814,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z1949,(R Z5735 u112 112),Z1949,Z1949⟩,⟨(R u20 Z2679 20),(R Z7042 u74 74),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z298,Z3859,Z298,Z298⟩,⟨(R u20 Z1201 20),(R (R Z5028 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2162,(R (R Z5834 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2826,Z7270,Z2826,Z2826⟩⟩,⟨⟨(R Z541 u76 76),Z4422,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5297 u63 63) u112 112) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6714,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u57 Z3032 57),Z7683,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4744 u76 76) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,(R (R (R Z5637 u63 63) u112 112) u127 127),Z1793,Z1793⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5754 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2706,(R Z7096 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z329 71),(R Z3895 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5053 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2212,(R (R Z5856 u63 63) u127 127),Z2212,Z2212⟩,⟨(R Z2873 u127 127),Z7370,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4528 u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2342 u125 125),(R Z6744 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u92 Z3106 92),Z7780,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z774,(R (R (R Z4783 u63 63) u76 76) u127 127),Z774,Z774⟩,⟨Z1827,(R Z5665 u112 112),Z1827,Z1827⟩,⟨(R u82 Z2590 82),(R Z6886 u74 74),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3451⟩⟩,⟨⟨⟨Z163,Z3761,Z163,Z163⟩,⟨Z1118,(R Z4984 u112 112),Z1118,Z1118⟩,⟨(R u104 Z2057 104),Z5777,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2746,(R Z7148 u74 74),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z365 71),(R Z4039 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5248,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2237,Z6023,Z2237,Z2237⟩,⟨(R u104 Z2914 104),Z7461,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z647,Z4642,Z647,Z647⟩,⟨Z1735,(R Z5492 u112 112),Z1735,Z1735⟩,⟨(R u126 Z2380 126),Z6772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3201 126),Z7852,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4839 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u104 Z1855 104),Z5693,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2643,Z6915,Z2643,Z2643⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z4864 u76 76),Z958,Z958⟩,⟨Z1905,(R (R Z5716 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2666,Z6979,Z2666,Z2666⟩⟩,⟨⟨Z272,Z3824,Z272,Z272⟩,⟨(R u71 Z1171 71),Z5008,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2792 62),Z7219,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨(R u93 Z1582 93),Z5274,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2257,Z6419,Z2257,Z2257⟩,⟨(R u57 Z2948 57),Z7605,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4728 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,Z5613,Z1762,Z1762⟩,⟨(R Z2453 u127 127),Z6825,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),(R (R Z4887 u76 76) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1953 104),Z5739,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2683,(R Z7050 u74 74),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z315 7),Z3863,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,Z5034,Z1217,Z1217⟩,⟨Z2173,(R Z5840 u112 112),Z2173,Z2173⟩,⟨Z2848,Z7287,Z2848,Z2848⟩⟩,⟨⟨Z547,(R (R Z4467 u63 63) u127 127),Z547,Z547⟩,⟨Z1640,(R (R Z5302 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,⟨(R u121 Z3047 121),Z7710,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4748 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1799,Z5648,Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z6865,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u18 18),Z4926,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1996 7),Z5759,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2716 u84 84),(R Z7105 u74 74),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3999 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z5215 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2219,Z5860,Z2219,Z2219⟩,⟨Z2878,Z7416,Z2878,Z2878⟩⟩,⟨⟨Z621,Z4570,Z621,Z621⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2347 u125 125),Z6748,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u92 Z3116 92),Z7812,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z783,(R Z4807 u76 76),Z783,Z783⟩,⟨Z1834,(R (R Z5671 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u82 Z2605 82),(R Z6892 u74 74),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3775,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z4989,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2069 104),Z5784,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2764,(R Z7161 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4055,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u93 Z1487 93),Z5254,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z6051,Z2241,Z2241⟩,⟨(R u104 Z2921 104),Z7468,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z655,(R Z4654 u112 112),Z655,Z655⟩,⟨Z1743,(R (R Z5502 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u126 Z2393 126),Z6782,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z853 65),(R Z4843 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,(R (R Z5697 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2647,Z6925,Z2647,Z2647⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4869 u76 76) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R Z5725 u112 112),Z1920,Z1920⟩,⟨Z2671,Z7009,Z2671,Z2671⟩⟩,⟨⟨Z290,Z3828,Z290,Z290⟩,⟨Z1177,(R Z5014 u112 112),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5820 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2807 126),Z7225,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z517,Z4318,Z517,Z517⟩,⟨(R Z1604 u127 127),(R (R Z5284 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2261,Z6519,Z2261,Z2261⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7615,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4732 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z5618 u112 112),Z1770,Z1770⟩,⟨(R (R Z2478 u40 40) u64 64),Z6835,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1054 93),(R Z4891 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 Z1961 104),Z5743,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2693,(R Z7064 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z320 71),Z3873,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R Z5039 u112 112),Z1228,Z1228⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5847 u112 112),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z2852,Z7292,Z2852,Z2852⟩⟩,⟨⟨Z553,(R Z4488 u112 112),Z553,Z553⟩,⟨(R u92 Z1651 92),Z5307,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2319,(R Z6731 u74 74),Z2319,Z2319⟩,⟨(R u121 Z3060 121),Z7719,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4772 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1815,(R (R Z5652 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2556,Z6872,Z2556,Z2556⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z4936 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5767 u63 63) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2722,(R Z7120 u74 74),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z337 7),(R Z4010 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 Z1374 92),Z5236,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2224,(R (R Z5865 u63 63) u127 127),Z2224,Z2224⟩,⟨(R (R Z2902 u40 40) u64 64),Z7427,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z629,(R Z4594 u112 112),Z629,Z629⟩,⟨Z1713,Z5458,Z1713,Z1713⟩,⟨(R u62 Z2356 62),Z6756,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7827,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4829 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1845 104),(R (R Z5679 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2620,(R Z6897 u74 74),Z2620,Z2620⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z4993,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5789 u112 112),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R Z2770 u125 125),(R Z7170 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4102,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5258,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2245,Z6087,Z2245,Z2245⟩,⟨Z2926,Z7477,Z2926,Z2926⟩⟩,⟨⟨Z664,Z4674,Z664,Z664⟩,⟨Z1750,(R (R Z5508 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2402,Z6789,Z2402,Z2402⟩,Z3319⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4847 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1864,(R (R Z5701 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2652,Z6934,Z2652,Z2652⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z977 20),(R Z4873 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1924,(R (R Z5731 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u20 Z2675 20),Z7031,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z294,Z3832,Z294,Z294⟩,⟨(R u20 Z1194 20),Z5019,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2151,(R (R Z5827 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u126 Z2815 126),Z7245,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z532,(R Z4342 u112 112),Z532,Z532⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5291 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2276,Z6607,Z2276,Z2276⟩,⟨Z3018,Z7628,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),(R Z4739 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5632 u112 112),Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z6849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u104 Z1966 104),(R (R Z5749 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2698,(R Z7076 u74 74),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z325 71),Z3877,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1233 u84 84),Z5048,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2196,(R (R (R Z5851 u63 63) u112 112) u127 127),Z2196,Z2196⟩,⟨Z2858,Z7303,Z2858,Z2858⟩⟩,⟨⟨Z561,(R (R Z4510 u63 63) u127 127),Z561,Z561⟩,⟨(R u1 Z1672 1),(R (R Z5311 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2330,(R Z6737 u74 74),Z2330,Z2330⟩,⟨(R (R Z3093 u28 28) u64 64),Z7730,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z754,(R Z4778 u76 76),Z754,Z754⟩,⟨Z1820,Z5659,Z1820,Z1820⟩,⟨(R Z2584 u18 18),Z6881,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3441⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3756,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u82 Z1109 82),Z4979,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2019 71),(R Z5771 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2741,(R Z7125 u74 74),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4024 u76 76) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z5243,Z1384,Z1384⟩,⟨Z2230,Z5869,Z2230,Z2230⟩,⟨Z2909,Z7441,Z2909,Z2909⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4618 u63 63) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1725,(R (R Z5472 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u62 Z2364 62),Z6761,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3191 62),Z7838,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4833 u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u104 Z1850 104),(R Z5688 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2635,Z6902,Z2635,Z2635⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z4998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z5796 u112 112),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u62 Z2777 62),Z7189,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4119 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1520 62),Z5263,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2249,Z6191,Z2249,Z2249⟩,⟨(R u57 Z2939 57),Z7486,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z675,Z4702,Z675,Z675⟩,⟨Z1754,(R (R Z5597 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2427 u63 63),Z6807,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3333⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z4853 u76 76),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1885,Z5705,Z1885,Z1885⟩,⟨Z2658,Z6942,Z2658,Z2658⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,(R (R Z4861 u76 76) u112 112),Z928,Z928⟩,⟨Z1900,Z5713,Z1900,Z1900⟩,⟨Z2663,Z6969,Z2663,Z2663⟩⟩,⟨⟨Z268,Z3818,Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5005 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2787 62),Z7199,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z463 u26 26),Z4223,(R Z463 u26 26),(R Z463 u26 26)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5270 u112 112),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2254,Z6335,Z2254,Z2254⟩,⟨(R u57 Z2945 57),Z7585,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z693,(R (R Z4720 u63 63) u127 127),Z693,Z693⟩,⟨Z1759,(R (R Z5607 u63 63) u127 127),Z1759,Z1759⟩,⟨(R (R Z2450 u112 112) u127 127),Z6815,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4883 u76 76) u112 112),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1950 u40 40),(R Z5736 u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2680,(R Z7046 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1206,(R Z5029 u112 112),Z1206,Z1206⟩,⟨Z2163,(R (R Z5836 u63 63) u127 127),Z2163,Z2163⟩,⟨Z2828,Z7275,Z2828,Z2828⟩⟩,⟨⟨(R Z543 u76 76),Z4424,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u92 Z1637 92),Z5299,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2292 u76 76),Z6715,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u57 Z3033 57),Z7703,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4745 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,Z5640,Z1794,Z1794⟩,⟨(R u121 Z2541 121),Z6859,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3715,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1084,Z1084⟩,⟨(R u7 Z1992 7),Z5755,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2709,(R Z7099 u74 74),Z2709,Z2709⟩⟩,⟨⟨(R u71 Z330 71),Z3899,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,(R (R Z5055 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2213,Z5857,Z2213,Z2213⟩,⟨(R Z2875 u127 127),Z7392,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4550 u63 63) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1698 65),Z5443,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2344 u125 125),(R Z6745 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u92 Z3107 92),Z7792,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z777,(R Z4800 u76 76),Z777,Z777⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u82 Z2596 82),(R Z6888 u74 74),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u82 Z1121 82),Z4985,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 Z2059 104),(R (R Z5778 u63 63) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2749,(R Z7150 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z366 71),(R Z4042 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1427 92),(R Z5251 u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2238,Z6035,Z2238,Z2238⟩,⟨(R u104 Z2916 104),Z7464,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z652,(R (R Z4646 u63 63) u127 127),Z652,Z652⟩,⟨Z1739,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1739,Z1739⟩,⟨(R u126 Z2382 126),Z6775,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4840 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u104 Z1856 104),Z5694,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2644,Z6919,Z2644,Z2644⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,(R Z4865 u76 76),Z961,Z961⟩,⟨Z1911,Z5721,Z1911,Z1911⟩,⟨Z2667,Z6980,Z2667,Z2667⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R u71 Z1172 71),Z5009,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2800 126),Z7220,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z503,(R (R Z4249 u63 63) u127 127),Z503,Z503⟩,⟨Z1585,Z5275,Z1585,Z1585⟩,⟨Z2258,Z6443,Z2258,Z2258⟩,⟨(R u121 Z2955 121),Z7608,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4729 u63 63) u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1763,Z5614,Z1763,Z1763⟩,⟨Z2461,Z6830,Z2461,Z2461⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),Z1046,Z1046⟩,⟨(R u104 Z1954 104),Z5740,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u20 Z2684 20),(R Z7051 u74 74),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z317 7),Z3864,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5035 u63 63) u127 127),Z1222,Z1222⟩,⟨(R Z2183 u122 122),(R (R (R Z5842 u63 63) u112 112) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2849 u63 63),Z7288,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z548,Z4474,Z548,Z548⟩,⟨Z1641,Z5303,Z1641,Z1641⟩,⟨Z2310,Z6724,Z2310,Z2310⟩,⟨(R u121 Z3048 121),Z7714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4749 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1808,(R (R Z5649 u63 63) u127 127),Z1808,Z1808⟩,⟨(R u121 Z2548 121),Z6866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1099 u18 18),(R Z4930 u112 112),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1997 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2717 u84 84),(R Z7106 u74 74),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z334,(R Z4002 u76 76),Z334,Z334⟩,⟨(R Z1366 u28 28),Z5219,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2220,(R (R Z5861 u63 63) u127 127),Z2220,Z2220⟩,⟨Z2885,Z7419,Z2885,Z2885⟩⟩,⟨⟨(R Z625 u29 29),Z4582,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1704 65),Z5450,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,Z6749,Z2348,Z2348⟩,⟨(R u92 Z3117 92),Z7813,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z784,(R (R (R Z4812 u63 63) u76 76) u127 127),Z784,Z784⟩,⟨Z1838,(R Z5673 u112 112),Z1838,Z1838⟩,⟨(R Z2607 u122 122),(R Z6893 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3776,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z4990 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2072 104),(R (R Z5785 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2766 u125 125),(R Z7167 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4062,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5255,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2242,Z6067,Z2242,Z2242⟩,⟨Z2922,Z7470,Z2922,Z2922⟩⟩,⟨⟨Z657,(R Z4666 u112 112),Z657,Z657⟩,⟨Z1744,(R (R Z5505 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u126 Z2394 126),Z6785,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z856 65),(R Z4844 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1861 104),Z5698,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2648,Z6926,Z2648,Z2648⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z4870 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1921,Z5726,Z1921,Z1921⟩,⟨Z2672,Z7014,Z2672,Z2672⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨Z1182,Z5016,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5821 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2809 126),Z7240,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z518,Z4330,Z518,Z518⟩,⟨Z1606,(R Z5285 u112 112),Z1606,Z1606⟩,⟨Z2262,Z6527,Z2262,Z2262⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7616,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R (R Z5624 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R Z2479 u40 40) u64 64),Z6836,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R Z4892 u76 76),Z1056,Z1056⟩,⟨(R u104 Z1962 104),(R (R Z5746 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2694,(R Z7069 u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),Z3874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z5040 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5848 u112 112),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z2854,Z7294,Z2854,Z2854⟩⟩,⟨⟨Z555,Z4500,Z555,Z555⟩,⟨(R Z1656 u94 94),Z5308,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2320,(R Z6732 u74 74),Z2320,Z2320⟩,⟨(R Z3069 u127 127),Z7721,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4773 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1816,(R Z5656 u112 112),Z1816,Z1816⟩,⟨Z2560,Z6878,Z2560,Z2560⟩,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),Z4954,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5768 u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2731,(R Z7121 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z339 7),(R Z4014 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1375 92),Z5237,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2225,Z5866,Z2225,Z2225⟩,⟨(R (R Z2904 u40 40) u64 64),Z7430,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4598,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1714,Z5462,Z1714,Z1714⟩,⟨(R u62 Z2358 62),Z6757,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3181 62),Z7828,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4830 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1846,(R Z5680 u112 112),Z1846,Z1846⟩,⟨Z2623,(R Z6898 u74 74),Z2623,Z2623⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4995 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2079 104),Z5793,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z2771 u125 125),(R Z7172 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5260,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2246,Z6099,Z2246,Z2246⟩,⟨(R u57 Z2935 57),Z7483,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z666,(R (R Z4689 u63 63) u127 127),Z666,Z666⟩,⟨Z1751,Z5588,Z1751,Z1751⟩,⟨Z2403,Z6790,Z2403,Z2403⟩,Z3321⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1868,Z5702,Z1868,Z1868⟩,⟨Z2655,Z6938,Z2655,Z2655⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R Z4874 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1931,(R Z5732 u112 112),Z1931,Z1931⟩,⟨(R u20 Z2676 20),Z7032,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨(R u20 Z1195 20),(R (R Z5020 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2157,(R (R Z5831 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u126 Z2816 126),Z7246,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z535,Z4362,Z535,Z535⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5294 u112 112),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2282,Z6615,Z2282,Z2282⟩,⟨(R u57 Z3020 57),Z7630,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4740 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z5633 u112 112),Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z6852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3708,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u93 Z1067 93),(R Z4898 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1969,Z5750,Z1969,Z1969⟩,⟨Z2700,(R Z7078 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),Z3878,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1234 u84 84),(R (R Z5050 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2198,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2198,Z2198⟩,⟨Z2863,Z7305,Z2863,Z2863⟩⟩,⟨⟨Z564,(R (R Z4511 u63 63) u127 127),Z564,Z564⟩,⟨(R u65 Z1689 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2334,(R Z6740 u74 74),Z2334,Z2334⟩,⟨(R (R Z3094 u28 28) u64 64),Z7732,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z758,(R Z4780 u76 76),Z758,Z758⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R Z2585 u18 18),Z6883,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3443⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3758,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1112,Z4980,Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R Z5772 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2743,(R Z7126 u74 74),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z362 71),(R Z4026 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,Z5245,Z1387,Z1387⟩,⟨Z2232,(R (R Z5870 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u104 Z2910 104),Z7442,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z638,(R (R Z4619 u63 63) u127 127),Z638,Z638⟩,⟨Z1726,Z5478,Z1726,Z1726⟩,⟨(R u62 Z2365 62),Z6762,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3192 62),Z7849,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4835 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 Z1851 104),(R Z5690 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2637,Z6905,Z2637,Z2637⟩,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5799 u112 112),Z2083,Z2083⟩,⟨(R u62 Z2780 62),Z7191,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4206,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5264,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2250,Z6203,Z2250,Z2250⟩,⟨(R u57 Z2940 57),Z7488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z676,(R (R Z4706 u63 63) u127 127),Z676,Z676⟩,⟨Z1755,(R Z5601 u112 112),Z1755,Z1755⟩,⟨Z2438,Z6809,Z2438,Z2438⟩,Z3335⟩,⟨⟨Z917,(R Z4855 u76 76),Z917,Z917⟩,⟨Z1893,(R (R Z5706 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2659,Z6944,Z2659,Z2659⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39048 ok39048)
