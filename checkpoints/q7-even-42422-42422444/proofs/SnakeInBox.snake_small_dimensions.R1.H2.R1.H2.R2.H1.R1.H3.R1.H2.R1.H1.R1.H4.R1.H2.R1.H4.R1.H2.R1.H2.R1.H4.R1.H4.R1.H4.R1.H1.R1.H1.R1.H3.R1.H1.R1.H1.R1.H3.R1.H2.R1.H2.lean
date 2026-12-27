import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32546 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967367708) (lf 7674737322161552801800) (lf 90117)) (node (lf 106113677893777) (lf 119858847449112) (lf 855785095008075808) (lf 106113677893777)) (node (lf 98531217821732469624815622) (lf 1035930180957028404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144045712428351662) (lf 1117015860944044108) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13490069641) (lf 98963563118603) (lf 855785093665898508) (lf 13490069641)) (node (lf 101166882259080) (lf 17046355992) (lf 8191147095726255112234) (lf 101166882259080)) (node (lf 1495237412451287052) (lf 1116991671688364084) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3162383) (lf 14630649956) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 1071957876316946452) (lf 10403094675)) (node (lf 169328347742228) (lf 1144024266984456220) (lf 8781650087062056714310) (lf 169328347742228)) (node (lf 48934106603545) (lf 123157785346132) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506497) (lf 12349341728) (lf 3506497) (lf 3506497))) (node (node (lf 102814874558611) (lf 17047437323) (lf 8191210135125922136086) (lf 102814874558611)) (node (lf 140200686117039) (lf 105560632983596) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709957996704) (lf 1035933474257403968) (lf 123709957996704) (lf 123709957996704)) (node (lf 3449251) (lf 6272568599774962565128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 5100634123) (lf 7231790286609372577804) (lf 1204359)) (node (lf 12013838499) (lf 12482871320) (lf 8781587015776552484896) (lf 12013838499)) (node (lf 40136939708425) (lf 900818887158333492) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130791) (lf 7516897364) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 828744804740546580) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 1117019159478976536) (lf 8781623053369664536624) (lf 1351106279510409228)) (node (lf 16040730831) (lf 900819986669961270) (lf 16040730831) (lf 16040730831)) (node (lf 3326235) (lf 139653010030688) (lf 3326235) (lf 3326235))) (node (node (lf 46730922074117) (lf 1117002667811340360) (lf 828747003898052630) (lf 46730922074117)) (node (lf 1396149973036613654) (lf 85769423863836) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 66526426767385) (lf 126456320278628) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457357) (lf 13289062470) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635348) (lf 17046470667) (lf 7969930271034297679894) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 14630420524) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 119860189888584) (lf 61029942616103) (lf 61029942616103)) (node (lf 85770966892568) (lf 6493974564656153624584) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 2483134469) (lf 136348770959404) (lf 675616916899020812) (lf 2483134469)) (node (lf 12148056227) (lf 105559827677208) (lf 882806693040783396) (lf 12148056227)) (node (lf 57730333745161) (lf 119858847711284) (lf 57730333745161) (lf 57730333745161)) (node (lf 16711876792) (lf 17046470740) (lf 16711876792) (lf 16711876792))) (node (node (lf 1433735) (lf 12483387476) (lf 6493974571253223391252) (lf 1433735)) (node (lf 11745452199) (lf 7379508363183486566428) (lf 111063023288394) (lf 11745452199)) (node (lf 62128917192777) (lf 119858982158390) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162411) (lf 122054918258696) (lf 3162411) (lf 3162411))) (node (node (lf 47832447000599) (lf 123154631229524) (lf 6272631657866327261206) (lf 47832447000599)) (node (lf 12416639157) (lf 139648446627868) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 900825486107148352) (lf 1826911) (lf 1826911)) (node (lf 3424599) (lf 118761215164496) (lf 3424599) (lf 3424599))) (node (node (lf 6375612447) (lf 85764859985944) (lf 7453250302382673575962) (lf 6375612447)) (node (lf 5033746499) (lf 136354072559660) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 119860190117960) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 5637341195) (lf 7674593206973476683784) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 73735) (lf 98965375320116) (lf 738667311682322444) (lf 73735)) (node (lf 8486322024707295297670) (lf 136347495530520) (lf 1071957877524906022) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 1035947773143072820) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3293443) (lf 1117015860944044118) (lf 3293443) (lf 3293443))) (node (node (lf 5436219409) (lf 900825487919087680) (lf 828755799856988180) (lf 5436219409)) (node (lf 12953460911) (lf 119859250954268) (lf 7969885260326791331908) (lf 12953460911)) (node (lf 186922882998340) (lf 119860190724168) (lf 186922882998340) (lf 186922882998340)) (node (lf 3424565) (lf 114359142055956) (lf 3424565) (lf 3424565))) (node (node (lf 18143619751945) (lf 126452897726550) (lf 765694407004733462) (lf 18143619751945)) (node (lf 102816283967642) (lf 100063074762796) (lf 102816283967642) (lf 102816283967642)) (node (lf 1144037465621479582) (lf 139650862317632) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424613) (lf 5682263782215928414216) (lf 3424613) (lf 3424613))) (node (node (lf 14966841503) (lf 5100634136) (lf 7969732118148251156512) (lf 14966841503)) (node (lf 55530505183301) (lf 819754093999734836) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 14630420556) (lf 1663147) (lf 1663147)) (node (lf 136348770959384) (lf 936849886690279432) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 286731) (lf 1035913685262712860) (lf 7674755336560062316552) (lf 286731)) (node (lf 864779649745649808) (lf 98963563118616) (lf 972878685319921696) (lf 864779649745649808)) (node (lf 127007083520195) (lf 7379562419573154644020) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454063665) (lf 136347495727180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 221195) (lf 1116991672963498036) (lf 936849886958714892) (lf 221195)) (node (lf 1342097980609806346) (lf 136354072559640) (lf 936849888971980842) (lf 1342097980609806346)) (node (lf 5436465223) (lf 102266795819062) (lf 5436465223) (lf 5436465223)) (node (lf 3326223) (lf 1117019166055792742) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 139650862153739) (lf 882786897804951572) (lf 12013723795)) (node (lf 99517816152213) (lf 85769423781916) (lf 999917871512141912) (lf 99517816152213)) (node (lf 66526426882121) (lf 17047175252) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211591) (lf 107763145932836) (lf 3211591) (lf 3211591))) (node (node (lf 120409073901723) (lf 1117015861950873696) (lf 7453367393773962166294) (lf 120409073901723)) (node (lf 140200551866543) (lf 109956934729772) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007363) (lf 1035933474928508992) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 9060401196) (lf 7969660049559096819724) (lf 1335435)) (node (lf 12013887651) (lf 123157785346072) (lf 828755800930730020) (lf 12013887651)) (node (lf 57730333745223) (lf 8486403092794760036404) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781943) (lf 14630551636) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771571798154) (lf 1035927979182309430) (lf 7969669061156398088212) (lf 85771571798154)) (node (lf 4228259887) (lf 139654620708888) (lf 891820490707484740) (lf 4228259887)) (node (lf 14966972615) (lf 100061330178102) (lf 14966972615) (lf 14966972615)) (node (lf 3490077) (lf 136347495825508) (lf 3490077) (lf 3490077))) (node (node (lf 83417800140907063963435012) (lf 123154631229516) (lf 6051252714582900473878) (lf 83417800140907063963435012)) (node (lf 135802505339063) (lf 1008892085149630492) (lf 135802505339063) (lf 135802505339063)) (node (lf 16644833497) (lf 126456320360550) (lf 16644833497) (lf 16644833497)) (node (lf 3211601) (lf 1507432) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397525) (lf 126453166243942) (lf 8191327228716233981974) (lf 88521223397525)) (node (lf 175926222913568) (lf 7516880940) (lf 175926222913568) (lf 175926222913568)) (node (lf 1612349146718330918) (lf 1117002666804412488) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 98965106622488) (lf 7305631303900850290696) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 9463472261) (lf 102266662084660) (lf 7305604284502109274124) (lf 9463472261)) (node (lf 56628540137507) (lf 139650862153752) (lf 7969849213937586257956) (lf 56628540137507)) (node (lf 110514274869385) (lf 98963563380788) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773386943) (lf 136347495825492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695919) (lf 123157785698400) (lf 7453205263087864905748) (lf 1695919)) (node (lf 16040452263) (lf 981883685282676764) (lf 999917876880851032) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 1035927977370370102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3309867) (lf 87970325725196) (lf 3309867) (lf 3309867))) (node (node (lf 84023517438318590189256710) (lf 126450682986507) (lf 7969732112650693017622) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 98961684070444) (lf 16711622839) (lf 16711622839)) (node (lf 1576312652513787934) (lf 119859652952128) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244383) (lf 14899019870) (lf 3244383) (lf 3244383))) (node (node (lf 4228112407) (lf 864776894657298456) (lf 882806692369694746) (lf 4228112407)) (node (lf 15235326147) (lf 136347495727148) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 9150593976835685220424) (lf 57731273498697) (lf 57731273498697)) (node (lf 14630838296) (lf 7305676339897124077576) (lf 14630838296) (lf 14630838296)))) (node (node (node (lf 1122439) (lf 119858847449095) (lf 6494019602851450667020) (lf 1122439)) (node (lf 12416589991) (lf 123151745450008) (lf 891803992664358950) (lf 12416589991)) (node (lf 1486230763019452426) (lf 1008905279289163828) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3514795) (lf 136347495727190) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 105562445086784) (lf 8781415872393642328084) (lf 14026940557)) (node (lf 12550840499) (lf 139650460254236) (lf 8191291225207982391364) (lf 12550840499)) (node (lf 1531272257522401300) (lf 109963645943880) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3359031) (lf 91269531746326) (lf 3359031) (lf 3359031))) (node (node (lf 84628054144109948558278664) (lf 9329049686) (lf 7969786155846221561878) (lf 84628054144109948558278664)) (node (lf 35738356211743) (lf 12482871340) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 1035933474257289280) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457383) (lf 828743704423596040) (lf 3457383) (lf 3457383))) (node (node (lf 53330676293663) (lf 123151745122328) (lf 7305658338692754096160) (lf 53330676293663)) (node (lf 13423386818) (lf 8486322028001467220020) (lf 13423386818) (lf 13423386818)) (node (lf 15235375275) (lf 7516880972) (lf 15235375275) (lf 15235375275)) (node (lf 85771235459100) (lf 1071957875511640072) (lf 85771235459100) (lf 85771235459100))))) (node (node (node (node (lf 548899) (lf 139648446849052) (lf 8191327221019652587528) (lf 548899)) (node (lf 1008911880453079184) (lf 100061195714584) (lf 7969849211738563002400) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 981890283963154484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023651) (lf 139653412601932) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 102266796335158) (lf 7674737324360576057356) (lf 1269899)) (node (lf 837765199679471754) (lf 123152819290136) (lf 972870984980430890) (lf 837765199679471754)) (node (lf 6375989323) (lf 1116994974384062518) (lf 6375989323) (lf 6375989323)) (node (lf 3277079) (lf 139654621511800) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 109960223178824) (lf 891794097059708948) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 119857237098524) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769429) (lf 12483166294) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490121) (lf 12349423658) (lf 3490121) (lf 3490121))) (node (node (lf 8043618172539944263818) (lf 126453166162020) (lf 7453376400973216923670) (lf 8043618172539944263818)) (node (lf 7084410014100092207262) (lf 5637767212) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731139018789) (lf 1144050657679835200) (lf 57731139018789) (lf 57731139018789)) (node (lf 9059893259) (lf 7969669054559328321544) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1597603) (lf 123154631229484) (lf 6272568601973985820684) (lf 1597603)) (node (lf 29140078338083) (lf 136351925075992) (lf 8191120070829955956772) (lf 29140078338083)) (node (lf 57729796874309) (lf 119858847645748) (lf 57729796874309) (lf 57729796874309)) (node (lf 25233924200) (lf 123152013983828) (lf 25233924200) (lf 25233924200))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 6272586620770541846548) (lf 1187975)) (node (lf 7449468971) (lf 85767544471580) (lf 107764488405060) (lf 7449468971)) (node (lf 1712209) (lf 100063075008566) (lf 1712209) (lf 1712209)) (node (lf 3277089) (lf 139653412683878) (lf 3277089) (lf 3277089))) (node (node (lf 85771907383428) (lf 9329049676) (lf 7010483406417541988374) (lf 85771907383428)) (node (lf 135802505322663) (lf 1035913683048103964) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 17047175280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375445) (lf 114362363281476) (lf 3375445) (lf 3375445))) (node (node (lf 720662262378037388) (lf 139653412872294) (lf 6272613645666841002010) (lf 720662262378037388)) (node (lf 106115288670369) (lf 6711590956) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 109957874368584) (lf 135805726941383) (lf 135805726941383)) (node (lf 12483354648) (lf 828752500516749320) (lf 12483354648) (lf 12483354648)))) (node (node (node (lf 10000375941) (lf 864790093830291508) (lf 828750301761896460) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1008916274136809496) (lf 8191246171619522560036) (lf 10847144912192639614982)) (node (lf 119311039013061) (lf 1008905279020646452) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203706269886) (lf 14630551638) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214731789) (lf 126456320278539) (lf 6493992585651732906004) (lf 2214731789)) (node (lf 62125695688749) (lf 810733702350274588) (lf 130854232637544) (lf 62125695688749)) (node (lf 1008921229322158224) (lf 900825491073204288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3506477) (lf 111060070252556) (lf 3506477) (lf 3506477))) (node (node (lf 100066162565254) (lf 136347495596043) (lf 7231871356900223533078) (lf 100066162565254)) (node (lf 16711688377) (lf 98963563118636) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 1116998268757835840) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375457) (lf 828739306377019400) (lf 3375457) (lf 3375457))) (node (node (lf 10805829783) (lf 1035913683047514136) (lf 101165405372442) (lf 10805829783)) (node (lf 14161633475) (lf 139653412601900) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 1117002666804543560) (lf 66528037642341) (lf 66528037642341)) (node (lf 9060515864) (lf 828759097586614280) (lf 9060515864) (lf 9060515864)))) (node (node (node (lf 1122313) (lf 1008905279020367879) (lf 7674611223571009454092) (lf 1122313)) (node (lf 11879620745) (lf 136347495596056) (lf 8191327237512327004198) (lf 11879620745)) (node (lf 14698504387) (lf 1144037462734798900) (lf 14698504387) (lf 14698504387)) (node (lf 3227913) (lf 139653412601942) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 119859653468224) (lf 855785094202769428) (lf 11879587985)) (node (lf 12282388643) (lf 864776897878818844) (lf 909835983359918150) (lf 12282388643)) (node (lf 52232641372183) (lf 14631256140) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244351) (lf 114359276273686) (lf 3244351) (lf 3244351))) (node (node (lf 10330573015638421438472) (lf 14630551559) (lf 891813891356016662) (lf 10330573015638421438472)) (node (lf 1432179319744348190) (lf 136351925076012) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12986944728738332016672) (lf 119859653148736) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3441009) (lf 7674512142180183867400) (lf 3441009) (lf 3441009))) (node (node (lf 35736342700049) (lf 17046011928) (lf 747685506053357600) (lf 35736342700049)) (node (lf 13222035588) (lf 864793395116638260) (lf 13222035588) (lf 13222035588)) (node (lf 1648378493358686254) (lf 7516897356) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 819740903148535836) (lf 8191210127429340741640) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1204357) (lf 12483354668) (lf 5682263784414951669772) (lf 1204357)) (node (lf 2885984291) (lf 100063074762776) (lf 882793494874718240) (lf 2885984291)) (node (lf 1646665) (lf 864790092018352180) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 14630436948) (lf 1859763) (lf 1859763))) (node (node (lf 24740957921293) (lf 900819990092513334) (lf 5903633724897170210836) (lf 24740957921293)) (node (lf 26941055082509) (lf 7517011992) (lf 972878686393663536) (lf 26941055082509)) (node (lf 7449862223) (lf 981890284097372214) (lf 7449862223) (lf 7449862223)) (node (lf 3522841) (lf 139653009932384) (lf 3522841) (lf 3522841))) (node (node (lf 46732801122323) (lf 109960223293512) (lf 972858890352525332) (lf 46732801122323)) (node (lf 1396149973036613654) (lf 85769423847452) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 66526426865689) (lf 14631256176) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293515) (lf 114361021104176) (lf 3293515) (lf 3293515))) (node (node (lf 18143888236565) (lf 136348502524004) (lf 891795196571336726) (lf 18143888236565)) (node (lf 9371810785588483047582) (lf 7516815404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 195719848296484) (lf 109958679593032) (lf 195719848296484) (lf 195719848296484)) (node (lf 9060401163) (lf 828747002958528520) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1409359877) (lf 7516553227) (lf 7305586270103599759372) (lf 1409359877)) (node (lf 55528357404677) (lf 105558753935384) (lf 7674638258362913259556) (lf 55528357404677)) (node (lf 57729259970569) (lf 98963563315252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712122584) (lf 139653009899604) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302667) (lf 109963646165064) (lf 7453178241490100633620) (lf 1302667)) (node (lf 11879702699) (lf 1116978477548273692) (lf 999907981276201030) (lf 11879702699)) (node (lf 62127843418185) (lf 1116992771199778870) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211559) (lf 87970057289736) (lf 3211559) (lf 3211559))) (node (node (lf 30238247673875) (lf 14630838356) (lf 8191075027137100775446) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 1035913683719208988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244826) (lf 900825484362317888) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490133) (lf 13288407110) (lf 3490133) (lf 3490133))) (node (node (lf 87971467526284) (lf 136348770959472) (lf 7305658335394219212826) (lf 87971467526284)) (node (lf 869299194036617376) (lf 17046356012) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846534) (lf 139651399204936) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 109960223064088) (lf 738665112659066888) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 13221666949) (lf 98961147199499) (lf 7969714092754625363980) (lf 13221666949)) (node (lf 15503515811) (lf 5637767192) (lf 936849888703545382) (lf 15503515811)) (node (lf 972891882211819716) (lf 1116991671688151092) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 3195139) (lf 17047437398) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 17047175303) (lf 828753600833699860) (lf 3288473609)) (node (lf 62126769446929) (lf 819740900799725596) (lf 8191327250706466537534) (lf 62126769446929)) (node (lf 123159329702032) (lf 105565599334464) (lf 123159329702032) (lf 123159329702032)) (node (lf 3244337) (lf 87970862596116) (lf 3244337) (lf 3244337))) (node (node (lf 48929945346069) (lf 123154362794070) (lf 8191102048734865047574) (lf 48929945346069)) (node (lf 102816351084699) (lf 900819985864507436) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 1008911876090396736) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490145) (lf 7453115184498247565320) (lf 3490145) (lf 3490145))) (node (node (lf 12819095707) (lf 98959536521240) (lf 7674755346455666966554) (lf 12819095707)) (node (lf 55530236715075) (lf 837769598329077812) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958091) (lf 1144040762611908680) (lf 1958091) (lf 1958091)) (node (lf 126453166161944) (lf 792708308187611144) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 9740205143286557491204) (lf 98965375451188) (lf 8781415867995595816972) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 6711590936) (lf 828759099868315690) (lf 101166882275492)) (node (lf 42336231399437) (lf 139650057142324) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178765) (lf 123159932862560) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 105559827677195) (lf 936849887495585812) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 900805693153017884) (lf 936857581124190278) (lf 6863008549520194945170)) (node (lf 1777753) (lf 136351925076044) (lf 1777753) (lf 1777753)) (node (lf 3375425) (lf 93468823470106) (lf 3375425) (lf 3375425))) (node (node (lf 1270031589404983306) (lf 126458467762187) (lf 101165136936982) (lf 1270031589404983306)) (node (lf 140200686117051) (lf 105558753935404) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025113761) (lf 1008911876358930496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3252619) (lf 5682272789415183171592) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919787536) (lf 900818886352863256) (lf 7674638256163890004000) (lf 87046201075363972919787536)) (node (lf 56630687883331) (lf 102266661683252) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114718415) (lf 14630649932) (lf 17114718415) (lf 17114718415)) (node (lf 85771235721244) (lf 7674728314962298044424) (lf 85771235721244) (lf 85771235721244)))))) (node (node (node (node (node (lf 155653) (lf 119857237549084) (lf 7969885227341442498568) (lf 155653)) (node (lf 123705863938193) (lf 1008905279020367896) (lf 882806692772347936) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 102266661896244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913489) (lf 139653009899596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 900799099506311300) (lf 98965375549492) (lf 882806691430170636) (lf 900799099506311300)) (node (lf 1400875) (lf 14630551576) (lf 792726999885283370) (lf 1400875)) (node (lf 1495239061920055308) (lf 139650057240628) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3211535) (lf 136354072559716) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 7305793440084505690132) (lf 12013707411)) (node (lf 169328347742228) (lf 85767544733724) (lf 1071967769371410506) (lf 169328347742228)) (node (lf 53332287348809) (lf 12483067988) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522881) (lf 108862389141536) (lf 3522881) (lf 3522881))) (node (node (lf 120407060603027) (lf 123152013983755) (lf 855766399552307222) (lf 120407060603027)) (node (lf 140200686117023) (lf 1116998268757737516) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 105560633278528) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473785) (lf 6493929528659879837704) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335431) (lf 5637505031) (lf 7305577262904345001996) (lf 1335431)) (node (lf 11476983971) (lf 12482936856) (lf 8191327234213792120864) (lf 11476983971)) (node (lf 48933703852103) (lf 900818887292551220) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712130743) (lf 136347495612500) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720901) (lf 100064618643510) (lf 7305586274501646270484) (lf 86321394720901)) (node (lf 1433647) (lf 139653412601880) (lf 936853188446388286) (lf 1433647)) (node (lf 13893198023) (lf 900819986804178998) (lf 13893198023) (lf 13893198023)) (node (lf 3391773) (lf 126451354222692) (lf 3391773) (lf 3391773))) (node (node (lf 46732801155093) (lf 139651399606344) (lf 7010456384819777716246) (lf 46732801155093)) (node (lf 105015777091763) (lf 1116978477548617756) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930377) (lf 12483166308) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490125) (lf 13960151120) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305635340) (lf 126451354222599) (lf 8191291199919214952470) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 123151745450028) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 1008916274136907848) (lf 57731273252903) (lf 57731273252903)) (node (lf 85763786211339) (lf 828750301493461000) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 4630618117) (lf 17046011915) (lf 8781325796003048243212) (lf 4630618117)) (node (lf 12148056197) (lf 1035933474257109016) (lf 891813892295540772) (lf 12148056197)) (node (lf 99135754527527676485877828) (lf 1008905279020630068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140204310388959) (lf 126451354222676) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695879) (lf 12483354710) (lf 828750302298767380) (lf 1695879)) (node (lf 12819226795) (lf 810733699934355484) (lf 972891881070067792) (lf 12819226795)) (node (lf 62128917192721) (lf 9150593966940080570422) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195179) (lf 9127657480) (lf 3195179) (lf 3195179))) (node (node (lf 47832446984211) (lf 9060515924) (lf 6493992586751244533782) (lf 47832446984211)) (node (lf 136901614297269) (lf 1144050655263916060) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690001999) (lf 9150485886046581620800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490135) (lf 13959495760) (lf 3490135) (lf 3490135))) (node (node (lf 2080595991) (lf 810733698323546136) (lf 7969759136447480545306) (lf 2080595991)) (node (lf 13356277955) (lf 1117015860944044076) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1117012567778066504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9328820248) (lf 8191102041038283653128) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 188423) (lf 98965106901044) (lf 6272640659568023879692) (lf 188423)) (node (lf 11879637157) (lf 17046274072) (lf 7453376409769309945894) (lf 11879637157)) (node (lf 972891882211803272) (lf 119858847940660) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 3318163) (lf 139653009899606) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 105562176585792) (lf 7231889370199221420052) (lf 9731940489)) (node (lf 12953460881) (lf 102265051185180) (lf 8191246189211708604484) (lf 12953460881)) (node (lf 186922882998292) (lf 1008916280176803912) (lf 186922882998292) (lf 186922882998292)) (node (lf 3473717) (lf 118757188632596) (lf 3473717) (lf 3473717))) (node (node (lf 48930482233365) (lf 126450683002891) (lf 828759098526138390) (lf 48930482233365)) (node (lf 855786745484361882) (lf 1116992771199516716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621381278) (lf 119859653034048) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457381) (lf 5903624711100845686792) (lf 3457381) (lf 3457381))) (node (node (lf 8191210140627843104918) (lf 5637505048) (lf 738678306798600224) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 981884786404933684) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040878283) (lf 123151745450060) (lf 16040878283) (lf 16040878283)) (node (lf 17046757400) (lf 972878683709308936) (lf 17046757400) (lf 17046757400))))) (node (node (node (node (lf 548875) (lf 1116978478555529244) (lf 8191264170624869285896) (lf 548875)) (node (lf 1008894837821505680) (lf 1116991671687872536) (lf 999900283084193824) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 864790089602433076) (lf 127007486189767) (lf 127007486189767)) (node (lf 1657386792662138960) (lf 17046470732) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 352267) (lf 139650057429044) (lf 972878683977744396) (lf 352267)) (node (lf 11745452195) (lf 17047437336) (lf 972878685991010346) (lf 11745452195)) (node (lf 6376005711) (lf 102266795884598) (lf 6376005711) (lf 6376005711)) (node (lf 3227925) (lf 139653413552230) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 109960491532360) (lf 7674737328758622568468) (lf 14161207443)) (node (lf 101716973625493) (lf 1116978477548535836) (lf 1071975465952804952) (lf 101716973625493)) (node (lf 48934106505241) (lf 123157785346134) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227975) (lf 12349390886) (lf 3227975) (lf 3227975))) (node (node (lf 120409073868947) (lf 139653010219104) (lf 7674728322658879438870) (lf 120409073868947)) (node (lf 140200551866527) (lf 119860189790252) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 9150620994035402981440) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 9328836652) (lf 5903633720499123699724) (lf 1597579)) (node (lf 15235113123) (lf 12483067928) (lf 7231889378995314442276) (lf 15235113123)) (node (lf 48933166964745) (lf 1144024268595068980) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144050661371723958) (lf 14630649940) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85771370446980) (lf 100064618741814) (lf 8191029990041315360788) (lf 85771370446980)) (node (lf 7449485359) (lf 810733698323677212) (lf 909834889216999492) (lf 7449485359)) (node (lf 16040714439) (lf 119858981929014) (lf 16040714439) (lf 16040714439)) (node (lf 3522845) (lf 17046569060) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626131) (lf 6711509003) (lf 6125039690877872898070) (lf 99516339626131)) (node (lf 101717107859607) (lf 1008892085954936860) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644776136) (lf 1117019163908309094) (lf 16644776136) (lf 16644776136)) (node (lf 3244369) (lf 15973417070) (lf 3244369) (lf 3244369))) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 972859989864153110) (lf 88521223397517)) (node (lf 106115691389105) (lf 136347495596076) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 139651399188552) (lf 131407143526599) (lf 131407143526599)) (node (lf 98959536357387) (lf 7969714090555602108424) (lf 98959536357387) (lf 98959536357387)))) (node (node (node (lf 10000343173) (lf 102266662117428) (lf 7453178237092054122508) (lf 10000343173)) (node (lf 56628540203047) (lf 109956800512024) (lf 7305793448880598712356) (lf 56628540203047)) (node (lf 119311039013063) (lf 1116991671688134708) (lf 119311039013063) (lf 119311039013063)) (node (lf 140204243271902) (lf 17046569044) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 7600842271574581133446) (lf 12483354724) (lf 7969714097152671875092) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8264952078723155656732) (lf 118759604682840) (lf 16040583343)) (node (lf 123709085573321) (lf 9150620988537844842550) (lf 123709085573321) (lf 123709085573321)) (node (lf 3391789) (lf 90169349013516) (lf 3391789) (lf 3391789))) (node (node (lf 819742003734659206) (lf 9060614228) (lf 738672809240461334) (lf 819742003734659206)) (node (lf 12953526453) (lf 119858847449132) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393488019486) (lf 1008911876090331200) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293535) (lf 15972810856) (lf 3293535) (lf 3293535))) (node (node (lf 6375596055) (lf 85767007469592) (lf 891813891624452122) (lf 6375596055)) (node (lf 13624729795) (lf 17046470700) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1144037464076976200) (lf 66528037642343) (lf 66528037642343)) (node (lf 14630871064) (lf 7453250292487068925960) (lf 14630871064) (lf 14630871064)))) (node (node (node (lf 1237127) (lf 119858848129076) (lf 828755799320117260) (lf 1237127)) (node (lf 11879637129) (lf 6711574552) (lf 909818391173873702) (lf 11879637129)) (node (lf 120410416439491) (lf 8486511179185817124916) (lf 120410416439491) (lf 120410416439491)) (node (lf 3547567) (lf 17046470742) (lf 3547567) (lf 3547567))) (node (node (lf 10805715081) (lf 105562176667712) (lf 828759098391920660) (lf 10805715081)) (node (lf 12148170915) (lf 864776895999770652) (lf 936856481612562500) (lf 12148170915)) (node (lf 52232775721031) (lf 1117002671233892424) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408183) (lf 12349259798) (lf 3408183) (lf 3408183))) (node (node (lf 10330573015638421454868) (lf 136348502523990) (lf 792716004769005590) (lf 10330573015638421454868)) (node (lf 11732417495893667069982) (lf 12482936876) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 105560633163840) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 7010429355525432049672) (lf 3285391) (lf 3285391))) (node (node (lf 35736342732825) (lf 6711246872) (lf 7453232291282698944544) (lf 35736342732825)) (node (lf 109964384813188) (lf 819754095744565300) (lf 109964384813188) (lf 109964384813188)) (node (lf 130857051963562) (lf 136347495596108) (lf 130857051963562) (lf 130857051963562)) (node (lf 810733703893778460) (lf 7231979435594699227144) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98959536521227) (lf 972852293282758664) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 1008906378532012056) (lf 7305793446681575456800) (lf 1008911880453062800)) (node (lf 1035937878814244998) (lf 8265006135112823734324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023635) (lf 136347495825484) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 864791193073483830) (lf 891789699013197836) (lf 1400971)) (node (lf 26941055131685) (lf 1117015860944044056) (lf 882806693846089776) (lf 26941055131685)) (node (lf 7449731147) (lf 139650460467254) (lf 7449731147) (lf 7449731147)) (node (lf 3293463) (lf 1035951066443448416) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 119860189790215) (lf 7674755343157132083220) (lf 1220629)) (node (lf 101167217803412) (lf 1008892084881096732) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332287332377) (lf 136351925076054) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195211) (lf 111062083518506) (lf 3195211) (lf 3195211))) (node (node (lf 8043618171440365453450) (lf 7517011975) (lf 7674737329858134196246) (lf 8043618171440365453450)) (node (lf 9371810785588751548590) (lf 5771984940) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 195720049893444) (lf 119860189823048) (lf 195720049893444) (lf 195720049893444)) (node (lf 85770966892555) (lf 8191029983444245594120) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 7158066364012550996100) (lf 9328951340) (lf 6493929530858903093260) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 17047175192) (lf 765702103586127908) (lf 55528357404707)) (node (lf 44535120437257) (lf 1008905279020564532) (lf 44535120437257) (lf 44535120437257)) (node (lf 25233924184) (lf 1035951066443415636) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302673) (lf 139650191646774) (lf 828747003763834900) (lf 1302673)) (node (lf 4228243495) (lf 1008892084880769052) (lf 1071964475802632260) (lf 4228243495)) (node (lf 62127843434573) (lf 1116992771199762486) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195173) (lf 1144050660229972070) (lf 3195173) (lf 3195173))) (node (node (lf 98966516703378) (lf 136348502523980) (lf 7231844335302459260950) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 85769423978524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 139654621249656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391829) (lf 13154189380) (lf 3391829) (lf 3391829))) (node (node (lf 87971467575444) (lf 139653412601867) (lf 828750302701420570) (lf 87971467575444)) (node (lf 106115624272048) (lf 126450683002924) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941351) (lf 1035937872303800392) (lf 135805726941351) (lf 135805726941351)) (node (lf 12483387416) (lf 7305649318299359805448) (lf 12483387416) (lf 12483387416)))) (node (node (node (lf 11074117765) (lf 900818890580885556) (lf 7305631306099873546252) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1035937872303685656) (lf 891802893152731172) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 98962758090804) (lf 114912455598217) (lf 114912455598217)) (node (lf 1148553160883421374) (lf 126458467762262) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288473613) (lf 12483387504) (lf 7231862348601457147924) (lf 3288473613)) (node (lf 62126769446959) (lf 9150395794262824747036) (lf 7969885257028256448574) (lf 62126769446959)) (node (lf 114912791167120) (lf 105565599137856) (lf 114912791167120) (lf 114912791167120)) (node (lf 3522861) (lf 9396092940) (lf 3522861) (lf 3522861))) (node (node (lf 819742003734659206) (lf 17046757460) (lf 7305658333195195957270) (lf 819742003734659206)) (node (lf 1116998273120780468) (lf 1116991671687872556) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123710025195679) (lf 139650862252096) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408225) (lf 7010393326728413020168) (lf 3408225) (lf 3408225))) (node (node (lf 12819112095) (lf 85769423388696) (lf 8191210137324945391642) (lf 12819112095)) (node (lf 15235375299) (lf 136347495825452) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 139651399319624) (lf 62129454227529) (lf 62129454227529)) (node (lf 6711083019) (lf 7305703361494888349704) (lf 6711083019) (lf 6711083019)))) (node (node (node (lf 9739988966106397196292) (lf 1008905281637974068) (lf 7969759128750899150860) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 17046339608) (lf 972868785957175334) (lf 12416491657)) (node (lf 981897982089117834) (lf 1035926877187637300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260681) (lf 136347495825494) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 1008911878707740736) (lf 882806691967041556) (lf 14027071633)) (node (lf 12282388627) (lf 9150449837458353291292) (lf 8781560015069509140550) (lf 12282388627)) (node (lf 1540282755513507910) (lf 123157785346124) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3277119) (lf 118757322850326) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 14630551563) (lf 936849887629803542) (lf 1269787)) (node (lf 106115691405495) (lf 17047175212) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401054597152) (lf 1035947773948379200) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457393) (lf 7969660047360073564168) (lf 3457393) (lf 3457393))) (node (node (lf 53330676293657) (lf 819754091852234776) (lf 8781397864592202580000) (lf 53330676293657)) (node (lf 13423386756) (lf 900822192135667764) (lf 13423386756) (lf 13423386756)) (node (lf 17114718439) (lf 136347495612492) (lf 17114718439) (lf 17114718439)) (node (lf 819740903416971292) (lf 855758702970912776) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335429) (lf 12482609163) (lf 5903624713299868942348) (lf 1335429)) (node (lf 2886000675) (lf 1116992771199516696) (lf 7674737335355692335136) (lf 2886000675)) (node (lf 44535120453701) (lf 9150449850652492824628) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 123151745466452) (lf 1728691) (lf 1728691))) (node (node (lf 42333143965709) (lf 100064618512438) (lf 6124994653782087483412) (lf 42333143965709)) (node (lf 1351106279510458404) (lf 136347495727128) (lf 101166881767472) (lf 1351106279510458404)) (node (lf 14027448523) (lf 864791190724673590) (lf 14027448523) (lf 14027448523)) (node (lf 3162395) (lf 1035951067114553440) (lf 3162395) (lf 3162395))) (node (node (lf 29139004497941) (lf 109957874253835) (lf 999880488116797460) (lf 29139004497941)) (node (lf 170428463505446) (lf 1116978477548601372) (lf 170428463505446) (lf 170428463505446)) (node (lf 66526963769417) (lf 136354073100408) (lf 66526963769417) (lf 66526963769417)) (node (lf 3342667) (lf 11812012080) (lf 3342667) (lf 3342667))) (node (node (lf 18143888236557) (lf 136347495727115) (lf 8781541974282720559126) (lf 18143888236557)) (node (lf 9371806279240076607646) (lf 136347495530540) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1603338648727093284) (lf 1117002666804346952) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 126452897726475) (lf 8191047997842755108872) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2483101701) (lf 9329049644) (lf 7453160222693544607756) (lf 2483101701)) (node (lf 55528894275589) (lf 105558888153112) (lf 7969786163542802956324) (lf 55528894275589)) (node (lf 57730333810761) (lf 1116991671688069172) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712122552) (lf 126450683117652) (lf 16712122552) (lf 16712122552))) (node (node (lf 1433739) (lf 12483387468) (lf 7969687075554907602964) (lf 1433739)) (node (lf 11879702695) (lf 139648446070812) (lf 108864000032838) (lf 11879702695)) (node (lf 62128917192781) (lf 139650191245366) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227943) (lf 96766150443016) (lf 3227943) (lf 3227943))) (node (node (lf 47830433718291) (lf 14630420491) (lf 720658410730946582) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 9150620974244193681436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489179290) (lf 981894682815037504) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539285) (lf 114362765934666) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 17046757488) (lf 7453232287984164061210) (lf 2214846491)) (node (lf 106115221553312) (lf 123159932829740) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108016365720846502) (lf 1008926176720977992) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 109960491499544) (lf 828753600028393480) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 13221798021) (lf 98965375254580) (lf 828752500785184780) (lf 13221798021)) (node (lf 12282355879) (lf 123151745384472) (lf 972878685722574886) (lf 12282355879)) (node (lf 7969930299079227113608) (lf 139650057027636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3227907) (lf 123152013983830) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 17047175179) (lf 7305658332095684329492) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 819740901605031964) (lf 972881980096708670) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 109963645648968) (lf 14698569923) (lf 14698569923)) (node (lf 3309873) (lf 12349243412) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 9060515926) (lf 747680008495218710) (lf 18143619768329)) (node (lf 104466155454634) (lf 100060658843692) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202699612319) (lf 105559827841088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 7674476113383164837896) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 12482609176) (lf 8781559990880253329434) (lf 14966579355)) (node (lf 46734412128323) (lf 7084369478396991160372) (lf 46734412128323) (lf 46734412128323)) (node (lf 1958059) (lf 1117002666804641864) (lf 1958059) (lf 1958059)) (node (lf 9060614168) (lf 855785093397463048) (lf 9060614168) (lf 9060614168)))) (node (node (node (lf 9740205143287027277830) (lf 1035926879402246196) (lf 7969786150348663422988) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 126450683002904) (lf 7231916403891613597738) (lf 96768164659336)) (node (lf 44535388872717) (lf 1035926877858742324) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195149) (lf 123159932960864) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 972878684514615316) (lf 1812111379)) (node (lf 1482805) (lf 981894680399118364) (lf 8191327255104513048646) (lf 1482805)) (node (lf 53332287348821) (lf 17047175244) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408193) (lf 12349292570) (lf 3408193) (lf 3408193))) (node (node (lf 87421711769747) (lf 14630871152) (lf 1071957876451164182) (lf 87421711769747)) (node (lf 106115691372719) (lf 105558888153132) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 1008911877164236864) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375481) (lf 5903633718300100444168) (lf 3375481) (lf 3375481))) (node (node (lf 106113677910173) (lf 98961147199512) (lf 7969786161343779700768) (lf 106113677910173)) (node (lf 56630687948871) (lf 119859251150900) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718383) (lf 136354072559692) (lf 17114718383) (lf 17114718383)) (node (lf 85770967351324) (lf 7969876220142187741192) (lf 85770967351324) (lf 85770967351324)))))) (node (node (node (node (node (lf 286725) (lf 85768618082311) (lf 8191246156226359771144) (lf 286725)) (node (lf 123708011454621) (lf 98962757812248) (lf 891813892027105312) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 1116994974249844788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 126450683117644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1138699) (lf 1116991672695062580) (lf 891813890684928012) (lf 1138699)) (node (lf 10994466657705893576714) (lf 126458467762200) (lf 882806693443436586) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1144050656874528820) (lf 1695823) (lf 1695823)) (node (lf 3244303) (lf 17047437412) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 139650862153735) (lf 7453367392674450538516) (lf 14161191059)) (node (lf 101716973740197) (lf 1008892084881031196) (lf 972891875701358672) (lf 101716973740197)) (node (lf 66526963769431) (lf 12483166292) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 118757993938976) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 1035951068658057312) (lf 8781505945485701529622) (lf 120409073885339)) (node (lf 105015911309487) (lf 139650862153772) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709555343520) (lf 1116998268758032448) (lf 123709555343520) (lf 123709555343520)) (node (lf 3506553) (lf 828744803935240200) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597575) (lf 5637505035) (lf 7453151215494289850380) (lf 1597575)) (node (lf 12013854883) (lf 12482953240) (lf 972865487422292000) (lf 12013854883)) (node (lf 57729796874311) (lf 981894682009731124) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114783975) (lf 17046356052) (lf 17114783975) (lf 17114783975))) (node (node (lf 702640716170477700) (lf 100064887078966) (lf 7453160227091591118868) (lf 702640716170477700)) (node (lf 3288719403) (lf 136347495825432) (lf 972881985465417790) (lf 3288719403)) (node (lf 14966972619) (lf 9150485880549023481910) (lf 14966972619) (lf 14966972619)) (node (lf 3440925) (lf 1117019159478976612) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 9060384844) (lf 7305604289999667413014) (lf 46732801187861)) (node (lf 105015777091751) (lf 119857237229596) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007624) (lf 136351925076068) (lf 136354476007624) (lf 136354476007624)) (node (lf 3539277) (lf 14497022040) (lf 3539277) (lf 3539277))) (node (node (lf 1279038238836817932) (lf 126452897808486) (lf 936831192845123606) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 6711574572) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 1035937872303784008) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771235328024) (lf 7010483398720960593928) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 2483200005) (lf 819754097288069172) (lf 6272586616372495335436) (lf 2483200005)) (node (lf 98967120789636) (lf 105560632983576) (lf 972878685588357156) (lf 98967120789636)) (node (lf 114912455614661) (lf 98962758074420) (lf 114912455614661) (lf 114912455614661)) (node (lf 140204310388927) (lf 1117019159478976596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433759) (lf 12483387478) (lf 7231844334202947633172) (lf 1433759)) (node (lf 16040452267) (lf 810733700471226396) (lf 114361558171728) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 100063075139638) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244331) (lf 81373255860236) (lf 3244331) (lf 3244331))) (node (node (lf 47832447049751) (lf 6711574539) (lf 828752501456273430) (lf 47832447049751)) (node (lf 12953526455) (lf 900818886352863276) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 105558754033728) (lf 53332690001951) (lf 53332690001951)) (node (lf 3539287) (lf 122060286967896) (lf 3539287) (lf 3539287))) (node (node (lf 4228112411) (lf 819740897712504856) (lf 7453277323980437848090) (lf 4228112411)) (node (lf 13624713411) (lf 139653009899564) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 139652608098376) (lf 62129454243941) (lf 62129454243941)) (node (lf 9060401176) (lf 747672311913824264) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 319495) (lf 98961818288139) (lf 7305658327697637818380) (lf 319495)) (node (lf 12416508069) (lf 5772050456) (lf 7674737338654227218470) (lf 12416508069)) (node (lf 1663051) (lf 1117012566435889204) (lf 1663051) (lf 1663051)) (node (lf 3449251) (lf 126450683117654) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 105562445021248) (lf 7674611227969055965204) (lf 10805715085)) (node (lf 105564995960976) (lf 102265051283484) (lf 891820485338775620) (lf 105564995960976)) (node (lf 1531272257522401300) (lf 109963645845576) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3506485) (lf 9932963860) (lf 3506485) (lf 3506485))) (node (node (lf 48929945329673) (lf 126453166162006) (lf 7305703369191469744150) (lf 48929945329673)) (node (lf 1564735) (lf 139650190983212) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 1008911876090413120) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506533) (lf 6124985639985762959368) (lf 3506533) (lf 3506533))) (node (node (lf 1318945) (lf 5771722776) (lf 6494001599448057430048) (lf 1318945)) (node (lf 55531042086981) (lf 8264961099116549947444) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040878251) (lf 6711574604) (lf 16040878251) (lf 16040878251)) (node (lf 17046790168) (lf 999900281473581064) (lf 17046790168) (lf 17046790168))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 7969930263337716285448) (lf 286739)) (node (lf 1008911880453079196) (lf 139650056749080) (lf 101165808025632) (lf 1008911880453079196)) (node (lf 127007486173379) (lf 864790090139303988) (lf 127007486173379) (lf 127007486173379)) (node (lf 1657386792662138928) (lf 126451354222668) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 614411) (lf 139650056749067) (lf 101164465848332) (lf 614411)) (node (lf 12550791339) (lf 123152013983768) (lf 101166479114282) (lf 12550791339)) (node (lf 7449747535) (lf 1008908583326974006) (lf 7449747535) (lf 7449747535)) (node (lf 3162391) (lf 136354072559728) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 109960223162440) (lf 7969885233938512265236) (lf 12013756563)) (node (lf 101167217918116) (lf 139648446332956) (lf 1071978764487688286) (lf 101167217918116)) (node (lf 66526426882073) (lf 12483067990) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260743) (lf 118758396592166) (lf 3260743) (lf 3260743))) (node (node (lf 6862900449933387776138) (lf 126452897726564) (lf 8191237156723686408214) (lf 6862900449933387776138)) (node (lf 140200551833775) (lf 1117002666804314156) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 1116998268758130752) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 7453160220494521352200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 14630092811) (lf 6051207673089068548108) (lf 1335443)) (node (lf 8338730055520019054755) (lf 126456320278552) (lf 7674611236765148987428) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 98961684267060) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 136354072559700) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 100064887177270) (lf 675621314945531924) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 900805692213264412) (lf 936856486981271620) (lf 3154468903)) (node (lf 16040845519) (lf 1008906378532257846) (lf 16040845519) (lf 16040845519)) (node (lf 3178785) (lf 139654620708964) (lf 3178785) (lf 3178785))) (node (node (lf 99516339626117) (lf 9328951372) (lf 6493974572352735019030) (lf 99516339626117)) (node (lf 105015642841255) (lf 9150593952646429409308) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007624) (lf 139653413290086) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293521) (lf 118760007204926) (lf 3293521) (lf 3293521))) (node (node (lf 86322065875085) (lf 1117019159478976523) (lf 8781623039076013375510) (lf 86322065875085)) (node (lf 106115691389089) (lf 17046339628) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 119860189904968) (lf 131407143526567) (lf 131407143526567)) (node (lf 98965375057944) (lf 8191075019440519381000) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 11074084997) (lf 864790093561856052) (lf 7969687071156861091852) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 109956934729752) (lf 7674728330355460833316) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 139650057011252) (lf 114912455614601) (lf 114912455614601)) (node (lf 140204243271870) (lf 139654620708948) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1187857) (lf 12483067915) (lf 8191075026037589147668) (lf 1187857)) (node (lf 1450033) (lf 810733701544968220) (lf 1071975470918910040) (lf 1450033)) (node (lf 123709085524113) (lf 1116992771199991862) (lf 123709085524113) (lf 123709085524113)) (node (lf 3440941) (lf 96766418878476) (lf 3440941) (lf 3440941))) (node (node (lf 86871553228934) (lf 7516880907) (lf 828753600967917590) (lf 86871553228934)) (node (lf 136902151184565) (lf 1008905279020367916) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576312102153994270) (lf 105559827775552) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3318163) (lf 5534653800828964536328) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 85767544340504) (lf 909828290133966874) (lf 6375858207)) (node (lf 14161600707) (lf 126451354222636) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 1035937872303915080) (lf 62129454243913) (lf 62129454243913)) (node (lf 123154362794008) (lf 8191120055436793167880) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1368199) (lf 119858847449099) (lf 7305676342096147333132) (lf 1368199)) (node (lf 12416508041) (lf 126450682986520) (lf 8781559997477323096102) (lf 12416508041)) (node (lf 13893198019) (lf 1008905280094470196) (lf 13893198019) (lf 13893198019)) (node (lf 3178761) (lf 126451354222678) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 105562445103168) (lf 7231916391796985692180) (lf 11879456905)) (node (lf 12148170899) (lf 981890282352541724) (lf 972885278631592004) (lf 12148170899)) (node (lf 52232775720983) (lf 139651400024136) (lf 52232775720983) (lf 52232775720983)) (node (lf 3424567) (lf 104463671476246) (lf 3424567) (lf 3424567))) (node (node (lf 10330573011789929414664) (lf 136348770959446) (lf 855785094336987158) (lf 10330573011789929414664)) (node (lf 1432179870104207390) (lf 14631256108) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1585320401457315872) (lf 1116998268757917760) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342703) (lf 7231790284410349322248) (lf 3342703) (lf 3342703))) (node (node (lf 53328528777241) (lf 7516553240) (lf 7674593220167616217120) (lf 53328528777241)) (node (lf 109964384813188) (lf 9150404814656219037748) (lf 109964384813188) (lf 109964384813188)) (node (lf 1957999) (lf 17046339660) (lf 1957999) (lf 1957999)) (node (lf 810733698323546123) (lf 7453340364479616499720) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1106053) (lf 98965375057964) (lf 999873891047030792) (lf 1106053)) (node (lf 1335331) (lf 100062269456408) (lf 7674728328156437577760) (lf 1335331)) (node (lf 1035941177416278150) (lf 864790091213045812) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023603) (lf 17046569036) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 864791193341919286) (lf 972854492306014220) (lf 1663115)) (node (lf 26941055131661) (lf 139653009899544) (lf 891813893100847152) (lf 26941055131661)) (node (lf 6375989319) (lf 7379562420672666271798) (lf 6375989319) (lf 6375989319)) (node (lf 3408153) (lf 123152819322976) (lf 3408153) (lf 3408153))) (node (node (lf 46730922074131) (lf 119860189790219) (lf 909808495569223700) (lf 46730922074131)) (node (lf 1499191) (lf 85768618541084) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 17047175254) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244363) (lf 11409358890) (lf 3244363) (lf 3244363))) (node (node (lf 8043618172539877081226) (lf 9060614244) (lf 7969885235038023893014) (lf 8043618172539877081226)) (node (lf 9371810785588751548574) (lf 14630354988) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 195720049893412) (lf 109957874286664) (lf 195720049893412) (lf 195720049893412)) (node (lf 12483354635) (lf 675614717875765256) (lf 12483354635) (lf 12483354635)))) (node (node (node (lf 1089541) (lf 126452897726508) (lf 828744804203675660) (lf 1089541)) (node (lf 55528894275619) (lf 900825483422728216) (lf 828759099465662500) (lf 55528894275619)) (node (lf 57730333745221) (lf 98962758008884) (lf 57730333745221) (lf 57730333745221)) (node (lf 206716307046488) (lf 123152819290196) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1433745) (lf 105565599621184) (lf 7010456383720266088468) (lf 1433745)) (node (lf 7449468967) (lf 85768618213404) (lf 936857586492899398) (lf 7449468967)) (node (lf 62128917192783) (lf 139650191228982) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227941) (lf 139654620708976) (lf 3227941) (lf 3227941))) (node (node (lf 98966046916740) (lf 9060401236) (lf 7305631311597431685142) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 1116978477548732444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 900825483691229248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424597) (lf 114362497499206) (lf 3424597) (lf 3424597))) (node (node (lf 87971467575436) (lf 139653412905062) (lf 7305631313796454940698) (lf 87971467575436)) (node (lf 106115624272032) (lf 7516897324) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 109958679674952) (lf 131407143297191) (lf 131407143297191)) (node (lf 105562176487448) (lf 7453223270889304653832) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 13221601413) (lf 900818886352863243) (lf 7453205258689818394636) (lf 13221601413)) (node (lf 11745419427) (lf 1117002666804314136) (lf 972867686445547556) (lf 11745419427)) (node (lf 119310502109321) (lf 1035926877187522612) (lf 119310502109321) (lf 119310502109321)) (node (lf 3162371) (lf 14630649942) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 136351925198968) (lf 7453223277486374420500) (lf 5435957261)) (node (lf 62126769446957) (lf 1144013271868014620) (lf 8191246185913173721150) (lf 62126769446957)) (node (lf 123159329751184) (lf 105565599203392) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178801) (lf 82473304375316) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768341) (lf 17046339595) (lf 7674593214670058078230) (lf 18143619768341)) (node (lf 105015911276699) (lf 139650056749100) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862863) (lf 105558888316992) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440993) (lf 7231754255613330292744) (lf 3440993) (lf 3440993))) (node (node (lf 14966595743) (lf 1116978477548142616) (lf 7453376403172240179226) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 17046569004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 1035937872975020104) (lf 66527500738633) (lf 66527500738633)) (node (lf 9328951320) (lf 7453277314084833198088) (lf 9328951320) (lf 9328951320)))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020367883) (lf 8191120057635816423436) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 14630436888) (lf 999890383721447462) (lf 12416589961)) (node (lf 44535388921925) (lf 98963563511860) (lf 44535388921925) (lf 44535388921925)) (node (lf 3293449) (lf 17046569046) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 1008911878976176192) (lf 891813891221798932) (lf 14027202705)) (node (lf 12550824099) (lf 1144019868937879580) (lf 7969930297422576746566) (lf 12550824099)) (node (lf 1540282755513507862) (lf 12483067980) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3309887) (lf 10067181590) (lf 3309887) (lf 3309887))) (node (node (lf 10404098780955983101962) (lf 14630871140) (lf 972878684648833046) (lf 10404098780955983101962)) (node (lf 106115691405487) (lf 900825483422728236) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 119859653247040) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 8191020976244990836744) (lf 3482023) (lf 3482023))) (node (node (lf 87045020344130017658339344) (lf 102266661404696) (lf 828755800662294560) (lf 87045020344130017658339344)) (node (lf 1630279) (lf 102266661601332) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 17046356044) (lf 16040911055) (lf 16040911055)) (node (lf 102265051504668) (lf 7305793433487435923464) (lf 102265051504668) (lf 102265051504668))))) (node (node (node (node (lf 1597573) (lf 105557411594251) (lf 6272559594774731063308) (lf 1597573)) (node (lf 11208532131) (lf 105565599039512) (lf 8191246169420499304480) (lf 11208532131)) (node (lf 48933166964805) (lf 1144019870548492340) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255098540210) (lf 6711590996) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 42334217805837) (lf 100064618528822) (lf 6272568606372032331796) (lf 42334217805837)) (node (lf 1351106279510458380) (lf 17046470680) (lf 7969930285327948841008) (lf 1351106279510458380)) (node (lf 14027448519) (lf 864791191529979958) (lf 14027448519) (lf 14027448519)) (node (lf 3195163) (lf 1144040764222521440) (lf 3195163) (lf 3195163))) (node (node (lf 46731190542357) (lf 1035937874518523976) (lf 5903651740395191353366) (lf 46731190542357)) (node (lf 170428463505430) (lf 139648446398492) (lf 170428463505430) (lf 170428463505430)) (node (lf 53332287234073) (lf 17047437498) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391821) (lf 12752191550) (lf 3391821) (lf 3391821))) (node (node (lf 15944730714125) (lf 136348770959460) (lf 7674755344256643710998) (lf 15944730714125)) (node (lf 1581121) (lf 17046274092) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 139651399123016) (lf 1892455) (lf 1892455)) (node (lf 136348502523915) (lf 6051252706886319079432) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630585349) (lf 136348502523948) (lf 7674521151578461880332) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 119859652853784) (lf 8191147092427720228900) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 139650056945716) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905708208312) (lf 7517012052) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695883) (lf 12483354708) (lf 6125039689778361270292) (lf 1695883)) (node (lf 12819243183) (lf 6715425576528734748700) (lf 1071965575314260038) (lf 12819243183)) (node (lf 53331750395921) (lf 119858982060086) (lf 53331750395921) (lf 53331750395921)) (node (lf 3260711) (lf 108860778528776) (lf 3260711) (lf 3260711))) (node (node (lf 30238650343447) (lf 123154362794068) (lf 8781370837496880168982) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 1144040759659118620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 8265042170506912530496) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359063) (lf 118760812511306) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 139654620831864) (lf 7969741122048971030554) (lf 2214846487)) (node (lf 4765294659) (lf 14630551596) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 119860190019656) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 9328754712) (lf 7305658325498614562824) (lf 9328754712) (lf 9328754712)))) (node (node (node (lf 7231862348606289805445) (lf 98965106884660) (lf 7969732107153134878732) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 6711509016) (lf 999900283486847014) (lf 15503581351)) (node (lf 936859236700815496) (lf 1008926175378800692) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3252619) (lf 1035951066443415638) (lf 3252619) (lf 3252619))) (node (node (lf 3288604689) (lf 17047175307) (lf 8191102047635353419796) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 900822190525055004) (lf 8781623061066245931070) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 109963645714504) (lf 14698569875) (lf 14698569875)) (node (lf 3375413) (lf 107762072190996) (lf 3375413) (lf 3375413))) (node (node (lf 48930482233367) (lf 6711590923) (lf 6494019608349008805910) (lf 48930482233367)) (node (lf 104466155454618) (lf 100061195714604) (lf 104466155454618) (lf 104466155454618)) (node (lf 1144037465621479630) (lf 105560633147456) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3539297) (lf 8190984947447971807240) (lf 3539297) (lf 3539297))) (node (node (lf 12819095703) (lf 105557411594264) (lf 972862188887408666) (lf 12819095703)) (node (lf 55530505150531) (lf 7379517383576880857140) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859787) (lf 139651399417928) (lf 1859787) (lf 1859787)) (node (lf 9329049624) (lf 882806691161735176) (lf 9329049624) (lf 9329049624)))) (node (node (node (lf 9731907717) (lf 1035926877187244043) (lf 8191147079233580695564) (lf 9731907717)) (node (lf 101166211170440) (lf 7516897304) (lf 7674638261661448142890) (lf 101166211170440)) (node (lf 1495239061920104516) (lf 9150620987438333214772) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3244301) (lf 1117015867520909408) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1035933474257109003) (lf 999900282278887444) (lf 1812127763)) (node (lf 20669964324) (lf 900805694092541980) (lf 972886378143219782) (lf 20669964324)) (node (lf 48934106603593) (lf 12482953300) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440961) (lf 111061009776666) (lf 3440961) (lf 3440961))) (node (node (lf 102815008792731) (lf 136354072715384) (lf 7305766419586253045782) (lf 102815008792731)) (node (lf 106115691372703) (lf 119859652853804) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958062288) (lf 9150593972437638709312) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408249) (lf 6051207670890045292552) (lf 3408249) (lf 3408249))) (node (node (lf 123705863954589) (lf 98961684070424) (lf 792721502327144480) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 1008908583192756276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773452495) (lf 123152013983820) (lf 140203773452495) (lf 140203773452495)) (node (lf 85767544340491) (lf 8191237149027105013768) (lf 85767544340491) (lf 85767544340491)))))) (node (node (node (node (node (lf 548869) (lf 85771235917852) (lf 891787499989942280) (lf 548869)) (node (lf 123708011454609) (lf 1035926877187244056) (lf 936849888300892192) (lf 123708011454609)) (node (lf 113812943986883) (lf 139650460450868) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856716849) (lf 7517012044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106507) (lf 1116991671687872523) (lf 909828289194442764) (lf 106507)) (node (lf 10994466657705893576714) (lf 14630649880) (lf 891813892698193962) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 900822192269885494) (lf 5436465227) (lf 5436465227)) (node (lf 3293455) (lf 126458467844198) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 139650862735424) (lf 7674728321559367811092) (lf 10403111059)) (node (lf 101716973740181) (lf 85768618475548) (lf 8781623070961850581072) (lf 101716973740181)) (node (lf 53332287348761) (lf 136351925076052) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162439) (lf 10738270240) (lf 3162439) (lf 3162439))) (node (node (lf 102815008776339) (lf 1035951066443415563) (lf 7305793441184017317910) (lf 102815008776339)) (node (lf 140200551866551) (lf 109956800512044) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 139650862448704) (lf 1892579) (lf 1892579)) (node (lf 3539321) (lf 7010438362724686807048) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1204363) (lf 9328820268) (lf 7674512144379207122956) (lf 1204363)) (node (lf 15235080355) (lf 14631256088) (lf 1071944679627227168) (lf 15235080355)) (node (lf 44535120453641) (lf 900818888232075316) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114783927) (lf 123159932829780) (lf 17114783927) (lf 17114783927))) (node (node (lf 79174300680324) (lf 1035927978913873974) (lf 7674521155976508391444) (lf 79174300680324)) (node (lf 3288719399) (lf 17046568984) (lf 104465953521726) (lf 3288719399)) (node (lf 16040714443) (lf 1116992771199696950) (lf 16040714443) (lf 16040714443)) (node (lf 3473693) (lf 139653412601956) (lf 3473693) (lf 3473693))) (node (node (lf 46732801122309) (lf 9060401228) (lf 8191048005539336503318) (lf 46732801122309)) (node (lf 105015777091735) (lf 1117012564825276444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034163400) (lf 17047175268) (lf 15034163400) (lf 15034163400)) (node (lf 3178833) (lf 14899675230) (lf 3178833) (lf 3178833))) (node (node (lf 1279039888305586188) (lf 126451354222603) (lf 8781587010278994346006) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 126450682986540) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1612349146718330950) (lf 109958679658568) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 9328492568) (lf 7231844327605877866504) (lf 9328492568) (lf 9328492568)))) (node (node (node (lf 4630683653) (lf 819754097556504628) (lf 828747003226963980) (lf 4630683653)) (node (lf 1368103) (lf 1116998268757737496) (lf 101166076461092) (lf 1368103)) (node (lf 119310502125765) (lf 1035926877187506228) (lf 119310502125765) (lf 119310502125765)) (node (lf 140204310257855) (lf 139653412601940) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695903) (lf 123157785665632) (lf 7305631310497920057364) (lf 1695903)) (node (lf 12819226791) (lf 810733700605444124) (lf 1071971072872398928) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 1116992771199893558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260715) (lf 82472767504396) (lf 3260715) (lf 3260715))) (node (node (lf 84022336846697872777953286) (lf 126452897726548) (lf 7305649325995941199894) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 98961147199532) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393488019486) (lf 105558888251456) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162463) (lf 14496366680) (lf 3162463) (lf 3162463))) (node (node (lf 6375596059) (lf 102265050595352) (lf 7969786158045244817434) (lf 6375596059)) (node (lf 14161584323) (lf 126450683117612) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1008916275210747976) (lf 66527500755045) (lf 66527500755045)) (node (lf 9328836632) (lf 828755799051681800) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 581639) (lf 98965375336500) (lf 8191102043237306908684) (lf 581639)) (node (lf 11208532105) (lf 14630420504) (lf 8191246172719034187814) (lf 11208532105)) (node (lf 12175202411205714526218) (lf 139652607934516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3482023) (lf 7517012054) (lf 3482023) (lf 3482023))) (node (node (lf 11879456909) (lf 105562176651328) (lf 8191120062033862934548) (lf 11879456909)) (node (lf 12282405043) (lf 1116994972639232028) (lf 7969930296323065118788) (lf 12282405043)) (node (lf 186922681532436) (lf 1035937877941076040) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522869) (lf 87970996813846) (lf 3522869) (lf 3522869))) (node (node (lf 48930482233353) (lf 9060614230) (lf 7674638250666331865110) (lf 48930482233353)) (node (lf 35738356211759) (lf 109963645616172) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 105559827857472) (lf 1843297) (lf 1843297)) (node (lf 3539301) (lf 6493920521460625080328) (lf 3539301) (lf 3539301))) (node (node (lf 35736342749209) (lf 14630092824) (lf 828753601639006240) (lf 35736342749209)) (node (lf 55530505150469) (lf 819754094939258932) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040681643) (lf 126450682986572) (lf 16040681643) (lf 16040681643)) (node (lf 85764859985931) (lf 101164197412872) (lf 85764859985931) (lf 85764859985931))))) (node (node (node (node (lf 548883) (lf 139648446816284) (lf 936823496263729160) (lf 548883)) (node (lf 8265006124671624773776) (lf 864791188308672536) (lf 1071957877122252832) (lf 8265006124671624773776)) (node (lf 927851487757353094) (lf 864790090273521716) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1657386792259289136) (lf 1117019159478976588) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1155211) (lf 102266796302390) (lf 7969849200743446724620) (lf 1155211)) (node (lf 12550758563) (lf 1035951066443415576) (lf 7674755355251759988778) (lf 12550758563)) (node (lf 5302214727) (lf 102266796015670) (lf 5302214727) (lf 5302214727)) (node (lf 3227927) (lf 17047437424) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 109956800512011) (lf 8191246162823429537812) (lf 14161240211)) (node (lf 101167217918100) (lf 85767679016988) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332287332425) (lf 126456320278614) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293511) (lf 11140923430) (lf 3293511) (lf 3293511))) (node (node (lf 8043492070650799079562) (lf 126450683117579) (lf 882787997316579350) (lf 8043492070650799079562)) (node (lf 140200551833759) (lf 139651399090220) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859747) (lf 139650862547008) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 7674521149379438624776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 123151745122315) (lf 6124994649384040972300) (lf 1597587)) (node (lf 1351717) (lf 12483166232) (lf 7969759141945038684196) (lf 1351717)) (node (lf 48933703852101) (lf 98961818484788) (lf 48933703852101) (lf 48933703852101)) (node (lf 206716307046488) (lf 17047437396) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187979) (lf 1116992772206690358) (lf 5903651739295679725588) (lf 1187979)) (node (lf 4228243499) (lf 85767007600668) (lf 972885284000301124) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 100062269702198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244321) (lf 1117019159479058534) (lf 3244321) (lf 3244321))) (node (node (lf 810733704834072708) (lf 126450682920971) (lf 828750302432985110) (lf 810733704834072708)) (node (lf 105015642742935) (lf 1144037461124186140) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007624) (lf 136351925076080) (lf 136354476007624) (lf 136354476007624)) (node (lf 3342673) (lf 130854635290686) (lf 3342673) (lf 3342673))) (node (node (lf 88521223348365) (lf 1117019160754192486) (lf 1071939182069088278) (lf 88521223348365)) (node (lf 106115691323553) (lf 14630436908) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 1008916274136924232) (lf 127008828350631) (lf 127008828350631)) (node (lf 100064618266648) (lf 720650714149552136) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 13221568645) (lf 864790088797028363) (lf 6272613637970259607564) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 119860189790232) (lf 7674737337554715590692) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 119858847727668) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204243140798) (lf 123159932829782) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1140957193) (lf 12483387492) (lf 720657311219318804) (lf 1140957193)) (node (lf 35737416622125) (lf 8486313007608072929308) (lf 122058139566174) (lf 35737416622125)) (node (lf 123159329751240) (lf 1144050657008746550) (lf 123159329751240) (lf 123159329751240)) (node (lf 3457325) (lf 107761535320076) (lf 3457325) (lf 3457325))) (node (node (lf 100065692762246) (lf 136348502523988) (lf 7010510428015306260502) (lf 100065692762246)) (node (lf 16711622837) (lf 98962757812268) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 105560633081920) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342687) (lf 6124949611188743929864) (lf 3342687) (lf 3342687))) (node (node (lf 10805829787) (lf 85768618082328) (lf 972878684917268506) (lf 10805829787)) (node (lf 15235342531) (lf 1117019159478976556) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 109958679789640) (lf 66527500755017) (lf 66527500755017)) (node (lf 123154631229464) (lf 765686710423339016) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1630343) (lf 119858848161844) (lf 7453250294686092181516) (lf 1630343)) (node (lf 12416589989) (lf 7516880920) (lf 8191291208715307974694) (lf 12416589989)) (node (lf 14698537163) (lf 9150593965840568942644) (lf 14698537163) (lf 14698537163)) (node (lf 3211529) (lf 1117019159478976598) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 119859652853771) (lf 8191147083631627206676) (lf 14026940553)) (node (lf 12550856883) (lf 864776897073512476) (lf 999906876395864132) (lf 12550856883)) (node (lf 48934106488855) (lf 12482936908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522871) (lf 108861718052886) (lf 3522871) (lf 3522871))) (node (node (lf 10330573015638421454856) (lf 17046757462) (lf 882806692101259286) (lf 10330573015638421454856)) (node (lf 1432179870104141854) (lf 12483067948) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1585320401457250336) (lf 1008926176184107072) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408241) (lf 7305577260705321746440) (lf 3408241) (lf 3408241))) (node (node (lf 53330676293661) (lf 136347495268376) (lf 8191102054232423186464) (lf 53330676293661)) (node (lf 109964384813188) (lf 1144014372990271540) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856897071) (lf 6711590988) (lf 62129856897071) (lf 62129856897071)) (node (lf 810733704162213916) (lf 7969849198544423469064) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1138821) (lf 100064886702124) (lf 5534689831825006821388) (lf 1138821)) (node (lf 2617548835) (lf 1035927976698888216) (lf 8191237162221244547104) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8486367063997741006900) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 139654620708940) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 900819985864507399) (lf 5682272796012252938260) (lf 1155085)) (node (lf 24741897609229) (lf 126450683117592) (lf 936849889374634032) (lf 24741897609229)) (node (lf 7449731143) (lf 864791189650931766) (lf 7449731143) (lf 7449731143)) (node (lf 3490073) (lf 1117015860944076896) (lf 3490073) (lf 3490073))) (node (node (lf 29139004465171) (lf 1008916276754251848) (lf 936830093333495828) (lf 29139004465171)) (node (lf 34638307581975) (lf 1035913683047972892) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 14631256164) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260747) (lf 12349472816) (lf 3260747) (lf 3260747))) (node (node (lf 1286173) (lf 7517011979) (lf 8191246163922941165590) (lf 1286173)) (node (lf 9371810785588751483038) (lf 6711509036) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1603338648727093284) (lf 1035937872303718472) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 9060384779) (lf 6125012661583527231496) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 872488965) (lf 126450682658827) (lf 7231799293808627335180) (lf 872488965)) (node (lf 55528894341157) (lf 105558217064472) (lf 7231916400593078714404) (lf 55528894341157)) (node (lf 48933166948361) (lf 1035926877187440692) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905775325369) (lf 1117015860944044116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 109963646132296) (lf 7305604288900155785236) (lf 1695889)) (node (lf 7449600047) (lf 85769423519772) (lf 972886383511928902) (lf 7449600047)) (node (lf 53331750395977) (lf 1008906378532274230) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162407) (lf 82472499068936) (lf 3162407) (lf 3162407))) (node (node (lf 98966516703364) (lf 9328836692) (lf 7969714098252183502870) (lf 98966516703364)) (node (lf 9076653869361651925142) (lf 139648446529564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244874) (lf 900825484228100160) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473749) (lf 118760544075846) (lf 3473749) (lf 3473749))) (node (node (lf 86321998758028) (lf 136348502524016) (lf 7969714100451206758426) (lf 86321998758028)) (node (lf 106115624206496) (lf 136347495612460) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805189808295) (lf 1117002666804428872) (lf 135805189808295) (lf 135805189808295)) (node (lf 105562444922904) (lf 8191093033839028895752) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 11074183301) (lf 98965106819124) (lf 7674566187574735667212) (lf 11074183301)) (node (lf 12282290339) (lf 139651399090200) (lf 891813892429758502) (lf 12282290339)) (node (lf 119311039013001) (lf 98963563397172) (lf 119311039013001) (lf 119311039013001)) (node (lf 3187075) (lf 136354072559702) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 136351925231736) (lf 7674584206371291693076) (lf 2214731785)) (node (lf 62125695672337) (lf 819740899725983772) (lf 7969903271426765963326) (lf 62125695672337)) (node (lf 1008921229322158224) (lf 1008911882130292800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211569) (lf 84672327663636) (lf 3211569) (lf 3211569))) (node (node (lf 13745439023113) (lf 14630838358) (lf 7969741119849947774998) (lf 13745439023113)) (node (lf 105015911211163) (lf 864791188308672556) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862815) (lf 119859653017664) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473761) (lf 7305541231908302716936) (lf 3473761) (lf 3473761))) (node (node (lf 10671579287) (lf 139648445939736) (lf 891797395594592282) (lf 10671579287)) (node (lf 1613893) (lf 139654620708908) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 9150620998433449492552) (lf 66528037642313) (lf 66528037642313)) (node (lf 126452897726488) (lf 7969786148149640167432) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 9740205138888510980100) (lf 98962757812235) (lf 765688909446594572) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 123151745466392) (lf 8781650069469870669862) (lf 828759099600830600)) (node (lf 44535388921869) (lf 1116991671688265780) (lf 44535388921869) (lf 44535388921869)) (node (lf 3326217) (lf 139654620708950) (lf 3326217) (lf 3326217))) (node (node (lf 7674638256168252833928) (lf 105562176782400) (lf 909828289731313684) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 900805693018800156) (lf 8191291226307494019142) (lf 12550824083)) (node (lf 1540279456911376406) (lf 12483166284) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3350935) (lf 130851950936086) (lf 3350935) (lf 3350935))) (node (node (lf 1270031589472165898) (lf 126458468032614) (lf 999900282413105174) (lf 1270031589472165898)) (node (lf 106115691405471) (lf 105558217064492) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 1117012567241195584) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539313) (lf 666607518621007880) (lf 3539313) (lf 3539313))) (node (node (lf 87046200935750735069642768) (lf 864790088797028376) (lf 765699904562872352) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 102266661666868) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 14630551628) (lf 16040911023) (lf 16040911023)) (node (lf 864776899690758172) (lf 7453367386077380771848) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1138823) (lf 105562444922924) (lf 828743704692031500) (lf 1138823)) (node (lf 11476967587) (lf 109963645616152) (lf 891800694129475616) (lf 11476967587)) (node (lf 57729259987013) (lf 900818886621462580) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114800375) (lf 126450683002964) (lf 17114800375) (lf 17114800375))) (node (node (lf 80999653353768227677749252) (lf 119858982346806) (lf 6493929535256949604372) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 126451354222616) (lf 972874283515314224) (lf 1351104630041640972)) (node (lf 14966989007) (lf 9150449851752004452406) (lf 14966989007) (lf 14966989007)) (node (lf 3277083) (lf 1117015860944175200) (lf 3277083) (lf 3277083))) (node (node (lf 29138736029701) (lf 109960223391816) (lf 6125012669280108625942) (lf 29138736029701)) (node (lf 170427993604118) (lf 85768618557468) (lf 170427993604118) (lf 170427993604118)) (node (lf 66526963769369) (lf 123157785378912) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440973) (lf 13154844740) (lf 3440973) (lf 3440973))) (node (node (lf 18143888187405) (lf 17046757476) (lf 8191264178321450680342) (lf 18143888187405)) (node (lf 35738356162593) (lf 5772050476) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 109956934828104) (lf 61029942616135) (lf 61029942616135)) (node (lf 17046757387) (lf 6125039683181291503624) (lf 17046757387) (lf 17046757387)))) (node (node (node (lf 1409392645) (lf 136347495268363) (lf 7969669056758351577100) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1008911876090232856) (lf 792723701350400036) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 98961818550324) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905708208312) (lf 136347495727188) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302663) (lf 12482936843) (lf 6272613642368306118676) (lf 1302663)) (node (lf 16040468655) (lf 7084360458003596869660) (lf 936859785516154954) (lf 16040468655)) (node (lf 62127843418129) (lf 1035947773277290550) (lf 62127843418129) (lf 62127843418129)) (node (lf 3309863) (lf 114358336749576) (lf 3309863) (lf 3309863))) (node (node (lf 47830836387863) (lf 123151745449995) (lf 6125057705276382412822) (lf 47830836387863)) (node (lf 106115288719541) (lf 1116978477548830748) (lf 106115288719541) (lf 106115288719541)) (node (lf 999919527894007962) (lf 8486403099391829803072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408215) (lf 13556842570) (lf 3408215) (lf 3408215))) (node (node (lf 4228128799) (lf 139654620864632) (lf 8191102050933888303130) (lf 4228128799)) (node (lf 5033730115) (lf 14630649900) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 1035947774485250120) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 9060384792) (lf 7453232278088559411208) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 1105927) (lf 98961684070411) (lf 8191093036038052151308) (lf 1105927)) (node (lf 15503646887) (lf 7516815384) (lf 101166210678822) (lf 15503646887)) (node (lf 972888033719779464) (lf 119858847842356) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3260675) (lf 123152819290198) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 900825487650652224) (lf 6494019607249497178132) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 102265051054108) (lf 7674737355146901635140) (lf 11216124835161333678096)) (node (lf 119860928987282) (lf 109963645730888) (lf 119860928987282) (lf 119860928987282)) (node (lf 3391797) (lf 108861583835156) (lf 3391797) (lf 3391797))) (node (node (lf 48929945346057) (lf 9328951382) (lf 828755799991205910) (lf 48929945346057)) (node (lf 104466155389082) (lf 100062269456428) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926708908190) (lf 1116998268757901376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391845) (lf 5534689829625983565832) (lf 3391845) (lf 3391845))) (node (node (lf 14966579351) (lf 109955994976280) (lf 6125057710773940551712) (lf 14966579351)) (node (lf 46734412161093) (lf 819754093865517108) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859755) (lf 1144050658216706120) (lf 1859755) (lf 1859755)) (node (lf 136348502523928) (lf 891813890416492552) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13490004101) (lf 98965107114036) (lf 792710507210866700) (lf 13490004101)) (node (lf 101166882275464) (lf 136347495612440) (lf 7969786166841337839658) (lf 101166882275464)) (node (lf 1495239061920104460) (lf 1144040761269731380) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3293453) (lf 126458467762276) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 105562176880704) (lf 101165002719252) (lf 10134659219)) (node (lf 20669964308) (lf 900805694897848348) (lf 999907975907491910) (lf 20669964308)) (node (lf 66526426882133) (lf 14631256148) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473729) (lf 96767761055776) (lf 3473729) (lf 3473729))) (node (node (lf 120407194837147) (lf 17047437447) (lf 7969849206241004863510) (lf 120407194837147)) (node (lf 140200686117047) (lf 105559827677228) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 1144037463540105280) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424633) (lf 6124994647185017716744) (lf 3424633) (lf 3424633))) (node (node (lf 123708011454623) (lf 98961818288152) (lf 8781442900588476366880) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 102266661797940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 123152819290188) (lf 140203773452463) (lf 140203773452463)) (node (lf 85771235786780) (lf 882780300735184904) (lf 85771235786780) (lf 85771235786780)))))))
set_option maxRecDepth 524288 in
private def p32546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50760e282af06d51c4e0328712a7b3074c9ec535d81264d72992c06f26494c8e077932288e7025423940ab811e02aa053c08f014d098603682608523024c14842238126088a208c06f0821054e0358152810701a404140a5811e0292054c08f01510536035814ca62b024498a418f8122063a0c6c0910319064e0488192882701bc209441580de1052a0dc6210c714d0e1e59342a66b013c99a531180da4c42a0cc6af03e94fb69f68072a73f01ac9cf54178b1a00caa0ac0ff029f01ac0a746cf8dc61dd4367415180d6054282ad055033606648125055a0aa067486453af80d607440a846c18d820a22361d3af0d854ce62bc9338a82715ec106469f81121a7aa08c1d50aee082a20bc06f082d1a7e0bc869f0511503e2bb940d83aa158a363d34d0ac51a7e363869e8e9b03cc26946f58e9a1bd29c9c2b300ca07141b593930d771aec3bc86f0a817184c327471b8dee1c6a34dc7890d35502604380d30532010404f540781f205540a35405805e0fc29c8c1d101954ca6027932899830a640699390997f32fc66085c51979093e032824ea80703d424e80caa80303d49ffc49f01954ff617080caa7f703a40dc53f98e0e19b23bbc7770e0a1c0c1d453f58d3a1c22347c68f03f11c4e15693928e171c24340c78b0e2502b603080ad0d021e243368077000a4e52342c0ad0d021a143c487790cda1c2c9fa83fca7ef0cbc1cd53f5800e01da32ec0d9091e19729f9c0d9092a168c32e47278e4e131a344c68901594ece05686810f1219b403b414980c2056c0a4465d885a018432e539d8d0202b29cad395049d4cfe02b933e8d27018434946bf8ce21b6203dc06100f51a4e01d80728ceb056c06b82a700c219d43a686bf049a0034002939c8ceb018433a869327651bce3b586f2a747004c05693a30cb11b263a686c8a7e303fc0a546838d0602b29f7d3e907514fb69e981f4a7d70af41cb428581160a12347c68f0d5d1b1e3b586c68cff1b243a6867ea793023c07393c8a7d31dfc37e46698cd21ce29f3c4d90ad91dfe3c0877e8d0f1a1c05647338f1a1cca9a8c15505fd1b06360935105b54f961318334a7c707641cd53e18b8e4c7a9efc3bb275303949d453dd8736074c1dd53db8942032a35bc0e30d6d4e3605980b92719052e03581dd064e052a9ecc3ad01d60822143c287015a4e8c36153d78f121b029eac7790d754f4e35786718ef219c29e8c0f30af608429e7c0c707354f3617e9383a70618c29e5c6c3275e0b729a4c04b269119ee3c5867a8dab1b5416e53c980a602929dcc08b00ca086c9dc82870d724f1e3c586c2a78b08141dd53c380ca4ee29d5c0d305320b7235bc08f00920292331c049009606da32bc6b70d7e195c331866d0e1e4eaa9e0c6850159197605686810d0a195c32e866d0e164eae9d58076a77f1de438553bd83ba01ac1938150a7771afc3a6870ea773086c12753b7878213c420253b58196009c0a653b380e6000c0a353b1813e0b6c33d93af8f161b5a9d6c0950936032a347c7790d1d1b6e33186daa757001c1ff53a9811e06bc9c6468d8f121a329d3c76b0d3d4e6e9cd86b6a74b1e2435b469d8f161a72383c7890e0d4e8e3c58682a7430ebc1cb46ad8d5a07da9c7c0dd03ea02b49c786ac832302440c8539f81fe052a9cec14700e61a349cdc7890cd94e6606e9390a72f198c35f53958d7e02b43318686832b02440ca5393843609320cac10703294e4616d86d5815a1b549c7c7890d014e3602880a4a71702cc3b9c0b50735199e33387728ddf02440ca4395895215f21c9c395018a0e4a335c66b0ddd089e11282270c39466e8cd91530b4246629c4c61f270f0d4431d46698cd21e129c2c1ed0ad94e0e3be86df8f1a1b7a332c77f0cca1bf41d0538187ee13ca9bfc2e7061d4df62b6937b8eb219a438083a2a6f307cc1d1478f863a1be637c86e98f1e1ba29bbc7330f1a1d4a9bac1ef07451b8637083a30cca1bf29b9c14106394dc635287358f021cd29b7c61f0c994db607983baa6d705c434bc6690d2d4da61028584a6cf13cc9b2c7310e7b1e3c39e53638d4a4d863c086e0a6bf141c0a084f4a6bb0b0c148535b8ad613663bf87810ea9133e26780b709b14d6627e84e0a6af006401783ea8443088410f8360a6ab0de41ae532787964c9a707c34b061938369aa8e0d0b8a17447074e0d9c26171c70653559c12381c2e58e04a6a74d4c806842520054d4e9a5900f085240029a8c7890da94d3e25481df0abd4d3605b80c704154d2e21d8423200d103e037840ea69301a407580828d231dac348534785d20c329a2c0bd018600ca9a1c06f0946103a9a0c61f0ab94cfe185812ea67b12b4065533b820a137a99cc49f266f07542af463f8c4218fa99ac0eb00d2115404147478f121d1a109c0ff0261083610980b304194cce2918640a663187c31e532f818a083a996c0f105c94cae15f8600a64f025425184728ac302541e293268abb1584063855ca6471274991532980d203bc2298082a64f126c2395325893a11342075323889a135a990c51f0c65088e1118290a63f18c498ec59526371df43afc78d0ebd4c6626584cd01954c5e2868632a62b043c0c74e5fa62a38d427f8e5ea62b14142888e20a6270b54307531184460b0413044438a0612dc221429b85aa0a6a987c4b909823802221c3f70885) (ReplayFast.packedGroup 6 0x66c84c54ff8a02138aa7ec1410a02047427a936509c553ee27191b185fe1b9c39d50b1811e009c00b8091026a06c2822c08f0126024482291b1033e42c2a7cc03727f3123c9fc54f7863a18cc3358786a76f4edc18e54f5804e02e40a954f38cd2138aa78d31d0c5d53be0ce9058845701540534229845208ac30e54ed891e0f0420294eb8e1611a2a74c0f509a9195603282170ca9539e10b823ca9cb0144a5454e381e253860e980caa9bf03c4a6ec1d50195536e95784332585536687c843321e5535e2558414a9ab0ae4a69c21f052153460e982bd075e0e42a67c04d010537562ea85d11ba9373e2e585cf0b8e373aa66d30b24e6169497e54cb8ba2166ca64d31b0c61531ea5d80cb01220d82810c47708ea4082a62c60d2987199c3c15475a8ea0ff2a60c4730bd552fe02b8134a97b16d413054578386515aa5dc0930586032aa5cc10d0ddd52de32c866ea96b016c01954b384320a5c14246c3854a0b6c3618284a9630a9410c8293050952be0eb810702a552b60ec835705860e42353c35726b9120e04e84830d4e0692a55c28306b552a607380a6a94f4d8437e54a586e60bbc1ad54a3857a0e6aa4fd49f07755286256932aa8ef0d94a3b549fa8021612a4ec4fb09c5526e3af8594a9330d4432054978c4618ea09bc101031904ce09b801902655256161839887e703a426a43e987d200741f954938dce0bf2a48c2e906c1523e3af8592a91b021c0458836936706140db479b8f3626caa45d48309c5522610283b4a90f061429c54858ae6136431954838e7252063c28632935b07cc2b949a78a0a18ca4c3c6130a6d25e63198963a7d20e8a4a4c20303fa032a497c4f90c6520de16a829c8f3720dc4c389790aa224bc29d85370c26193c32581d9059620dc4c3879b010a0234043808b0bf2032c2ed906f01d2448c2c0492f925e252441b89870aa2258c4c7c5d90c95258e04680870c3e258c4d684ff0c661df438e848107ca263a47ec5d10c5d23461b283a2906f269c41b892f10fb0234043947e906f263c39286d3010e022c41b829f053a08bc11b82d511a221f447e834b268d1a968e986a4a8ff12ec23f547d8c8e0d72a3dc089010e51e60f781a2a8ef07941da51d38efe18ca8c0c2c306ae4f8a353c7210d4d449e032870f277e4e5c9e08009049d448e04780e5019507160e281c3230107160e291230396474a0e2c1c9038a07348935181838e07148c053ff8cf61c229fcc3c1085a1db61ff868da7f201da068c1d501e64ffa01fc03f00c60344a3b876d0d1a19e2a3bc19f013d0dae154839f0d0e1bd41b55475a7f201d2a39c1d7020e063298ac533262951c608682e9031951be08081cf03520632050c0d5008611ec0504191831a06440878536a8db19b403b546b83a60842a34c1dd0299505ea2286008b1f163ca0b5467805e040c08284170b5716ac2d8861c8d8b086c15682890d8a4f5418b8712a8cb0af4172469f81fa1a7aa31c6270c9550760e98208879f0f3c1e6861ca7374e6c12746f38de65072a23c6110c750946a238250a8c30b9c186545f889e020aa2ec5790421516e0ef81528df31be41d054598bf2192aa2bc0fd02e9514e1cb945307314e460359390a8ab07841c8545385de0d82a28c3770195500615e81e128014cf60f0933ca89f04c409b8103061951361de83fca7db00dc0cd93eca87f12b4a1f544b8952105a99ec2cb267951262548414a88f4eec20154458b0e16faa21d3d303ed5106254840ea87f1924a1a467f852a19faa1ec49d081d50ee17e86df0df60e82a1cc3c307d550de01883ec8d5b1c1435647278e0a1c9aa1ac2cb0c0150ce0958241006550aea158390a8630f0c20b542f83ba0542a16c67100ed50ae165864aa853127420b542783ba4e7a9e5c2a527960a12a12c64905960e62a11c02d02120c3c12254218ce201eaa0fc67100e51e2e07480a68d830a54152808b0f160014360467f813e19fc142540781160a4c10c86c0a8070f241e3861ca7e7071c38253b986364ede37486dca7631d642b5539d854e4e56069804105321e2a9a5c0ff02991a6e20c852c867719b434d817486670ccc30a833a9983094c3c6d3bb07fd1b0615286c08f17021c9d84789810e33023c0c06527291976046865c8ef30a9c9f9465780ce195a3bac491276d1db60de94068ed701bca014149837a052233ac1bd0ce91da615693b88ec310f49a5407780c201da039c06100e501e6030807880eb018403a424d80ca0932050c087014105d6044817482f302240bc440180ce10021ffc06707fd027e043809e87fb019c1fe440580ce1012201c067080505de044817684a30194128425380ca094a0a3c063028d119e046846688fb12ec23e428981160a22234c08d08d11d063c087408ddb1e04376475b8f021d8238ec78d0e391b2e3c686ca8d471e34351465b8ef2196a35ac7790d691a2e3bc868a8e0b1e249ce46558f121952381c7050e051b9e38286e68da71c1436946ab8e0a1aaa34cc7050d311d663ad87588e871d6c3a147398eb61ce2391c75b0e451c463ad87108d531d6c35447638eea1da2390c7750e411d3e3ba87628def1bdc3b6472f8dee1d3a359c6f70e5d1ac63b586b08cb31e2c32c46618f161aca009c6610025197e32f80128cb7196c00946598cb2004a32ac65500254fb606b806127d9)) (q (ReplayFast.packedGroup 6 0x567a96ad59f06a25694277807b2b52057cacf834900de02fc036926701821ebc18b92d52b5754fc1cc55a980de01ac03490111f2613bc80255a7817e02c403481f304223eb2ad2c96f0c3e568e03d8638ab3f01ecacf806b00de01b496492b922ee4974277863d0c422584ad0c5a3259d567e06180bf2b3d566e06180bf00d6566cad0815f2b3e45daad0c0c3017e4b24acfc63d2b3b187c2b1559b818602fc034863d0c3e158c7f255999fc605747c25595ab1256547b4806b00d2565e0aa8f84ab2b01acac480691f455626ac4815b02c24282ac4d0c302ae44baa8dcf8f02aa3dc293bc15b2415468e06180b109ad07a603580691f263eb40aa8f7480f707a405f807b0186158c03592772346525ca8e88a72a3625828d1c07b017e030c2b180b100d6562426a91a2ab1301ec05f80c30ac607a40348021002a5624aca8347069a22cc09a81411eea24d40918862ab2b02fc0618563016201a4010801504223eb40aa95811ee9562605f80b1004200540ab815b06a208448669581869e04d2986c0bf016201b40358069004200547e1915902ae056c92e90dd23de04d41a68210a4ef030c060806f00da1674300930124ea499c2cf9276a6034c3497f85a126014c362d185a526193dae03792b883d31f8c03dc0bf0162187cab6834f270e08440f4807b0f9a1ed40f787a10042005409a87b10f921d760c281b280f707a403d956d0692187c9c3834f09f201bc0368069004200542b88f6b03e621ccac081352aea56543ae81232b123dd432485c0ab0301b403580691efe05044ac4f6b8c3e55b49c381e900f60d3c0368069004200544268f6b11f604d4aba95812b2b01bc0348021002a04d4aba81232b273dbc2d18f769ed755b41a7861f270e21341a481e90ae201ec037806d00d2008400a85c1026a55d40918f751eca19243aec06b00d2008400a81352aea048c7af83171ed515c645081f3112507a603d80bf0162187cab6938704220d241a784f900d23eb40f4806900de3ea47d7806d1f3e168c0358f7b0f5e1f5c18b85c10c923e9203dd56d0c3e4e1c1a784f900da01a403d875d0f9a1ed42b887a88ebb13e4ab6834f0c3e4e1c1a4807b03d307a43ae55918dbe0bfa3aec06d00d2217449e88e70ae315c43a9875d0dbe1c0c17e83a92b1708bcab7c2cd04f507a60108015026a02fc058821103d255ae0918ed883d3218c43988450ae20466ab5935e80f7562c01080152ada0d3c09a861f270e0d2427c806f00da55d403d95890be6170203dc0d700be56443e687910f6a1ebc3d487c500f607a4336856b0ea61d5436f87330dda1d0417f82fd09c213cc01c8119077a0fec32a956f0e095646037806d00d6056c0b0909b2b1f428c2d190acab1b245c3dc81f311bd562e20c8526a14f056c0b090a6ab1326143eb88fb10f6251c0f981230ae20bfc9b08754ab0f25640f988eaab0b0504ac1d12b2276168c89a558182463d92abfc379076d5516aa19544aafb1b94abdc7590ae155e645e884902461ec2abbc06d00d60e1c177833caaeb1efc49e81f311cd4d9627a936509c155ce037806b00d245c47ef815b240955c6036806b05ce0ce2ab7c367063555b630f863aaad71cf43a8556980da01ac1bf8332aacf1c349b2935e8e1b048ca4e40078ce61c3421383fd000e01d2ab2c657049d558e0868103036550b615a824e8e571314a16872aaac301240718082aabf161c2f5555d8bea556e2c385b8a7ef0b1c9fb55598c4e1932aabc5330ddd19fe152867e87a70f4c30e55558a6a4c9aaa9c05907e155460858152aa9f07ccaa6c9630c69552e27187350df955264a48580aa8f551caa489cf02462c52aa4c11b024a29aaaa3ca05159a047462255458f421efc09287a8aa87550c3f581230ff5550e08e811b10b94ed603593b4942f285c2e38a14aa83523c3be5371813a4dc2a9fc61f0c7154f6312864aa853117ca148462aa770f8ca9cc4e50e7654de3738300aa6b189c1bf864eaa671744a99874f0b2954ce3718300a977074ca5d552d87c6523aa49c1b5036601440535371834e4dc427354058032501278ec05501553c463ad87709df7524c3b348918dbe0c0234fd52d11ae234c3d9889129ea3c741b2869f0c621744467469f812602443bd86e91e223bac77d831b055a086c0e1869e9e3b23743d994f50176024c014953104c23c447858eeb0d8a3c72a98c6250be619329cdd39b00ed54be946908d052a4a6aa96c7b32a5718ec30f88dcaa531cc439e84f4aa4f02f405d809501261844310861f2a21549608e94feaa470d94326506b853241aaa90c11309c5547e04a80910a7540dea8f903d08ea40daa8fc47708f2462a9f6c1bb27d95476310863aaa3705048bb5519846e0c02a8bc3e50b25545639c84e0aa270f9427055118c0217aaa87d0c32166066c80f550d8a32048ca83550b828220aaa84c1252a0f0bfca82c6e72a071e1c31948c98ba24c7a462c11b05fd1ece1a887b311ad2186047809110c11ece1a587b3109623243fa811b05fe1b9439c88c129fe2312464c84b0f6642c410288c926421df436f82ff02462302a80c237263d413e04a80910aa214ea822c093208a413c0cd819d217d413e822808f012640740cc904e90c308140da47ff8ffe21843d681250f85218608e811b10c11ffe3d287ef02461ffa80bd097202e) (ReplayFast.packedGroup 6 0x1b5e33086d6a2170a6436a5005a00e10747ff4693a0063fec20f9012849f4f541274657a7060bfa2e0c5c1083201bc0348025002a195c3498575200a4054804c41f07de3ff2349c6570d26442c20c9009083601a48868ffea013195c349910b00d2403a7add00908f23d6a887c18505de0d72885c41900d2009400a8425083e0fbc7fc46938cae10640378069004a0054800869308620fbc7fa50538c4e55da349c65700d201bc80346578b82195c92e910b084210e421983d700de1a4c2ba92fe8d2701bc0358021002a414c97b91930aee04d4098921b0616065c06b815b037a1a4c927510b8b82497432b910f0aea10640378025002a442c1f7930d2559442e32b85c124ba443c2ba8577222e442c8c5518d887e4b928c5c0d7083201bc0358021002a04d4098830b032e44348c58427230e4634925518b81ae01ac8c5924d231b06f43495117883201bc012801507de484c2139214a21f10640128015221e445c21383ef25d215ec90b511780de009400a83ef25c5443e885806f00d6008400a80d7221e4ae48cb81bd026a04c418581970d264942887c419085a4bbc886c025002a0fba349d4430d25442e20c8025002a0fbc037806b2216109c97191870aee55d2885d10b25d2462c2bb815b2429442e2ba857b231a056c90b45c1a4e2170234dcfe7083e3f722e0c69b2216109c21685c0a217497403d89890832030c058806f00d22564284901309ae4d4a7b8cf710c693dbe21c92fc8d37497488584b100f626240378069127a145434d8f6ea217497403d8989083224f428a85250832561a7b7d003122f245c21e843f25f9245e97a844125f1195e03780690cae3dbc48b910b087e44427b8c77d0e6613a248bc65700d201bc7b7910f0832030c05891110882245c88646578832030c0588657084e10b42159119222e446c48bc57509ad195e0348f750832195c03d89172b49195e034806b1ebe3dc47b195a70cae3dcaad3c15d09de1f127b8c5770af23dcc2118f708caf15d432b8f70ab4b14947b9525d8ace4972ad0c41f1ff154a618594bea4bb497420c91a3244601ec03492712a5240322e0c419018602c421585c0ab0f030c058806f2b4949769118419018602c403795a12b0e110492e95a589a24bd2ac3c41900f654a4ac355a1885610b4911841900f6030c058852f0b83134498245bd8b8218442de559f817e02c4108558da2de056c90151b5a36a509621c8421257546d6954842d2561414e95a84212559412682491b5033a414a824c19f03324122911d425087e10f491184192b0f01ec037852d25f955d60ad9212aad7550431a55298a36140c4b55425a4464dde034806f1d794d961d68210a4e3106492ec07b0a49488e03d8069084a109c211869b202544f69f386348e171c2c23351318782119a808c77d0dbe0bf27d2c2370b353dae05f80b10422565232bc06f00d23ddc2128f6e8ae30d24a4b407b8cae497489881410ae2055c0ad80bf1ed602c4108901109f201ec258806f00d2008400a852708ba0f5c89e8fa52b3e226a89ec021002a567c45051318ae2497432b815702b6509480884f900f612c403780691222256422e893507ae3e962b6937709d1195e2b89425017e3dac058925d0422404427c807b096201bc03486572b1a058422e957507ae561ca9484e48caf036c06180bf00de01b40359139227644d489585630912168c32b876d1f4a093a3b6c011000a1db27d2c2b5056644f432491308ae315c403580691d6d15c6a1280bf1ed602c492e8211202213e403d84b100de01b40348571062a050448888eb12b2561c22e95a71f5e3e7c7d483d72446168c18b936524e23e922b8c0bf1ed602c492e821100d2008400a85711f5a488c31d834f0692211444d81352ad515c605f8f6b016249741088021002a15c4acfd2d5026a0d24aca5425817e3dac058925d042201eca1292230c765684acf95872b4605041a48570ab4701bc03580691f2a10947c555a180de01ac21f84272332056c90f559f80de01a47d784251f51497603d959f24ba4beeab687e2a4bb404431b8f6b09f201ec25880c3017e02c4037806d00d2008400a87cd04221ed43dc845d0f7e0f5c270873b0e661c0c37387530ada07bc3d0834f0f5204d43f182fd045e09ec16683a106ca193c3d8875d0abd3dae1a892fb0c76188491187d71ed601b4ad0925cab2b01ac0349594a61b109c21992a8a5f701ec258806f00d2566c97d845d07ae0d4480884f90c7618849118f6b261a56849b2c8a7128e25840a09364ab37188c1a3863aa5f74bec1a8959aa84b01bc034942525fe10fc802559b80f601a431d92231ed65096213842520294bee44c959d00d64e1c1a8922322ed4046a12807b2b36568c03780692022109c97d55a3a44618e2acfc7cd09821f6aacdc07b09624b64a1280bf016201ac3dc959b06a20d24108958d113244dcacec1411221509603d84b1122e4b66037806908c14b5631183432ae11afe77d859485bb1afc16e407b80f6488cad15271a84a170248bd271122e256428e8910922f141c2858916a4e31f343dc85030f89488e06180bf2b3901eeacf835100f601b496a927100d646a4ad295a92b3e030405f80b10422488c0ad83490f5e0c5cad592d8a5ab01ecad292d52b5a56a403580bf0162084489c81670f9a13ec3df55ad86a2))) (q (q (ReplayFast.packedGroup 6 0x21c04585d90bb617ec2fc928f20de47043c580e902fa005406548878fda159c25d887d0e3e1c943bf86d31086221c325888d8bb60234043808b0bb217e494783f320dd221e043808b110320fc14e829f05aa08dc47c46a989061fb4354882f10fa1c94369881b10860de4328864f0bb6217e30a835a9087021c045884310ee268240dc0870116233443b881a8f470b341db46a98906217c2be857f01e608143d186a890ef08dc14f47a3890604cc054886d024604943d1486d811a021c045901d0bc2409242fc7ed0d52217c39a48658eb61f4e33493168e6b023404387d3123612e41ef847f0e3e1cd49ac895c8fa713e4291899b0fa62574a41875a90bf13e43f6808d010e0f94240871f0e6a1382354c7ed01120234043808b104a251411b829f0da21aa4391847f096216040f2820503461ff2417c7ed011a021c045882f130608dc14f86d10e4612041f2893e90b31544416483f8c4a187c3cd883f0b9618c242ac77f0c61213e10285809027204c4c148218a46246c1f2890e8fdb1fb449548138aa225ca3f6c8210116021c11b829f0d9b1b349b082fc8f570bbc19a475b824653fa241c85909062154440887707c2023404384b908fe1c7c3ad87578ba6164a241c85928c621dc4409481011a021c23f871f0e421dfc3ab881305aa213c24188750f5613e4a4c88870a0a21923d5c88129020b342b981e507760d443d54483811a021ca31847f0e3e1dfc43b8881090613e429187ab91fa221a241d481110221dca31881305aa213c436808910be0f94446857f040a1eac3f6811d0905518e43b8881011a021c42c84bb10ea53bc3909462a9df1e0ca4088810c1212c4436888d0afa13e4291862f110d22362a8888ca903021c045881329020a72a73c621270d520642c8877011a021c368872328c712041f2885ea8870de4326542d86fe5562a0fc6190b7d4f0e30794c30c694e0e06c92fea6ef186c19c535385d20d72986c0e901514bfe3b695649a4317442e58d20a36f13fc27b518ba31653bc8db52f78fc21f0c27f87c6a49f2a6452f83e514dd3a962e985cd0bae3a926ebc4270d61245e48b93528ec3245c80787612025245e92789169ba317142e985d11bad373e6e88dcf1b994aa60879556a4d3085c159824ca4a7162c019524d86c20e6a911c39728c60e4290cc21d04c1463604480fd03864e8a8c3c5010a0e143471b5117a22e24f42828934a22f144427f89589ffb171c7c7d5410c6119ce2d2942c80e7445c039414380d644ea039c06b00d2050c03995a31f1d01ce039814300d6109c21691a4828701cc0a18421084e10b497b911725d5050e97b924d028601cc7fe81550ce540560d580a48ce7106403486730962461c90c841f1f4d3ff6926807308323ff48c6852c9ffb4bdc926807300d219cc3e2857509e23ff420f9014a43301a480791871f5d46d639987530ae544c68988784a31b4bfc03d518b833e066482651318eb215ca881c7590e014246247913080e74bdc0394f038532085c15393951e060e7433e86b527aa539c12682fb062a0d4a781c299013d01ce039937700de10647b791870d611e4616a83a88d63440c219843925f101ce039806f1e0501ce03986b126ee10fc3c8814301ae00e48c690908d63159c358509180de01ac8cc40738f22445c9bb814300d601bc8c981bd01ae00e420c918b00e6159c2934791a22e050c058806f002a065c0cf8791014a42423c8c143032e4ddc21f819f00de1e44849518d837a01ca3a1c4f30e8652027b6c1bd01ae01ca357d41f0d5d1e46058801501491ac62b492228d37022c10d86588a97152c34441f780de01a433981f71fe919ce1ec8fff0836403a0fbd0010862401a0a1c14325ee01bc03481f70b831a6c7ef41f782864bdc037806903ee3fd4803806900de10c488b900083ef4bdc0a180690b823db420f81f68b83493420c8021002a04d4268c34f0a550f6621295a083ef050c0348ec2828701bc036921909a210e40a1926880e7056ca2180728287134421c921903ee0f640a1821700de00540119253061609121ecc06f222107de97b91b48287134401e84390866486492685c1083201bc035805f004200548cc92f90396468c8c38567243e035c0ad879100e619bc33986610d6207dc0cb812f05f60c2c1a087c524a61ebc0a1823f07b219628c3c57b2345134690c92f700de1344881d18d25bd134620c80c30162134403792f724324aa4926910300d6461c01080150af6484c0ad930d270656043ef53838bae1f6a986d2f7243201bc97251b580de46d297fc4f10f89486621684270842170497b924d0832030c058806b25d6463c26884f10af648640ad87c4a5ef106488652ef9ebe10b485652e982b6431a397c68108cd152e397854aa5c74b8c7ef843725514b8e215841d1fb9494633484e0a49b445c8c5524b885210d47fa4f6f9ede4b8422092e49edf10dc7b75215884210b421592eca31701bc034918b0ec2492c90a9000a49710a4215900ea317462c9269214a31701bc0349353202517068c5924b0b824942938c21b0f01497615694b2a4a3445c927c42b249b10b42139304a49717048c5806f222e245a90dc2ad2785485e4db82d5120148560378916a31717040378069222e4d4c803806f00d24d4c809806f00d24d4c211900ea22f106406180b109a5) (ReplayFast.packedGroup 6 0x1172affd5ed06ba074c0d955fd86ba0d7c04995f2abf727bc2838bb6abf30244049835eabef147c282851b149942c605780b9042242c2afad5f50a1a14846d755f594a2142453b55f385ea0bdc01955f18122023c0db5423a846578aaf7c3790769485e90b883cabdb06cc0db80e5042157ae16a83a0abd30b1432655e78abe12b432655e58192157a2f2c35b0bca1872af1c3790c9d578625d84b71b81577e10083b6abbb16fc2dd95db8956103aaecc2832b79575e0899506abab099c2de46e18dc20bf2ae9c3650ca15746177838706b9573e09282feab9b17b430655cb8b96195a23fc4bb013a11fa765c09d1d9556ee04e95baab531b7c39f488d911a56a2ae4c2d5046e50eaae3c1a9031d57160f7856cab8707b40d0502b828240aa2c5c6290b161872ae0c05101ce0292adfc1f327cd56f61b2835e92e707bc4b94429887610d421492dea7cf4f9c31955bb8d56069298dd31b0c5d56e604e94788ccb199431855b785de0d8aa8ad5150ec956d609184e2ab670f94a4747ab84be1eaaad8cb65177205044f855af89f21182ad6c11d141956ae30a86190b7156a61bc885ea91b52343b255a783120e2ca058538ab4b079446855a38e9e1e0c31955a18c520ce2ac3c4ff0a2a36baac0c0c5041155de11b9011a02218ca8d8d1b10eb555d639d869902d555960f781eb1405555e30f864aaa9f08dc77d8598aa6f148c31c553380a602aaa82c23705f90f4e1e883d29df308dc1f28ef906051ad635a823ca9df0f949f454e385de0dcc1ae47ab8c521eaaa6dc11329155366a9b8766a97b171c31754a7893615f2a46c73909d1520611782fca8cf13740c58538a8c74944319543387ca4fbaa11c61526a94fde2e38630a7df04949f4c2ff1df33be43725363870e4d86313864e90bf217c32753158b7a18aa954c1ef03d62a324e1c9c30c5d4a3ea82830091f323e45775215818e0e628edc345066547660398922a3ab01cc49048df80e6237a8e2c2c303b20e5a8e0d103075146ee01686eea36b044c17f507983ca0e8a838d3ef0c6541be2e88630a0db00bc00e8134a0d305f40da504b870e412a831c2110369412e313865289cf139c80ec7390ec93dbe31285c29e27172c317488d86f2223277ec5d10c193be639c84e69da3098413e4dd7a9b23da26eac1250246275a42cc51310b1270e448877c922f4cec30e4761922e1d824d0c125024627224cdc2ff294e0ea24c1c6ab034d2606070872692e70ea44aed3e90c612556a6d8fe292a3520c274494d818a084226cc4d90c6925161f19358927f13ec09281ef236a527249dd1b1293924ae27f950892371444a84490f839e032a486c07310a524263be862e91f307b452048ef80e6243246dc1ef034122fe0f989c2911b179c3284887824a07bc8654881889616f243bc61f0c9d21b6287851109f636da42cc50f09f62932421d1b109d120fe2828a648d7f171435f472b81b61caa41cc51f2a9d20be1219432905b03fca11400781b6001a33fc0d30cfd208625594668d83034c360481d8962375a34dc0650d350f6621683d8903748547b741c7838e05e2409c5c71ba91ff615e94e2850b0abc142477580ce1dd23f6c1d102991f9e0ee93f68e4717142ca46d1859252f2241c2e906b512060ed92a88583076c98a42238582088a0d1c1a3132e120c3f68087011a022c41c8237053e1b44391848107ca25323e0c05304891cd62d292fe8e4b061429d471f830a14e430d83608d574d8c17f46a9897615aa0d1c4830fda0234043808b034620b44b9893b046e0f9414f87250901068e24181a30e3e1aa40468087011614d439a8f131da21aac054883f01ca039c1ab83b68e4b1b4c39247358fda061440e883f10fa20ba355c4830fda068c3548087011a120443e882f08fe12c425c81330d56161410380a910da551c1f287fd02361f02355c73510421ff44a288250f82254411b811b2a651aa63f686a910361aac417808d010e1f9c240881313420f944aa48138aa221dc40947e78e4a1b4c421948d10b11aae43e87250d561b4ca3d948d0fcd206e3548881291a1c7c4168185103522063f6808d010e1b44391887d090220bc38f881d12e621de1f2893a903b15440c288da8e3f0224046808b1dfa178477c46a98fda2074368872310fa23bc41785511211068e24186a90346221c38f883f8e4a1b4c40d471f8fda0234043887d090211fc41784b10afa1cd445f41a38fda0224046808711021c7c240847f096212e42c0857d03ca13e439a88210ffa254435281a28e3f0234045871f0e4a1dfc369881d1086523441f864b0bb2176c789481d810e022c40e887711f122063f68087011620bc25d887d0e3e1c943bf86d310862234440864a910f221c47ec1850a7214ec30d88cd8bc20d82443c887105e23344c0473587ca1cd2466c089011a021c04588cd0962160447e85d90bb641bc0d591c091fb233425885810406021c045864b0ca21854308838905ca243c1b088fd20f2181c834490f811202341ab85e123b6181c8e248cd8112023404388cd0c9654f432886150c22189c3cd8389121e0d5c2f09311209646ec8ec91db0b4a1e2c07491d5002a524c24e94ba921f1e6c043808b0bd60d8499388fd20e241e4836849b0b4a5304831803104c123f62f581ab0b02126c3c5801d298123360428089011a)) (q (ReplayFast.packedGroup 6 0xcf2781c6292ae11e36037806d0b791a461eb84b108b919ce88b836b929e13ec4c44149819e3c0a007c1bf06d500160028011091e10b434683fc800f16943c686728007056c00384270d220524007800328e94d5e02c93570261215630f864b059621da37bc04b010517c634486f70be117fe31285ff0c991dc642a877087d701641f5574981e64f6aba3c2d52c8e3e92ba2c2072e715d0e2e5974192c618c21d2c2d507495cfe08d9506ae7b0eccb9dc2bf29bd5ce61c1838101955cde2a88580a73b43ec7f1815722e9491694c924521164e7492d522f8122023c91757358122025429e469390361a4a194c3290c395cce3098615022158360488093017202eca29960cabbb18a412f95dc81c7038c05354f9819e53e2b98c16102aa3e0ab97c6190c220cdab96c0b90ac55cae27f8db8ae5316cc30e5727840a06e2b92d27f14655c8e31485beae433dcc545571f81de09fab8ec0b512995c6e0e786eeae33016409a571783a606c2b84c033030257f2afdd247211a0a5c9465597abf62f0a93fd5891f46565c7b452798122024c1b0506ba4f241ac91451bba3760a4291dd28b25320a54845522f815e02e4831507b812a5c22839c1e106b9417682e927f20f60a5c91d505da0ba0a4c14c9072a0bb417414a922eae2b04ac0c181b6adcf060cb7357138ac614ea15cc2b905215c46922908b05324a62b87c1d702995c36174830eae1707643775709878a00ca28dc51b19c61454680451b8a22146ab83c0c905213dceb8290cb1ee6056c85457059f563e440b091369f5705540ab8faa87a30f442395469867251a419a5287a50a3f1c2109286ae07185c29e56a581665a9233ad22520264a7c8d5867524e505ee0bd81b303a20442b80c17f0a711976152865cabeb57dcafa451b8a363372b7fc3392dfb042c30e56fb884a10fc7ef56f9825600cab7bc2eb05da00cab79c2f12de55bd602a878aade70bcc01956dd830614f2b6cd6dd2db15bc630d833490b34a9494c839f2411140e42c8502addf18ac30e56ed82fe14f2081c103020a1872b75c0b7018e0842b74c2f30669143e25b850eadcf137429c4d93898257846c9450f87be143c973545186ea5142b71d6e72dc6145c27e8a80adcf3894539850b1b555b66b6c8d5eadbb5b7427f96dd0a3228eab66d6cd2dcb13fc28c8a74adc736e42808a56adc312a423056df8a1a29bab6ecd550a1a28e2b66ca670a1a38626d4cda92d9a145c2808db6adb7392455285011ce55b666b68501148d5b5e28a852114c95b5601396ac93cb5b5427f851913c95b565cf850d13c5232611b88c8ada75b4c28a84ff17115b4e5cf8509170d5b46b68851509fe36b2b68ce190a123682b67c4fd0a2e27fa6d4ce2314e2142c6d456cd94aa13f453f56cb97562edc28089eead9334e464a814114695b1e2e385d118f55b160c2853cad8707f40d49494ad8302d40598398ad7f0b1c13b56bd845e09dab5dc57d0b0a15544a4467f8786104a021c0430cfd5ae613f94cf04f13abe2e48eaead6f05048ba56b5857a0e62b59d57717a95ac6b49830cad5f0f5c7fe56ad802e04d4af855cd846e5414a1d86e306ca199cae6553b824654eab38d67105415aae1a683b4acf71724b3d56a98a82213ab53c6212a6d5a9605b8564ad470e2c0be835cad43148ca9f55e9871257a41ad569f8a1a396ab4ec1411dd5494e2c49252ad3706141ae56998a1a2a52a5ec5410ca14c762e3931d29795a5e2828511173d5a560f98141225d5a4e120824300655a46314825f0b1210242df568f87325a3616582c70b795a2e2e89610ad130c44b43c11329e753cc31a56858a8217b43294a778a3213fc53b4d9987ca0f8c6cc55a985fe56a427a568386ca4dcab23c7670ebe1c0c3b783a12c8e1832b40c73329fd59fe43b966b0abd59f609182feacf7539c7435679846e1afa388c7110ec959de27d9512aceb0b54b0a56738df61e42b38c6d30ecd1dde3bb860eacdf0b5498986ff8dfe0e82ae6d5cd26dd59b636f8694acd74dbc2568876acd30b9413d5667894a157ab32c03109bd225e0328321112d57fe0c295fe976305045d85663869e55b2b30c27108b9597e1e78416acbb06cc0da965b80a204d2b2cc1231085140e2818d9f0a0e292ab20d6411b5e14045285657ac1214f2b2ac6130c7555d60a0949d03e655d237fc6670dfd594ea7480f501920b92b28c5ed0a82555ab27c10b029d593608c856aac9703cc1089649818e1352b23c5ed06ca4dba8e9d1d30ee2182ab22c0b32929590e0f9856cac8313f428b8a768a07140c28e8a64ac7f0d3c31d563d8a4e1902b1dc02d026958e609a9612ac6f12ec25b8d40ac6b15041b28876ac67584cb18c055036d58be293953eac5b048c76a562b8c2a18eaa4ac361292a0d72b14c2d50c19589e09191b0ac4b0ae41ad562387be4d62b10c1132c25587e3c187630b51587625885410ad5586e17183b6ac3316fc133845eac2f1504327561583e60ea29add35b0c65584e0d981b701ca029aa1bc01b286d584616a8664ac1f01cc3dc560d8122007cafe5587abe60d6a436d58710da57dc53891871c45561eb0795872c19583e70d8e370a12368ab06cdc909fa3982b05c14d066558262528562ac0301a403780b101865802b03d603140614346285605876a09bc1db56038a3e14144ff560189aa) (q (ReplayFast.packedGroup 6 0x43340ad90aa913f055c0b09138868f22cc1a383491ed50d1e1a3806d00d60ce417788d8912301143e6806b00d22234448889f114e1f8c283939c914f18f44b5489f80d601a444f87c50a3e4e7244fc06b00d214149ce87e291232234445896f0f9a02fc058806b00d21f8c2838f7304220d444de86330efa1ccc3868952911b008400a813490ff186c1ae436ba59213bc95c40458f9a01141b5861f0fc6141c4b7436b808a445c022836b12d5188e28387de80f31854309818528fa521a022c04500f225ac30f896e80f301e4022887f0f9a02fc058806b0c4626f431388af0fbe08441a996948c6f01bc03592b709e245d2311c079008a21fc31187cd0c3e22cc05f80b100d608443f181f3028244bc31b913690ff240430f8906808b01e402287b5109a18b4483862706a6575c7b54045808a1f24022888d0f9a21fc31987870e0618b403c806d00d207cc1d482cd06a63dac08996bd251d2236313897e86db14a47b9404586da184c2a080450f9a07cc0f787a1290e1ec2022c36d10fe01e40224705845e09ea378c8b30c4a229a022c7cd0c661e1c38183a307520aa40e686130a821df435186f10f0a1d64039806900be15cc24580e10e0a19b48089507008a01dcacf8eb88de351ec378487f86da15043e686130c661e143ac886b1092521c3f581ef0ae6215c25d887e90f74dd43f5479f81f213d2338d17724ee3f921b6c62d00f20db433883530f3e3dac3e2479f86da1e56089950710c519c6313896e86db01e405880bf04221f34061806f00da01ac034836d0c52189c4d889070ac6222c3cf87e303e601cc89c91ef243a3eb4838813b0b460fe40ab80d90caa270a1b6c36d00f202c405f82110c5a1f3406183530ce2241c2b187e30ce707cc90546718f9a01e431987850eb202c405f82110c2a19c43d487b52b8a1e84a8381132bfe1ec2338c62d0c661dec39e83530c2a008400a9595025e3c9c323935f2d36223a003c497042e001a1b6c079017e1f3431680c30abe0db431383531e4d0db648395bf0fc501e61b6807912fd07de039891080f30db43e681f700f214144b74079818602fc1b6856300f21f340fb861312de1f8c98b87850eb24e14338436d86da07dc33991170c6602fc061855f0f2a1df436f887a903308dc39147958c86184430a86130f2a5b140608023052217aa3cac53526aa1e521b6c1f70ce6445c1b68795903255dc465454daa8a541a1b6c67303ee1f343c989390a2218cc3be873312ae1d6c3e440798ce61f340fb80790a9a0db23c9c613111a14da378c793290e1e522a6c6f10a0a1532378c6330efa1b7c378887baa8a0bfa3a5c7c50d762002378c6270a821bc444f85410de2255c0a087c88de3189c309948711861ec40a0888e86db0db44b746bb8a3e5cfa1b6c8d903ee1f34282897f0a8219cc3099487101e541c08d87e280f3150433987cd03ee184c03c897f06da1f8c28286330f0a1a5c35d811b0ce11aee0b581ed0ce32364a43880e86db25bc03cc7cd03ee01e41b6854d8a3e1f121b6c627113a18944b08541073a18cca7b87830ef60d943b186e90ca20c7c2f6836d0496073424a854d06de1bd43a5436d8b4e093e2e3895a80f3189c31286730f9a07dc282854500f2229c31994f70efa1dec36f86e9063e0e7415982fd06de085c12786f080f31f342a281f70a0a19cc1ce806b00d218cc3bd87850dd21cf43ac84f707ee0db418f94f704963adca83836f00721bc4338807900ee058406d857286db1414319877b0e7a13dc3be86df073a461403585a51dee01ac77682fd06da1aec934467390c61f3444581f70a0a18cc3bd86e910f619cc313831f108919ce39e85050ce613da43dc627108a05043d446738c4a21ec2d1889083ef07dc442861f111507de0fb917d0c4e22bc0fac96b0ce6253c0358021002a1f7c09a85290282048c854407581ae07d49e98074a30b01b40358ee89def191477b517d83ee26f28a7c3d70962116a0fbc025002a187c0fb83f12c0107de03780691246468c88681f70d6220741ec914988424baa4c5c3f907f64e8a4c4c59f0b4a456a4acc06f00da01ac8c2914f0b4a45f2463c7bf10e714449f347cd92b221cc3e688c720a6262a4c2c15702aa3eba479c6190c220ce2450cfbb0b4a3f7a3e6c7cd02822282439c87311e62612439d57110e613e44c486330ef61cf4448974b0b4613da32ac03b0caa51b281fc06b00d23e52479c8f30c4a262a479c06d00de5112448c06b1de921ceab8898900de01ac43991950a1a1f32439d74d00e65d2cab8898900d601a43e6850d1f22224489b8f7301ae21cc1a5830b11e6452498b81e7127b00ec3bd80770e7a19b43a384f5092a1522439c06b00d255c44c487cd0a1a5d2cba688912e0a541c439489180d61f3405f80b104220eb4105839d06960ec48bf887322d20acc44890a9024624f2448c19703ca044c0d7816b207e1a549ca8890ae9b01ac775574b80d601b4ab889890f9a14342949156a96f52dc03b557180da01ac01080152ae25d343e6893d2e960d3c43981350246426aba6c5712e9a2282ab8d5710ae22282ab8d5712e9b25640a087ccaae31f34ab88873069e01bc035917922e2168ca8e8984aae30bec4398021002a24f409a81232ae15d2eab6898aaae301ac76a400389e2000aa3ac06f00da01ac31497230c32) (ReplayFast.packedGroup 6 0xcf29cac10300654e0e12f93658be6161c9b25367866a0ce40ee96ff02994d9631285baa5e70de41d94a77874217b4a914a5b951a296c53483e526ca2a4c53b84e10e761b9cb318a0325e60bf29b2ca8d14b629a41f28a910ba255ac53bc4f914ee54fc5495355ab46166a981c5f30b714bce11b89e8a5e3014405552c9845e4c7a95cc5f3285949de53b8a68a4db14b4982526b895a5cea839c5f32aad1b5e0ed9072847b018403180671f15086606c82a5043200ec14982db0dae08f2934c361060e0bdc09a5263873e0aa49ca40e38ba22cc2024c04901c546ce029878aa15b4d9c2704199a36642b40cc521d8202041429c520b868251828dac093058a5d228d9c19f033146a67378aa10a0239128d1c2b304a5465630996f0a30b168c1598cc0a2fb4eec90d5177a6ba5c341224735892e1cd289cc29708f221aa89bc0cf00ed449e24e8414a2370d1412f8278a22f5ce432750cd87c2164a865c57d01e615fa85dc3450771408e811926b25e216949815023a046498c2cf926ca047168c2d092f291834334811484b918204944255029a05242ec0cd90caa19b431c0cd90b6833341440cc9046a15b06748d947718ee2183a419c99d108208dc4444807900e20cc14b9044a1570c2c1dd50a9ab32059c0ad91749faf3f5c0b3815b22d13f5e7c1815d1fad425e163827a845308a41484fe582b642b27d6cf6b21593e4601b8f6c9ed7446c27891108d5f08a49ae41f98d5e07e27b3c0f509a53d861a686409def0f0424783fe9ddb02cc06384d283bf077c0a8407b80f65cc47b34b99a12e056c7b0468f806200bc17c9402828f06f4347814685bf0a9416f4b97809e4ca404184550b092d6eaf681d103652cbe083970e95eb012c09a4a4981d608424ebc151029e02cc00c80828f03128c1e584168017449c1ff800b00221e024e1c9c31afe29240f68af49387270c59781eb1529270e0f981ef13ad24e624c848d0ad523560318065063d232e2a88538918f048cac8488d8a9e529c29b486b911a21ac5cd42dd81b20b7403b489f82462542263c487098d016e02d8244911b2e4c446889f168e2e441a489e116b6048c280814105fe2e7436e861f0dd21cf445a831c913f21ac5cd834f111b55b45ce487b89fe518a435cb970ba22e62426c5d129e1212642489e90a22278a424c51f0a322e8a3e4c9e52d951e5612f86290b0e16ea3bcc37d07711d2e23885368e0b539c1a8959b262209e2339c33f26fd18de19f94608c47016c83d45458b4a168495d43fd854e4e0a1a3c1d3274107a603093b2824f123c1e083fc80f705840ad909e80eb17cc3c64045808a1f3403a87c500f625ac28f806b00d207a4294939c808b02fc0618347024e011403a807b0f9a25ac3e2851f0a8a193c2af864d10c61d2c46181850bb60d7a2a2c96b10c601b403483ab06d71c1480841e98f9a01d43e2807b12d6147c3ca412780ea01ec1a3835320a6230a03dc07510c61f141a380450f9a01ec2a0864f111a24d4091956d024e3b642a081f311d6578c4614075868e1f24a9f8074824f02fc058936480eb07a40398347008a1f34093807523aa1ee498b81410ef653dc39e88b480eb1f3409381e90f920d1c022806f00d201d40a087df0c661e143ac836b0f621184b0e95e286d71f340f481410fbe049c33987c9062a030c05f80b100de08441a987b5241218dc1b581ef0abe541c3d087b102261d720fad25b062e4a92093c5050c4501d61a381e9062a01ac3e4917506a601b48ab80691f2201bc8ca80450f9a46ac03a864f23520d941d5854522d253dc3ce877880eb01bc03487c908c212c40f4831500d645d41a9839d1f2219cc03987cd004200542a0813503ea42a4a7b88490f7e231c0938125037e01d2424cf73262e0794abd87848ce71f240f48315068e01143e6806b0f52141c0a091752a7e221433983528f9307a41a380450a5201ec2a0864f06ca1f24465886b111a212402287cd017e02c4af18211109a1d740f9889f10f5232e3e48141008a01ec2a0864f06ca1f3418e86eb0dbe1ccc386888d12720bfc022807b0a8202fc05895432af2578c108875c8f93011403d85410c9e0c5444687c92bc61ec23e4c7cd0f92030405f80b100de01ac10887b507221d743d0954503de431c2789098916b0d94327854109e919ce98b877b0e7a19ccaf18848914f0d94b0b4893848a09ea448c0d900ed223e06793f88f5f15042b646738a824d7a0f4c3470f9a02fc05881e90a8201ec3d782110a5219cc283888f20a6235428393170f0a1d64b2188b4911f0d4c44981f324111ebe0f4854100f60d1c3e6888f108a1ebc45793170efa1ccc386889a911f0d14ab441e9868e0114447834711221f340f481f31126414c45a41e983d202c405f8211112201bc0348021002a229c2788fa902ae04d486348a7816202fc108806b1dcd227e486850700de01a437d87010e661d6442e84e10d2215ca447d5e32a6a223a448c673068d07a61a381e90ce71ebc82987b083d301ec1a381e9115e414c46a41e991221f3428380450c6607a433995e3111d19ce03d87cd017e02c41a98893042219ca0f4c77d0dbe02fc0589535042246d40f44891908a414c424434791220d1c445c62d0a510d1e4b7888b111a1f8c0358347028258b44a94347911a1f8c0228347137907a603581e9113e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0138017012204bc10487f7023611a65cc90ae86335b5418c446782824eda202c42d0d610c661ff80b9015e082418c43ff817602e404980912b364e1c4af86150c3e493218cc7ff002e009c09783192a7e0ffc40880b9011e009c048902902be059c80b90c30692054a1ffd53f0fc90c6600b8027025e025404780910632067482a842d07fe1eb43dd85230f8e1f0c49d87ce87ff02e4047802701220ffc0a688672b12405c1a48141108d0ffe1ff842d0172023c0138091080a2384291814d11da23a447a9589202e13c4ab383491129101605d808f005207ac80d90c3019e00dc1a493f90b3a168c13090bc8633005c013812f0fde1fd42b887a50172009c049809102a61fcc1b182ff0dba1ba4ade8071012a100c20280d702b60c6485290a325de0ab424792fe880b025404790c7203653e4864440386360c742d192e887ff02e4013959b06a2054cac443638126411485f909d02b61e92197c1eb02364302142c2ef24f1067682488c082ef09b42df400d801a05dc0ce899d050a590c4d74285833a1e9c05d80b9011e024c04887d5249a0e6c0e287dd04da09ac1338841106648a491a829520b507261bc869e838f02ec05c869f0721071630a941e833b02e4057808f004e005c048819d0c3e54fcab68083270e09cc1a7953708ae11545248af503621ffc0e481c5038e24c447289290ff21ef442d860903da266a0e4c08f012206c404a90d5220a16444039024838f023c81081c5811e024c0e2419daa4e18ec31c9387017a02ec05c80af011e009c00b809104e60d3c1368083288a505ca9b845708aa292457a81b10ffe26d404a808f0126408c0ce9021038b435c87290272272441a0bbc57102ed067649685c5126105de4df819d012602440e3400d812602440068177038a071e1c395b6838b00340cec57111ad05de0e4800d801a1ae40bb85a3132225942d188a901720254013809302a606743ec81411f023e3424783c122fa0ffa0cec5d3135105de01380b9017600a4130817702a63dfa0bbc0bb0052098404a8fbf0782123c0488f9701fa070c0bc86a10e3611a204cc0bd017602540499510801b02ec05c809301221f5400680990c2a18a492640998faa51140ce81c50132003435c80bb0172005c0148177065a5a3c0e3839a82ef02ec05c809302ed07262b889be838f1f74a738833048a25b42788fb682ef02440bb419d8faa003405d80b9012a024c048853d0c26185c30d85bf02ef097c92640998b3a1ae404a808f0056005c0bb819d1e9a3e3404c83c1091e107c23c870b07fd07163ea88a4833b00343ea80bd01720254013809102a6159419797032e4505de0bb800d0172009c0a98095012218a4193832f2e46185c29f863b12f905de2ce86b9012a00ac00b8f931f1a12541e0817708ce1c549df83ff0832107c1f78f8882ef02547c6808f1e9a00ac00b847901330fc47c4400d8faa1ae40338095011e021404980911eae22b4a7a890b039207140ce8f791e9a3e047c98f8d092a0f0423482af0e321c5c38d86c9274e1a240e381770132003414241c9914a02f405c85630c420254015801701260244b53863907de14f42ba861b07b20d8c45c419d915a5474a7a890b0b3a023c0138093012207247ae8f9b1f9a0abc2018709278e1a74a5994571f6e065c0ce933f1ee9100e04a900b0782123c015801707fe106480441c98392167404a802b002e024c24a84f11ea63f2c1578f87080a100c1de841907de3fda7c3c09501263f2c0478f59092a019c0428709277e4f1c9e094b301a63ed41378fd49ea716747d9490b8b3a02547f6890b1f0e3ecc7f8490b812a3fb40478f530c4200ac00b8fc92d4e18e41f7857507b23fac23c890a9f9302f4b964fb389e253b2456c621069222b27abc7d5137d25a631488ac92bf57e434f48ad84be16fc30c8334902f024c048835f0f651f76049809129211dd63ba93f5038d1f56312858726051ae63ea86b91fbe1f7440b86252ab619243d348178fba205cb9a88a5817a02e42b24817817602e404980910c26185c30d955b0b7e22943248816914b0244049836311ad205e192924c8fbb024404a962c8f4f024400f802b002e57f446b46b98c4218ec0498fc9069e1ae413482650fba3f4c7d982930f4d1ae62ce80931f92005c0148fbd24361ae49e38817048a3eca40bc0931f92023c92e8f568fbb02e4013834902a63e2c0498fc904d209947e98fb30526542c40b47d5ac2e59acb0e80b9004e1f54b0e80b9004e17141a481530fba22b47c5814112d11f561a487d502a6257c45281411f1559ae4ce96438b8a26e2b16c53b12f95876a93863aac2f26bc05c80270ae222a43ec81531f1605044b255a3806200bc17c4117822e0bfa508d5a3189527ce07594ce938b27cc50881251389575e2e38a9eab7f5b1c63985cb18e9568e1f28c3aab3f085c17e55999df6166aac8c51913fd55ee102857eaaf300ac20b5571952e550e2e58a989c6738cc28f8a6caa47282c11b8a9a951f144428c8a8ea94f2c6c0918ad2a8fb38fc72485c51c8938ee2e585d11c7551b671e85c71c8551862888b18a7a72cec2e28b3ea777146453c433d8c520cf29d9d53524d650b29d1d25f22f20c5c95345e583aa073ca11435986f259ac43b93a326dd0b061ac82c10bc94e8eb9e95eea7430e1c17795d1165e) (ReplayFast.packedGroup 6 0x49ac326418d831a064c0ed85369b273fe423b8ff6983f40dc8c443ef80b241b41f74b99812e1eec8a0829922b92c5e04b829520d52b5600d802d02612b3e1639454955702d4ac04a8f984e307c1f28c20942f04b409592528e171c2c50b811d024a281a50bca6d0236311a4e8c0e5015126fe07594ba9373189432749b5a856193a346c4210d1926be0da8051036526a602b8053036d1a363468126933704040c7499185da053a4c0c11b02d659b417f497d879e104a4b6c63b060a18724b2c9c3041a4822494cd932bc237e2409c8131d4a24a42ea85cf1d4524a675289291d5124de0c2875d126353940da492d8aa65c02494cea51d5d166e2cd85d52635242eb388594866f12ec305410786e6538c0838345066d240e31b80570ce523d61738637067e4f941d948f1845e53c2476c8ed023a048c56848ed9632046c62448e997a62f0c25d8b9a919f461c46785190a3e386a472ca8f1c65238604a84a529b9237646e8295052e48dc23d923891bb237414c927b08f649f246ed22b08f648b2428c85120fe4184149907691a7018c03390a2919f461c73091870a26388a460d17321f2055c7f0483f907e2a4c53884fb14fd22e60ed966682cb4e7445c90a102ca3e1245cc15f02b23da241fd2770a2220fa458c7e10866400a004c2ad00111ef685487bc915b49cc18b91aa915313fca894895a90e2254b6248a58c4a398c74c88a518e25a64abb8bc4914b189474c8e391cc6185475088a529960f9470148a58ba25a641179688912b1b5cb04459b8baa166a449c1e10ac522260e791bb2e1a0404ae348838596538243cd121033640d2433c04b28bd21464289283052e48fa428c299052a48ca423c1d92e2d210615f82e49027373c4098dd11bb520ee02a907a8007035c001483185d20c4240fc5050a223552056c0f5103d000600080ac849b0c5c126482b8b5e16dc30e45ad8b5a5ca2413c48d056e4f0240fc2bf27b5205600e808284a3106ca264011862e168c21684f1230a004412848118a625302406c4ab082d201e07893909007181c4c047f982125bf23fbc0b7082d1fcea0194b48fdf036c03b47e581c218242644009811649c2000c00100124e6a3e3c6070f8d1f863f08ffb084e4b9a3f0c41b084240323ecc30d26fe015c09847cf8a32147c71841998332543a3e5d0d321c60a4c87647c781c24f2a3e1d21905011ef69048fa302be44ba0b3c15f02ca059c84c47bb8f760a5c14990328f7740b414a91428f6f357c579812518351ece42495968f4f285c50d47a58dee29ca397c72f0f4a2ac40918aaa8f4b046c08e8b488e5f278c4e0812513b11c6eac68fdc8e33408488347178e2e444c23c90268e2f11ec23a9024898f11d4263872f0e51131e23a84c68e2b06249a9470b93a22c5c0918ace8def3754ad68ad48d7304340c646b181de1bda350c1f3238215b2344c11b13351976027808288d3109c20d8ffe88cf10c497a440385ca09fa157c25f04fd0a1625d8572833b13fc2714005800a1f741574005833a001444185d110f106760ce8005050a0bec00b8027026a023c04881b10ffe541a142c0050c5a0a1497b419d833a00144bd85d112e90abe00288cf0ba2234a0cec0b9015e025401380170122067410481310a7a186c93c82af0f660c3a1ffc0bb01720e6c4af42af817202bc0ce8209055e0cbe1d68816855f02bc0ce80b90416024404a853b004e1ffca08904f002e04c415780048633097c04c42af8fca43ec142c50d0a3224da0cec02b002e0674102904f2c1a23720cec091012a14f430d86130172009c0a680af0422007cb5687dd0d3e0cfc1bf8336800b0014157401f817a02e404a80912e25001600280bd0056105ca73801f033a007c18c80b9015e084400b8027026a023c04881b10ffe023c04881b11dae3b1476c819b0fe9007e00f87dd063202e4057808f004e005c0488211026a06c440a881f106220ac413886b0fd220ec25d893e803f0c6405c80af001a084404780910fba005c0138135036202ec05c801f015e0254015809305ca0a141b095fd0c360e64324853f10de23c440187cb12f60b541974363852e0a548684319800a02f401582af081e5a9c20b42af855e00342f989be855f001405e9578800b00143ee88d7033b0d3ca9540858fba1a7a006c0950126557a002c00d055e024c00280851206529446b4085873a001400682af00e202ec05789b905ca02144d785c51339021600b802904be224a002c00d055e2224458806100e202e404a808f010a009c00b87e102a60ffc406812f02360bfc36e86e908ce257c0ce83ad0632428487a901f21ee03f4002419d86ca025404780912b120d8c0ce9045202e100c1d590550386056c32e90c088cf005c013812f0172054c0578353041249fa1ffc00d055e1e9c44488b10fc20d94af8811305fe119c4b6431980c202540478085012244848e69047239604e4002c1410782033c01b842d000a52da157c3ff063215c434496d50172009c0a980bb015e023c00b8091025e082415783990c3e0d8c3d2819d085a1eeca9b87cf0ffe07bc857436380e20d8c23442af802e009c09780b902a60aba1b1c15702c24472157c7ff012a023c042809106c6406485c90b5216e42bc0678037055e06fc216848f03d11a2605c80270ae2054c18c83ff00e25b543db88510172)) (q (ReplayFast.packedGroup 6 0x74c0348173041608241b187cb10220a541bd93b501965cd430b83190fc120461ba80cb298e186cb9a47cb88de438a1b1c3811196413c3098f9a852b05cc07581d3003e082ca178209075e0e7487693d90736032415182c305960b1c35b85dd0bd611c41b186130c36204418787cb009a27cc1228215266616ecb2f8a4d1d8a439c87780d3052a1b0a526d547214a1c2c2e3930124e91f2e87e872f0f9641d4940829924611f2e3e5907d0526417a3e5c295052e48f237bc0d3280d0d8e35b817301d614e4a088579149a013c02683131a120d8c37b87cb22722ee455d8b6529fa27c21b1cb610f76018c86f83631005437e47689d3024a28225b0c9ed156e2d84a7e8bb48f97437c874860721c90d8e762905d0f960d8c21790e4949b1adc041949907e209e422c841721920c3c12282151a12441c8899121223a146427f8a79149a29f22eec6170bba14f2876d3d901d6074c034804b041608241d788dd2e6a14f429c88cb267a11bc2a088e1282215e4a2882c706f603ac104949903ca4ea42f0811322263424883911d0f921464876511da59a48ec965860317a9441e5a18ccf155253f473b50ed950213fc4ea8a6115360f949b848dd89ba04c200fc0eb03a601a40b990ed220e007c04a847101960b1c46e85392dce185c30d86632c2600cc57a882f045923760b990ed00d203ac00f85dd2239200e76280890f760d8c46e81c321ca437c874848d100544e61b18ec4a23b05cc03480eb21da007c883809503a6032c88e8a490702158a89bd3070c0a4a72759ceb31d6a17147565121a536423406a928ca23b05cc876806901d6441c00f80950cc614c40e980cb058e1ff423882050aa24474890832904f144861c995f329290ca6b798328a23b198cb098069105e58ec12247c7979e2f4c2e28bc881ab035414a93cb0f8e18249685113a58e42249449259252e4b142d0910b852a1da200fd10703a614ec29e86170bd60b2c4418649003e0814a295107817a11bc29d853d267a185c2f550ed80d2024c4df846f21c614f430d84dd09b6198cb09803315ea087c70796eaa1c7153c29d50d78c9a49ac32744d781ea135a86ad5f51b92141c52a4193aa6a0dfc19f8192a1a70d049bf50d187ca5234a8b451dabea29fc6db851d1cc1432630a86190b75430e2589736a17f172486650b98c4e154432750b78dbe229a85ac4bb0c1d42be2a095c4914f1d4c37d81f326f2229c2b64f5f83a626d20aec15d1ebd1e9637b87a5163a046c62650a990264b2a4e3d0a9138e27d2854c11b023a2fda7dad0cb041215fa355c1250d563ed2852d0a5294e047408d8c4aa14b29c44ea8125141542768678985227541fe83f91f90c0a488283fc6090c0647fa83bcc69159a07bc60a49c7a0ee2b7c09189c6a0ef049408d8a22a0d707bcba05061952229140f789d2a0b72ccc63a8e3d2a123aa20c6c18d0a7941562eb8e809f27161c7c94ff181e63fc2083c2f3020d0936159824c839307244af4469884a11a2825c1d528b93e8e07a8fa2937f01a44df425189120942824c0f51081411e01b9136868f0af41a343f389360fca6d4c02b1b51075e22b86b0832b075c0ca50458ba659ea44bc063112d0376031918c801f0374007482d803220b27d5c1591f5536a600b960c8a17142c6d450318ab6569a2c5c2f10b1540a63e1827ea02b039480a48b98a6a22e2813c44d0d614096017814e9983034c88548b1856a33023f0c61326ed10ae45887e10856108c20e8ff8916322c48128437085e4002812d2df087a3fd2458c8b125c1408e308861912f91a2e2e384ff0d1540861f285112ad5407e00d824300fe482c7a9827a8e230b4c2f7860c88871c44221501bacee171480e95169fab047476c4873868a3d323cfc2e304020eea345cfd509c104a62948462808f144431988730efa1dec3c287330e7a1d640ce84e109ea1e7c2b58047037a055409480df0d16506280cc46328621182363c1d50d8d405e0f985130ad925167ea8944a017527ca44500987120d7a801d4c50c613fde12f91da8d6b0474a79467d8d6a19f27f8c4a111053fb628696b68e8b13dc0b786990e893fae1f295131fab40742c947d3823a1f4c0ce4fd3859209fa2d3c5c90b4d3f361f2811d26e122c645892f49f971544aab4fc9a196134c2be4fb79ea64c441ad4fb5824a06827d9d20f22f6056c7f44fa38942135a660c4970b4a3302329c53b0a6e064430986172bc6412c32994ad0bd53e6e7cb80cb0ab6445a7cbc55928b13e4e2f982230bd5368e0c29612949b17142e985d114f62934b538a7e9733389428c8a808a17142c28496d68a17142c28685191b3d142e52584ff1499140e28196411b4629a42858e1a850f022c14347bb97321eec8184f8d81e208427c3d5a3079d3e060a0831e9ef305044c04f75851e08b27aed4d90e453d5e8f3914d02b63eea7a9c2c704c123d61bf88f49e9b064c3274ed786f2064caf14ea3846e526a6eac06300c205ba17cc22705f137467518dd11baa06d432481e105965a940c2839b068a3a92757c5d30ba2377a6cccd991b4e0f846f44ea585c60eea751c1b500de01b432481e1059612b4a1f94170c5238ce2b28185073537e628689109bab0b2c0f08649036a12b41cb81850ac9374699e80910369373e08d812315d517f631285550bfa192a0c9c3b50766) (ReplayFast.packedGroup 6 0x1ac30585a31dd11e5e4a784ef0f6a1bc43ef81f30f9a25ac0f284f90f2e1cc439e84f50f4315042c0479792d653fc3ef46f189a213bc27c86f10f9a148c3ef894f12d61e5c457814122411e5e27786f10f9a1e5c2bb840309a2148c4b5894f0fbe13e4037806d004200541a08135110a1e8434a816b0fe2436c27890dc8fe301bc76f85a31ed51e86399875a8f2f134427786f10f9a148c4b587df080601bc0368021002a1e5c4578341026a42f486385a3219d1e5e037806d00d6561209dc4d109de100c09d879703ee202a3cbc13b0f42200403a8809017e02c4104840300de01b4035880f2a8a1e5c1a095850fe1203e09d88010f424c5c3be873329fe1fea3cbc7a100d601a40b081551d6d04ee01080150262134403a84ef09f21bc43e6852302761f7c3eb87c50f7e18cc3be8733033a55143d88655906208bc9f087d08277134427780bf0162082437887cd0a461ed403a806f00da01ac0f5880f128e253c49a95830f6a4c5c3c2869700ea251c3cb8021002a04c405f80b1041213bc27c840300e601bc0368069028204ec44d834110ba551494790751ec642f486383f90ca9203e3da81eb017e02c41048021002a04c47ea46f189de100c2b38045069e14a2348c1f31dcd1346277869109a2100a348c075080601cc48e869106a601cc37888b68363029c0d846f180e6414c4914691921a583c0398021002a15c444c88ef026a59f409186dd0dd25674037806b2b1e0c7a03ac06f00da01d434888eb23a91a46201807509de45240fbc34f11fd01d603a84ef12b613e40fb806d00de16f42f689670ba218d43be87830ebe199c348407580ea1bc2348c06f00d217442c986910c151bc627786f106ca51d48ae84f912a622cc46c87e3028218cc3bd873d0efa1ccc81d84f5101e1504a43897e8de313bc27c86330ef61ba43f186f126e622ca378c06d00de16f406180c10c52505a277c4ef106a01d447b89bd018201bc03685bd0186505c4dd86f122821f8a378c62900d61f8c378896f028246ac2e8899e906b13bc4d888e7106a07942bf855112ed20d6a9f89ab0f6a26943eb8961262e1e1c38187911069239e034806f00e6247423080c301621352008c495002113be48c953f133e2464a9f87e3123254fc060859d0186180448f953f00da01ac473892109de456c2d291ae89df13bc4b7492180de01b40358069200e057c8cd491f8b8a26ea48cc919018202c403580690fbe247c17292171fad247e03480c1016201b4b348999107a01a403780731242117c1eb87b5045e16643b387030f2226da0acc06b00d2059c7bd81591ec524660398df9123237e448f85cb0c621e0c333806f00d2118425887d10c1617b4473850d12b5247e039806f00d21f6c48f845f07ae252c28c94629bf337e4b578073123e01bc034845e9bf34fdc3be875f00da01a4391822f2ade4fdc3c186670b8e01cc77e914f0bda583c6fc88e6a30b14149f3498d8b9626328bec5d10b8a26aa8aec6170c2601bc03685be874f440c1d3514f8b9601bc0348ffd229e1dc28a4c0751379450e2ed865083eb07d48ba51418a1a25ba89cc2e92d3544860b596810d29447628c850d1269444e18b8978a20f18cc334819c920f14ac3de490180d601a438d48ff8a46011247dd56d23b123de037806d11d71884a2247b58f6a100e06080b100da01a420148e780de01b4a6648e386ca01b403593a28f6b1ed447f48df8a0a4d6a3dac90711be1ed4480861f069e54dc02247b58f6a23ec471806f00da01a42de85ed11ee4c7cac5900291c7174447b47b591d6238c28687b491c7172c318877d0e66239c471951311ed43be2e28592a1db186c5c490e9851e0d82873c0592c613b5e1bc95f91dad2076b9c8f4c88d311a4807914925f111a640e8469200d43968728cdb097633a2872c4b7098233da83ec50519bd41d60f8907101b205c282fc10f2c2540ee08e819ca06f00bc01090d3105e482a001d2cf2576125495d920d258a45e40018fe69fe3180c30492a0921f02444874e058c960e6a233c41f08cd379e97692fd08364c121e8c531094a0f421cbc0b90fba0e5a41fc8cf107d371e20495aa9b2f44ec8c1839f22d512466cb91910922465a6cbc495091e467a60fc61d1713137426d803296cb161c30e4b61a06e307c81d847b2339003e046800e96b303c41d782e4968b489c90f85a523e12b1e2c281d50af92aee327857f1fe215f2526c0b3016a1544911865091e3350457f81ef1b8d234e27f96de84a3062c088c4dd0221028612893ff0141204604493f28d7307641aa86b88e6b365c6f383e31c0918f6067873485470de41ad429580c601948ad40d580d2012c9ca401f83a603ac00f820b02e60a542a0801f21da4f6407581d300d21f2c29d8539137e025423886130c2e186c26e87fd0196220c15182c7061e08240a6839d0c7a15ec31d80d49007050456346c19712277c5ac8b451ef22ab206ad33509f21adc034852b0832113c2e186c10e5e3b1403f80d48d831adc3609547214a1c2c2e388f110a11b0635b80691d8a234c401804d01ab00cc10a911321c20354875463d8d6e15f431e93250b8620445268ec521fe383404e90e10d8243aa526d547214a1c2c2e392d10a8a497a408c72f0f9243ea3f0c5512a790d8eb86937f07250c662c684710bd50a5600f93d901d6))) (q (q (ReplayFast.packedGroup 6 0x17c319877d0e6653fc0ab807780de01a475c8ebd0aee13c4760403789de13e409086330efa1b7c49a80372cfa218a02fc121111613ba01bc00b0002048427784f908061ed41a091131139002e090862d09de14a4000812100ea13bc05f806f00da002c9e88575006e056c8f4807723dd00de037806d00d23ef47e28fc309e2093c4b0400b806e07943d0806900da000401b815b09de3f043da81f103ca002c09d8567018602c40128fc300be3efc23985352925017e036806f00d23ef4039805f098a1ca4340909080bf02c40368069002a11dc0538f4e806f13bc000800b0276159c090840300e61ed4036802100be01dc0448157006e47b485e80db2a52477c01d87ef0cda19dc38386b3099204548f58127027e023208ac0c1016201b42ec91f305ca181c8f2408d811a3bdc0f485cb05a617bc8014037832e01b42bb90dd035206bc8df9067038600da044c06d00d23e7c2bb8fc280ef13bc000800b0ace048403a84f900e6072c2788961126a18cc3be873300ee044c0918863118620c411793e112b501de2a38749277e5134272405f832e01bc03680691f7a47a40ab857721b6499c0d481af039646e4832803781fa0cec823400b80de01b4034800b006e12242458fbd24ce056c2bb91e8806f01bc03680691f8249940ad849523da15dc937400b817e01bc03693d10aea002c0ad91e9092a47ba005c06f00da01a47e184951f79000627787b500de01b4035800122a600dc0f987cd0016125424491590aea4552005c06d00d601a40008f7f080601cc3da803703e2008427784d103e6058484d9529227e00ec03b86770d6619b4383812109f2002c319877d0e66017c8aa84c90b96456a02fc06f00da01ac8a9845122b645442e5944d29fe252a01bc12109de13e43da800b0c661e1c38187850d2e1e0c333806d00d601a40008f7f00de454c09d819700e602fc058805f002a44ac0b5821127a215dc01c856722aa45643f780db091219b433786770cf61acc26485cb0f22027c388902f1022405488f400b80da01ac03480011efe01bc8a9807509de13e403980bf00be1e6c01b800b22561df43c293d10e661a5c8aa816b128e036c2448039022a1db4a5b83bd09c100de03a806d00d601a40008f7f00de454c3da812109de13e42018073004207cc0f881e702c2426ca948961227e24f43194001824201d427784f9006e00044b089470c661dec39e91b7092a13d2005c121125e13ba000c0370016000403a87b5024213bc27c807312c2251c319877b0e7a46dc1fe907080031ed409084ef09f201cc0f881e703ee0002005c037024201d427784f900de01ac0348f8b01122584319877b0e7a13d424a800a8113048427784f902de1a64a81400b80d601a40378f8b006e01cc3da80c1016207c40f3800b054e0b947c1403780de01ac03480371f16168c7ca403789de1ed40a181f303ce07c4201812109f218cc3c1866700de01ac0108161006e022401d8149214654a48a341498b460fec0a48828811313bc09084f90f6a18cc3c186670276065c03980770cde19ec330823f049202240588015014d0926124809e847f0484201806f00d6008400a85c70b46428c09a82fb2a52451c10b823e849301bc0358eef029316941fd962912cd0226037806b059d00de2778403024213e43da86330f0e1c0c316813b032e01cc037806b011200dc124824b02920b3e81c85a320810526043814903d20acc1d0424b80de01ac8a385a3229509262018073006e01dc337867b0276065c3da806b004254a4762826f010e027c84f82cf03d100de201806b004200ec01b8ec52a5240b2044c4ef024213e4319877d0e661d7c04485a3049200ec01e859709de13e42728942849313bc09084f90c661dec39e807300ee19b43a3824903d21e642a484f4849313bc09084f90f6a07de31987870e060acc15383a0811304ec2018073018202c4037806b0042428ca9481ad228e449401d808903d20a9c17291648287048427784f90f6a18cc3c387030f0a1a5c3c186670276065c03980bf016201bc035805f002a05ac0b78039028644d410893d10aee159c8c9919701b6122c3f7866d0cde19dc33d86b30992172c3c8809f0e2240e440890152249050e27784d1017e01bc0348025002a168c0a193d107e21172090c40309de01d4268879703ee1f7c3da80bf016201bc03680690de2253c0918121022a22141a088af0496092410883db02ae3ea47cf85a313090f6e037806d00d6560a124c4ef09a2100c03a879703ee1f7c378894f024622141a088af00da01ac4b581411dd2100c277807509a21e5c0fb87df129e1bc40918885068222bc4b581410ace1ed4090811504961e7427c8073017e01bc035805f04920fe489a874509ee4f442bb873f2326465c39980db09161caca5b83db09c10fe620184ef00ea13443cb81f70fbe253c3788123110a0d04457824902821ed4090811504961e7403980bf00d6017c1fc85a30cb219bc81f87ef22764f448d2424b8f3a01bc036806b00d2017c0b0815503e2079c7c58f7f0492092c4c5896a83ef134427781f708051e5e0fb89aa8de31344277840303ee1bc4201806f00da01a401080150fbe25ac3cb815b028222bc1a081352b263d923cbc94f09de1f7c4b584f900da01ac3cb84b1136e53fc39b87310cce1cf427b898900da) (ReplayFast.packedGroup 6 0x321c1c180a119c2287c0f68add2dce054c778814119bd030e0a08ee6814333b40358cd1014203069c48cea8143338467480c119ca174466f80c3024e028409041278c2614dc29c8f49268651cc79c84f11de904866748ce50ba218bc3c186670ec62134117806b19a233b466f80c30c96193c2f685f31dfa339c16685a91e0e091c1d682788187338467685410aa2338c282913c81833384676806b19a233942e880c10c5e13e428d85512af503066728cdb0efa1d7ca8b8cdc80d701ac67580c119d233945b385d112ba1e42060c1e519c201ac6758ced19d233945b385d105aa1dc425890e52e6e338a05fc5510afd02c630980a58bb214da050ccdf09fe3372035ccdd143e01ac0508ce280d72d9c6708ced0aa2337c674887706ca01ac5f982d507421bf43769373190e0d0cab640a199ca159c66d90e5099e0fa403bc3e51e6101ce091851300df42dc17f406d8c1633a2035ca1f19be589c66e4069a6f615ca02fc5f32a790116b8d81b8806f29442a88a56804b13c40504023800204b4b7c40218ff2053200acd931ea90006000802306a2009400a8023006e23fcb31896e802b008c0008025002a23fca4c40158002008c06080bf0042005496a80452d560eec02f9595026201a44bf8937073501a6ab6802280bf4bec01140458046017c02296630fc5017e01192d52cc622ca022c0230282598c01180012a3a030c06089b1027626ec300899f075e17144718958806f008ca4c8000804b23ec011c02500be58040118015004200041a58135006e02c40e1402380be01bc036806b00d2029422e845f004645c48a691790b4601143c6806f00d645c4036914d22f2168c0348f85006e000429482050aea44bc2ed85d90ce2124406b915f03820022022c1211355008e037805f00d201cc052845f09f2117425884190186030403680451fce3f747ef8fbb0b460ef40118127116201dc78186011fd1008e034806d1f7601bc7ef805f083200dc0cb802302820c5c09c813d08023f6c384870f0d3a4e5c90d8fc70d4e05d47cc404580be01a40528001006e01b403580451eae0814b004045814a017c000807300d201bc22e84b108be13e40ad813f024e04e40a08037008a5224b004045808a029402f8419006e00040588023075e2404ab9920d007a0ef42d184010e121a6c8fa86a7292504fe022800100da01ac8ed80771e060ebc4de81212419049e02282cd115e228c45585d12785029602f8045059a01bc03487df0fb604fc22e845f096213e49e14073802a01b40348023048a09f202fd1d5006e011400080c300de01ac0348021002a01cc02f84d70a5e02943de8165075e06a409a9353221a10ac45b40a580be14bc02280c309ae01bc03487b9221a10aa02fd60f006e47540398001040a01ac0348906806f049c0ac805f006e079c414403782b201ac01b80150042049c097805f2b2a01a40b28143118213e405880a52a8a3b140f8809d08f61fac44f87fa83e3249c42b88651249017e0ac812700bd00de0ac8127006e017e02f854d0f5100de0ac8001008a0ec400a8021024e04bc01b41e98a1a5cfa01bc06b00d2079c40088632e7e046c01b41e783ce1fac43287fa83cf4c5c3be87330a1a5cfc81d885c82b300540108127025e02c405287df107a202c442811b1d8a02744994127808a0004037806d00d60d2c0938673061e07140ac87df136e25ac45789992b2a05048be83af11c6460a0acc04500020d2c093831300da01bc18781c5045e5c34339812102b20ebc95388e3263e228a0acd5950f61052615a863c827f1f6c2e887d0824f008400a8130800f0ef40034121824226544c681218b8e17444d2404580da01a413f804500d201b413d822f0fbe04ec442894f02460c0437287390eb625aa022c001068a049c09d8121029213e4022857b0c661dec3748159126a1efc44d813f26e5056600a813b004204d427c8001016205640e1c0a72e4d0566319877d0e665514271414980de01a422f8025804a00541f84143817e02c42bd820a824304ec0a18127000205640908345108a05243be877b0e661cf496c87a90a52000427c885d10c640ec0a087eb2d5213d20b7c34504fd0566093814300da01a496c84f906d5052603780692b5e18ca0a1c127027622143ef806f00d211741eb894f02464fa209fc365076d04ee000806d00d20d2c13f4127a3aa0484039c00100e623bc1a5960f10a62194488412180da01a413f411f827a0734a7b41158a320474868408d87c62512044c09d054101de000833f2ad101d60a095a880bf44743e284ff0f7d00de0b3815d02b1002e17482a28003100c090862d0002002c1a987b120a61f8a005c001006e044c00587b0806f000409084ef09f2522c3df400b80ea00043eb86550241000609d8403018202fc00a805f001607940008957006e0d0403b82e90eba5a6c0c2839924d215442f0853a80ef000446140378042005409a875d118500060008141006e226c45e905312a500de09084ef09f218cc3be87330002002c0aa94fe8017100c27784f9024218cc3c286970efa1b7c00080370282022444d834110ba002c08f817100760c0a005c00b0f6a100c27784f90242017c31987870e06022400080370282226c1a0885d07461df436f959f049a4e9433683a900e6224403b4089800200dc09084ef09f2)) (q (ReplayFast.packedGroup 6 0x3654aa395bb184d070e57f8ac115fa070c35f41e787823bdc24794ea824f079c43681e70a4a092c31285f3024e1932125c8131e8d09262928f46847f00045c4874b006507de41881851352584a0f3c007014201ac2a8903111fa079a0f8c5510c2e184429b85e30275079e2a8852b1f69070e560823715f9062e5ba89df0d8207ac55641758002163a09fc0010aa2413c55d813a824f0284035838702860d4c0ac814300d60e2c1c38365000e049c27c813f2a061c0c37383a303ca05d40c58f270a4a5cdca3381531dd6070c2788f21268650f426d85368387308c57c95cf1b3d062e0ac83652a061c0c1d183a1000e028432485511e5623c430384cf1e4505d6035875d02264e7c17f8eeb17ba308c0a089f8827f04fc0ac412780d60e2c1c380071e4a049c6db817503163c9a0bacddb000e15446e48d9b099e12ec79141279e4a001c0ba8551024d05d6792806b07160e1c0038f2702ea062e27684eb1dd63c84a579551268614fa0bacf2502b20d946da886d00be15fc6d981e52e8505660508143181234e451a96271a6d050e050814302b2598c6a1415986ca02840358387028632546a081591a7e172c318877b0dd25b2418e41598c5a050c03582e907160e1c00380a10c4a17cc2c3813b0c3a34f42678d352aa258dcafb85252d9246820a1c1430c5a01ac1c58389070e001c0ac862500f219143238653268605d4117921910263c3c98f8f391e9616946e6417582b21914035838b000e01e432386532686050c31682e901424d1c18893f102ea57d4296820d099e3bcc7a28f371e0a3d0427885691b5d05d6000806b07160e243ee80070c8a01e4323865308de032c06693430c4a184c0a1862d070e0d94050856711963ed4a5684f92a06204c381866b1e2a3bd4aa68f491e723d2c1d0889701160a940de849909e2152a0acc001028618b403587dd000e05640ba8551027614ac55d417580d60ba4188811302860d94afa95030c661c0c3be83a10e66138c6d382d5170d0566000862d00d61f741748007045e090412180c1183e2e24017818b0b0e0d84465881307da17a42678f43263e3ccc79f84751b29050e000806b0fba0ba4003813f0c3e0d3c18693310482090c0608b890316232c293413f9bb601ac1c38ca506ca36dc5c682d507421bf4376937314a904ee2a8864a82430004b5840c180020904b49858d183d001e6e080a11a7604ec09080a11a7603049b7836507421c043ac8121000e36ec0508d3b0182555c2a081c31b4104866e1813f1e52050c6df8121000e36ec0508d3b122a244c5c58f290c621e1c38187830cce0b54989879102b23c6c26181bf03e609d441394211d85050e09f80a11a764d945c582d504d23c6a09fc13f0286370a09fcb8b2a7e13e406095570a82001c6dd80a1027e34ea060c0a11a7617b42f98dbf1b82079c6e180c106ca05d45c5962905aa1bfa0f3cdc10be636fc2f685cb024103066e085f31b7e03040bac5c51b7904fe52782d50d4103060608dc10bf617b40038dbb014234ec035813f016607540ba8b8b05ca5a8c16a8eff03de2bea0e1d017149d05d60358b8b2c521dbc1748c251d4636f209fc0072cfd03066e085f30bda030443b81211b85001e09f86250c3e370c00385ed0c86191406081211b81001e035813f1716028469d861f1b86189c3128dbf0c2a070c20a81751b82172c16a81210c621dc43c384b10e060ea40f2858506b636f427c93111ffa213479c80071e1d05d609f8b8b014234ec30f8dc30c4a05d46df41c3827e2e2c0508d3b0c3e370c3128dbf0aaa19440bac3651b8205662e59610827f04fc6e1956d1b5a36845279627069e309209fcdc1027e050e2e88dbc827f028469d86310f0e1c0c09085ed0c9a0d941d0813b85aa2e2a090c6310f06199c0508d3b2c522e2a050c00100d60de4afc80a1024215442ab85550276370c09f864d0bda17cc2fd8dc11b7e032c2e59003040e1e8a09fc001014204842aa855700d60de4afc861505460a3406582072c350486090813b1b8636ec05085411b5a1414494935a8277000403583792bf20d441ac4121814201ac2ac813b06a2048209dc00106f257e476b92f32bde1854a6f8139851a0a8a090c1210a5a3d1c093d0d50a39048603583792a624e2440940a180d60de44dc80a100da030643b8dc31b7e172c6e040a180d60de443b80a109620304036884f1b4236b46e18afb09fe53cc08e8a4e818301ac1bc936310ee19444dc94d7284652bc42f931110da14947a28f2d1e1a3cdc77984f1062e328a050c06b06f219442f6887700da370cb6891d31b8101b63c995e280d733b40358cd1018202840f28ce119da04846719737096215442bf84f9024e18bc3c18667027217b4036413999da01ac6688ce10242338c2a880a103ca15fc27c81270c5e1dec3748f4900be339ca9a8c872e6e19447a58cdf224e0d9479c85a509e20c82093c05f19ce172c674412199d233b466d90e5024204ec675813920fa049a09ccced0ca2150409c413b814207940358cd119da21dcb55854117e6337c09d86a90ea61d5436f874109ea4d4450f412199be048409dc507143d04860358cd119da0dfc64381210a82337c66d8ce90d521d543a0935f143d04e666f88df19d5049e2f685f319ce172c78994c3066d04868728567099e33b40358cd106fe) (q (ReplayFast.packedGroup 6 0x64e08385d10efe097c31481931c964e846824193a706320ca868aa6820f064c3f887fd1d560e346c181071a450e360c987fd1d56399c3fc862d102600141c647fd8fe2064c2e587f91d4e1ff40838d208ffb172c3fc8e6503261ff47534811840e0d1417183b88ff34e0c3fc480f86e60ed2405c5850afe154c1ed48098a1a13fc53547f98ff239aa400caef182a07a452047f98fe21fe412f862905ce0d0419a833903ba053407f937e8ff3390427f9547220d1fce226844f0b091fc60c9862d000a1fcc40987f1049a20047338d83071b3a0431385510c9e0d941c687f9153120063f985cb1cca064c3f887fd8c5a204c73f85cb1b02189c00285510c9e0d941c68a970ff31fe498b81e512c51fc63f987f11d551fce9c187f28ff31544b9b864f071e0f6a3f9ce41153a1dfca868c788fd7153c23785368327064c3f58e988fdf0e1c8874111830604423bfc62905ce001481b834104be51a20c9c77f0326348c3f795d11d551fbe0c28e808eff1dfc69093831a4e1dfe0c9877f06e6172c3d587ee8eff064c2e587f327061ff412f82ef153a1fe40f983a30dfa1dfc4d38e6a8ffb4e0c6c347f986ca0d7419ecb2f06791fce3f783871d4d1fbe8878e7e8edf07cc4bc41938fde064c74a85cb1d261fe43b747ab86e60d143d5476f98d22a34b4f8b292e7e2a320c9c76f000a1fcc1a087fd03263aaa3fecb331b0607bc3fdc20d1e011fce3b78c750fe62cca3fcc34102411fce35d8a988edf1dbc2e58b3127062cda3b7c7ef0b9600143f9834102421dbc0c98ea68edf2f1c6c081ef05aa3c0478b876f26591fce2e587f318e61aec54b47f3a70631e435d8a9c82434d1c12182ef000a18a412f8339105a048431183cf2e451fbe3f78d268fe3172c75347ef9a464e0c69047eb9d2a172c9c18e928fc7081c75247df820204c23edc1ed05091f5e28c86b48fa31ba418d477383a61dcc10547cd840a0eda3e2c1250cad1efeb958daa8cc3081443086612af51ee62fa85f701951ed601d8f6c8f632cbc9a947a983de027476447a383d62602160c3790c4e54d4a1682c129491e8608980748f3b0d9441c479983da141c7bc46ff86a219da355c6ab0dfd1e5e31286768f2740c42a88fb48f1b07ac3c8476f816a4cba3b6d32d20511d2e32881d32445009695d908d259e4b148bc802525611d2605b80c704111d1e81a9145052e457a23cc3af0cd911de23c84758e8e11dc23a90828e8f4aac23d9086802b00547ad847508f63d6223cd089257e11e495641c786fe071c28d4745ae161bbc0dbc5570c9d011602281b68e831bbc0da433fabe2032c1fe93fb067d1cae7eb91fa8cdf187c337955681db09f407682788e5316d413d40ed81da020a388d4af16b51c3e15f8fd28e1b4cd4ab081b88e131744b37463d8c7a0ff49fd80ca860702e4062830286b30d441ac418f95aa0c42083c06d0c4e538ca9a81070aae063a383c3792bce578a37fc3790696002c97995ef0e2a0b8c10546f1abf21b06171854a8cd31c3433489a68d67081c06546ab801601b62a8806c80170de49a9800b06964bccaf782e111111a9e07380a88003000487646a18002243a34dc00110391a060008c1e8cf700045c4467780023b5a337c001157519b600090d686530004194435980020d62330c001201519660008f9a8cab00047a646538002238231ec0012a91188e00092528bc7000450b45a980024eb22cbc0011075163e00087f28ad3000431140ad800202b22a6c0011105152e00093fc8a9300049d945478002445a29ac0012369147600095868a370004b9c44ef80025d12276c00124d513ae000970889af000483d44d180025142264c0012ded1316000969289230004af9448f800252ea244c00129bd11ce00094c6880700043fe44018002448a1fec0011291034600080d087f7000441743f980025002065c00101950f6e00093188067000401943c183de1e421dec7dd0aa202821b5c79126260d0e0f290c2867f0004b5d433b930e04ea0c8c1910a750c86000884f015a4f12181c001018e3bb4aa44301a0f25cda126c62704990b4e2a8813f1f92184c44642cf800218942fe9116856b0f94a4787530ede1aa4b288336854314640c5424f8a561612126c00106fe21ca125c555109d07de31388f4832700043138192838700b4b32418bab6624220a1d3271f25049e2c385f30bd501de09294f280d70614b4d835f0bc2186cb624037a992545a003c037000e374c6d58dcb1bba367426783e900ed00de0358127000e36ac6e28db90ace050c6159627006d050e0038dab1b3a374c1f483e5069e3c7a035c0071b5601ac6e288fd160236746e983e9171e0f9404e8ecf13a24c342c04127800e36ac00381272e56377a093c0071bbe050c00381271b55056604e8ed2824f01ac0038ddf1bba049c6e94143985636ac003948b0246295a093ceaf109a53cc117811310610286000818503ee521c09690ec800f049c30f800709f218e2003c127000e02842a8962e80ef12ec03b40a1824e21dc0a1806b0716001c47e936320e6519c0a98159014236cc614962714a505660998c211b3e2bdc6508a4b0236050476a40a1824e555c2ec806b000e049c47e8877028604cc0ac9363014214ec0b9818b07d2070c125824d046e049435595390d7e07ac927424d951e27e408e8edc8497) (ReplayFast.packedGroup 6 0x2d9e94a929308423f425accb5922312d6e1a592ca96b3055c0e849038ce6240c3ef94e2963300bc00e8130962f513c1894b01816a03141054aff8fba0ba4340433592ee0b9c109432785ce18a419a837d05ce18a41934afd84fe11a67a983b287b30f64234477387761dcc1d948af903640122bfc49f0afd109e457842695f7420cac6920327da47224a4c94926164a7c3039304884f3f9c962842725752be6a2494d72aad2bdea1781df0c9d29de53b92ae90f3549408e873b21421a64978887895bb29fc73081ed16452b060a08cc2957712dc7094aad81924f3a547c1e1112603241cd4a8d81e61352109c30d061e015c1094a81a57a49842d192d094ef3f8c21092b694db02dc20a497f92fe0c4a52ad17b22e6181c8b14a53823a29462e290d0949f1884b1f4a4b830a5b14871867b07fa26ba51ac3872171287e313813a942f2f2c755878d1539284e6a583e51ab1277e164864c93af15043a149cf991632346479021191126f625d931293774b244184939880a18942fe95e92062032a307c4bb066e0a14354860f12720aac0e0938e826f51c409b414586d2051418e49b78a2228a24c0c1eb130126c667784bb1a0126864d08dcf147126ae621818b1865269686f88ed14dd13062608dfc933f0f7c27049999556100245fc2bb04c107468d58151282a275c0e891192026058491241b182a252bca0a80b303a206c20bdd565117d04260a78151021205ea4cac5ed0aa2574a4c0caf103e62caa47cc981255223e46bc41c786f2071a050d51f0141101630a8404931b0af45ac47d981e6412a342c0670d09131e10f9176890f121c263468d85ce1f6201ec03d0d19262e1668b1693131a748d4451dabf214724c0caef139e07cc59448bf917e2b2a20dd2b12576106c962497f80b2513a4bbd415029e0bb4187496f92de13fc28c8a2492df288c2868cfc92d7588c728496787aa184c2df44058c361014465496587fa06ca4b1d40307d525860438cc092b7055c8d5439781760e5a3dfc7bf0a121484540495993860834782490d8a5624324abc7870e061e0c33382d514ee58a24a9c83f129f14a47a3438b87161b5c4dc494b9ebe193a0bbc17708b925267f89136928f0814b9381010369251630e810320bd250e69485c71a4524f658c8b2129fe274a49bc285186924d60f2957e926710240e2492f94de067453e49298f222ad23fec0b30ff9249e75585c71d6124960c2949492470d2c792492183c2528a48fc1010269247642e94a89233050427b489b8696226a48acd830b8e3622489ce670b8e39b2487d5d71531226e31285fd1135038e48785cb01c5234e4698e210a3229f2486c625027d20d641a85111219244674a85c71d35243e59c85c7166524362828ca89213041c66285c71991241e092819c9203132c266851b059e155c2ff83da91ff2c540ce8b1e91f738f427f8e66911f4b4c7f792dd2492423c96b803b0b3e223a47bc1071962174465748f58c56040a478c5c71a5923be9a9848302fa0a3406548eb8b8e31e23bac44d2ba903f607e877491cf1184231840907e1238e0c488e30a76186c36b48e3831214f2470c6d72929237e1a99028906b284c28c8cac84a30bdc12847cf8f9e20d209bc137061d22f64618243048222f246cc62d107d230e1868313025a1322460c023062122f601184c9061d20f60ff883c90f321e40b5418f85d6063a45bc40b0abd1ca6394845c91670f946a94727a61a1c9a451c09d114510162a8840491635a942c044058d72193a1ecc40507b23fd42189000915f5bec7f0842d256922ae0ed856291470474762489f8e8a05fc2a889b4913b04cc762489b8caa1a6c2778ea49133142428a8e1c912f03cc350489187be381a446c0c52bc9222e04090189113292402481b8910b02dc172482f907e20ba441c78b036921ce2aa80ca90c72034a25864a90bf040c098485d80a6015c0dc4857876a15fc1fc858490a702d406484d4908b53a49b684d4907b154c2c0481f903e359427f8d58871f1ef454541b78c4e0e3c0db480990124eec70e483b939e297404e89ea8e4f3c7402484628d3b1a7470f850d14d91a7628c84ff14f51a0e10685291e0903ee28f86330f0e1c0c3c287590efa1a8c0f993850ae641c41d1848b01c2073415486d50e4e1a0c04e95b90d3a069c07d8178906b2a342888a6a905f14a47924829a03a1662413d44b08b9207600c80a68ffb07ec0bf9492867307ec1da4327864e0ce23e9cb3717960274705477fa80a1172193c2e7064e053407f830e871b15942c042dd85ba27f42868c3e85bb13fcac8423b973213fc2868a728327064c731851f1501064e2829698824314a44b241078c5a048408385d10b8e39b454f93170efa1ccc72188a91c1905c61ed84628243041c2e881710326315c1a081211a21064e11d81710326041c2e8877f068204843e98d04847705c408385d114120d040908a2e82e3041c2e881710f5634440c981e902e21eac08385d1145d05c60c981070ba205c453e823b0a32388211dc5d12e7e29f20b8c1070ba2234c08381930baa17441c6892b0c6629bc3c28787023607ac34b8703251e41c41d18171047608dc15482dc871b29146ae81230c661df4399838d251d1fe6a9a84ad28591fc63c0845c8eff31243e98a08871b16442724193820e17440c993831681)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa31bc5d108d7172c73f445b82fa0fe2220c085066a03f41fd815f04c60b8c1708271069653544bb8441293220fc96583c90f7a2a2c3fe94a303ea286c50c85d114290f260fd80cb080e117c230845b079202b42f54441810a0cd407e83fb05c60b841a585290c76184c68e8441115e032ca37846b0a7911060fd970103c25aaa07ec33505c609c4042834b02be18dc262882d020a040407e844126a60ebc26884a3081612a429f8e8f0b522a2c5cccfe7241a056c8bc444181fa18dc1a58b992a3a110420b4b99866a03f40428637098a0404082824305c609c40af85291a3a2e643c0944b0a7d2e66205877f89aa239a338c40b0b0e53021fcc37726a503f619a8637048609c40af80fd07e2117a07ec335010a18dc262827102be03f4363960507f21dfa07ec3350696021431b8529098a0404082882d04c60b8c17082710ce24d4c1d7837709a203f4237853e81fb547407e8afb9d1e16a674585c51d0903f600180ad0b5203f45454671866a18dc294815f04e21104a74955308b903f633891d125764b0457d80fd22f1230e2e585d11d4d18de19a8243005e04c219ac34b061a18541758637010a230c0af8081268e0cd432a869b26ba2612234d2cb25864a643048e8e866b0d2c19a827917320c3431b88c305d611a41a5934704f20c4c18686150c320bac31b808501aa057c0408c1f03f60eea5ccc34b066a18dc9a3877294ef21445b9433586960c3430a82eb0c6e0214461815f01024d1c170829114ee057c1a5830d11860c4c30a861905d618dc04280d5066a4d1c170829104d6020431d861b12ee14a441f8b990bd64cac55683b503ea2f74a37853c97bb20fc2948cbf0d8b49cc94891ab0d8a4b6a5ccc781078a11b45c4c4d508b129de4c2869a92ff11c468e433588120cd2461c34b0502057c1a5830d0c6e0214170897f118629dc3b0445b878a16a422d4a778c2a18ec20495ab0a52118425094e892ff0d2c18686150c760d2c31b82e10ec2057c294897f08be118c20594e8930b186430a85f90c9612942f5495ba99e020c02583129247088c2e082c90bd522464488e3c923b0f841f18b90915f22bc5c54317a2e64a8c18b9258915f528cb55481ba6ae0f623b0c30d04fa0bac130471987d22e3238bd34d07751106556934d2d5510fe88c895b202510ee84e81611fc910d63b09439069b0d3421f8441086a10ec7fc46938d26206c92588ae887b10441ec4437899e0fa44c2439b8e2e1c6488242939f723f641498fce869b10fc1a68437085e403a1a6cfff087a4baa190c9f317110c0e0f0830282bf057c53b834d12460c849e2820506262474b93432194ee566c0af812d025629dc49183e9069a52249e282bd10c208141908309295206d40ec81750c7655b4a8e861323020e6c26387e307f611cc23683d486430d34a4493c510c208149a3830d295206d40ec94b929463f2c2a883209247149c4914a778a56248e7b0850b12452616003843f887e26142188433202526168068439260925566ed8d9b09763722023c541008d22b64c28f948ceb4b6c45686748ed717ac165924c8b834f741d94503a9c60dcc5978332898f4d0c5cc432784be0c9a215caa50ba62a6a0c7d3c927bd057e1a5815f031e0c3418986150c32012c42f433584d607120c7c15f069609c44f983ba82bf063c1a5828107d20cd400341498856131c0af9171206a05248bd44c7a1164adc0a492cc8857496c0af914c866b0d2c0c783350486131c28185c10855131e9a1841329ae408c01785eb0262131c1d945c18482063c1a58c090a55140e281818f06960eec2bd8335224e4b8c53b4503866a449c29385030d250cd60c7834b05020fa400385c10486539c285852b0b0e063c1a58335085609fc2db876b10be05923b5c42b0b6a10fc4a4924e8b83539c285852b0696133c3f183e909a612741caca77000d063e1a582e1072a18dc0c7897f061a4d1c18986190572513c00e83c31da2539c295850b17e50f0e9a195db0bd50e561a585c10a56142c85485c10a563094042826305c20b8c1a58bdd078607fc3b580cb0f7216f420683948787142c29584cf269a001c3b0840f078625525eec5c10a563094042834b10ae001c267852b0a160fa44aa45c184c64f24121834b29ce18ec320956d2c7a185418783e9026200bc20985c10af60f646ce84770bb237646ce8bdd0b3f167c2d085a32579167e92b859f24c12f7696292b108f6423252bd1a5231e11ec82045c1a9ce090c1a5863b0c2a0c3c098802f08260404b1e83e90c2255b461282632792090417082e3066a5aac61383610b820f6452b83d91bb2367423b85e715f517061a5963d0c761854187824302620404b558c25010a0b8c170824129ce55b4308802f184e134420983e904c64f2419a839d0942170452b8dd915f73ecc2a28f568b832bec2e094252b192bee2e08afb08722f72613c2b9155a0e6c2699435107a5302612c2630696566c1938c238a56308628590a8983f097406583b308da3e4c5564c09ab36539c57e4bf38d26001a5eec421243e475c9f690928ed7134c776876b094216f25ccd4d70bd5143e9878e131c92143c74f4b5996b2404a3d8d3bd0f612e361ec800697170d341dd4b89a6920c4a21fd2ed25ce10fc7fd4b8780b2217a1cac40f072a4d325bac3e90855033e06780d720a1) (ReplayFast.packedGroup 6 0xc9c45e879f0a52002c1e4c6770caa1a6c9ae85a8864f0cd412180850006057cb31834b064e1854312830f0a5204c401783c9010209c438b851b07650c9e00186ab066a090c120834b02be0214b318655064e4d74294859510be0c3c4c2884511ce40622cac58d0b0e0f261f8942880170f2403c800a87931e7c1e4864526ba165428d43c98f3e0ed41d982e104e253541e445a98bf216562368680835f2f4c0d78aa4894718bc3be949b1a2d116e2fc8e0487ff53cc7144327810209c438b869a82e3230c49341498f7216f200fc23f1a39000e1a5801f00060c4c12186732e1a0c3c0a4808509920bb430d8d1d08e206320a9c7e30766581417081ff0195007e1a580030fc6057c0a98241003e05c40959489278a0814430802306e60df41bd827101960f6c203858108ba153c115970b036905c600f890302a6000c00f830906961f8c3468213004e04040b8837d06f6032c3e58d1c835f384c7248b3f1f9a3aa20c7c4a30bd505c61d982630665007e0a982410006021400f802306964f1417082052912021412187e302be0524a54845b09a206d41ed846d06ae16046e88680803f000c0a980850612090c117834b0fc6057c098810102e209c41d983bb266607940e9801f06c20dd426883db0f9650140c78459081606bc5eb83f9151106bea02823b0b2a3aac98e8eb0831f057c22785770bc2176c257401f82a6090c098802f07e2054c001834b02e209c41dd824302620414080801f0af206ba00fc01f02a6000c1a5817104e20ecc1dd8aad02be090c0988105020200bc20b84590aee06ba00fc0030696054c0b8827107660eec3f18085155a1534120935d02be4ccc13382430262063c2de815f089e16740f28101005e19c400f83270f9225bc55483f99c2e3ab47268fcd16850c9e8e3904d2386442c8de41718696054c0018085061205c40af8243026204041b0828d07f20f6ca0293330fc60d74268845d08160c9a1fdcb9908ee3832193c5df11e905c60a98243048204c4080834b061205c41d983bb26ba074c92682c704fd05c60a98003010a0d2c0af82e102e20c9c17089212c0a15e4b708488864f215c0ff83db0af905c60a98243000604c419394a303c205c2193d6050aee05c690e8d1c82a7000c0af834b1c1e482c9a386150c32052442f807f02a60d2c140415382be383c30c800306964d1c90583ff0c2a052442f807f170e0b840a98171075e202c68e417185c20ffc1da81ff02e1054e1a5920b00064d1c707814902a61ae4a5181e106964d1c707861b035f14e468e41538696482c001934707fe057c70786190c2a052442f807f05c22e1c3f183b50af607fc065815308161d820a9c45d02bd05263f19489278a0814a5181d92925000e0af834b00060c3c30a863b05da0cd433980850486132430d970d048225dc0a48aad151e054c7a99435064e14a441f81af04fe02041fd844d0796252429b8e8e87f70fec29b83c517110feeb859612864f05241a580032e1a19cc556815f066a0c3c0428243099209049ae8153286a186419383cb0bd50c9e1a5815f066a090c00186732e1a0c3c30c8085099209040a4935d155a054ca1a85eb078a1dcc422966082a71024ad581c50bee098c2e041498696000c339897702be0c3c30a863b066a021412184c92e1a05240a941af85c20b8c13880cb02ca1ff454541538a520ecc131827102ca20fc0fa87a72595052630c8615081216fcaae826304ce248c1dc83c5151a1172001c0030696566c41f8529064e2d6c0838eb280070cd40428309048609040a985a9000619ec44a4003866a02141208153004616a42c683fb06123edc1a589770006057c0a494990c762e2c57e853f0c2606a422788cd07a9052631583cf0226106474783bb03ca06a40d783610bb620fc2948149151516a619a80850482054c01183fb00060c24121834b1a3a1ff433d85b728de0ee45c58a8f0c560f4c29b414982923a442d4862f26d61e12340c58d0bd5188e71c8e0314a23a7229fc45504fd0fee042833502a60fec095815f00060c24121834b2a3a188c2048529107e14fc22d82830c2622542b485bd04ce42ac47381e509623a44a4288a48ad316b43dc808104fd14fe19a8243048202140a9812b00060d2c2b4853e8b6f595c29c456987662a3c11f453f82be054c1a5951d066a090c1208309010a04ac1fd85290c46000c14183b3155a4d7429f85690b820314b85876a8a7f10242db845901021352141c409280658620a9c003010a0cd4184824104860d2c098810502021dd4410862b02a61a043b983610bd214fc36390aa82a71dd419a83090006090c098810110423474748813102020c241b08283107e3a3c31b815290430cd4120834b17160ecc3b98afd269a26fc1b04775866a090c098810100060214184834b02be5474294877326a60fe408083610586161c08194050b6e02043ba8473081611622dbc27f0b6e117a3bac0810f721dd22cac45910422522220c9491d1d0a7e74785d11d09054e117862f0efa1d7c36585950fa60a7c5e540fd87ca3922001c085066a0c24120824302be09c417082e304c603f409583fb088205d422d81530196101c001949908be11842c780ad2629000e19a815f080e11b4184834b0a52547431d8613112a0f549a08451095e2bec19a827106120d2c2ed83610352)) (q (ReplayFast.packedGroup 6 0x23bc236c46d095d108e0018423020a500a2b1c0c924290f2e0fa82e900060f2c23385628797293c1e54469a91638ba1e5c12103ea0ba41e580030ac6119c00196c110821f7445e85f5081214a441f876d078a0f1cb6284d508d1158e2ed835a879758f41e54467a86a0b2c90a43cb83ea048417487dd117a14bc43683e9000e133c23383cd0b5642a20fac121000607d41e544e59a123454519850109c9108e22e88530ed640a21f5c6130c220f520fac01d005e00ac01881f50242000c4bf8681052202d406280c9014e0fac2b1823e87d71bbc83141f58242000c0fa83cba45e22f20fac3eb00621b440fa84ab07961024995827f089e19021e5c4ab149e10520fac3eb00621b441e6801d005e04841e584ab03ea1024315870f0ffa4cac1e780a70eea09e20fac3eb00621b441e6801d000612ac003852f10da03b42118049204a0c8485481f5061216aa3bac30900890f2e04a83cb11791c3e29b853d095a22aa272cd271a1220a427243eb87d6000c3ba812110162084527870f08aa1902410d62b288e59541ea861d2a4e22f2405d63d07d51ff605a80b70c011fc630d861907aa026445e47d38b12259a1f5c0030a521dd43f887fd009202043b683d71082202c117883f10420fac3e94821883216740f3cf3d03ce3cda405c83f16e609e4111905c8edb1db422c47fd8006048422f84610e1e5bd4250904909aa10a414080af01e616cc45e9403061206e23f8c529099e33b43f1c3e908391f4e69393551a651db6250876c8e1f1c3c300888520511e9e25694a10c020b2429f4775824202544bf88bc8ee7116420e80068edb1354040845e885f392c4268e40885316f4824827e884710d47b3827e883b10bc214841d25d6108c972446790da10be6f3846725ce1094970441d885e107497c476b81ea0b923b0c47107a91c8e22e83d70e2f38bc4a88e90853f0a7c74844318862001a363c26b2191128e6938d331a121b1c2ea83e31ee10aee15d84a31c7d13a66938d331a1213a439b86671dfa34c2384d46d1c911b1e69985151a111ae607990188b630a0445f827c89470f7c1f18e0885770f841f18dea826f4c3c4aa4121800604dc09082bb05d24d1cb8682430fbe128c1ae86d7268e090cb86813128ce16c49998e908b634d1c121970d0262519c0e98365045e4ccc00185b10b0612c42ef87c92db2234c38488088b635c349a382430b6204c22efce8f109a3a122d8d34709f25c34089822f0b62519c14f45b1a9e216c215dc13702424ccc15d85a9845e349c699823b0b372134698417182e23aca22dcd271a664f8469642bb9466000c09b8b1700fe0c4ca0a8d271a660a0413e82bb265a2e642e88d308243000c2d482430242116c2ef859b09451aae2718a728b375c3406382430b3602cc062800301aa180426a820d13862a9c83f8f068d17493c2748a6e8b3718842c3885e88b71a2c09081370b52090c120800308b60ba4b8684a31f6e1f7c1ae859b0c811a3657d92ca8b37031ca1a80030b360354b868b19082e4e3410684570d1a08344e186ab168a41fc70a8bd516823f3472546ab967a2f447088fcd1c8d1a3647c87d31d911a2e52781208ce7113c0e245df9466116e2d4800302d2116a090c003107e04822e0c1ed03d635f22dbc5c5154916c6a798e408b53000c1899347282a28cc22dc20d138634540618c9287d7349c4788d32864f16340a496ee82a7174472f413780060c9c4ad9561064202cc03e815309461904003813715d2349c699850b2316116a0a9c32712b602cc001807d094603bc05b852b149e18ec30a830f16320fac20a815289470ba4b86842b8fbe52521b1c36308550e5666681411ce50c9e19382e900065c349a38243072a04c40809495018a293c2514395864e0ba4b8693470486000c295813116320fac0809495018e103c28583948b370314251c0d520510c9e251830f064e26440b28a3289472c641f5800716320c9c2518595a87a1a4a251c007064e0d3222dc5d529e63422193c3270a56293c0018aab0ed90c9e1938313061e186c30a861912da14aa193c52b149e5054193800686c7175c2ea8a98869718741e585b1105617aca6a827e864f28cc0fb8b9882a7054c676424b816a09820fbcd2d0b92349a0fac86d0a5e5c341b18a33061e185430d970d24fe256c1388267016a21640fa822924762d5a0b4c82d029d057e0fa88591936166c64f41539a5a349c2e4841a820b188457d8b9881ab031405982e4810b52bca13835c80e31ef4519400b882a5c1c2634003800607dc001815f0696021400587e300e252241c083830a360f6c125407180060d2c042800b0fc6226c35580d504860c9c262824109920c3c22d8611020a04044658113105a08bc0af9663280a054c1c083830c8a191c9ae83db0bd616040f287f10afa01c427c81691512128c31b83c882d316547468e831a0e138c39b873b0e9e1a6439181691cde050466545958946038c31b890928da244c0a0887882a7054c2aa85f90ca1116e32a869b07020e0c2aa845a81ab0c9c001834b010a002c44d83131c1e185430c82eb0caa03541c087608793493c1e4432780060d2c042800b0fc600bc00e8131061e185419343c994fa2a7c537868b15310cd653f8a9314e22a6c5508a6120362a92193c0310791002e042800302be598c1a583350482) (ReplayFast.packedGroup 6 0xc0af826925e24c444098851000e4c441a6881b02420d6c5b9434da622093e81184c682bf002c1a7830b04f64d5c003852b0d260d3424e8f6680830104005834f06c609cc136815f2ac2093c0dc83112be207f410187b92191093e9a486b1049d057e005834f06c609cc206883102bd103602586b101060fa400380b70a562c64207841c86c70fa41b143cb81ea5194b1282e486c7002c1a78007081a0d8c295850b146634cc1e58b58881b002c1a7800706160c1c233852b08761a4c1e6840d10563d9c13d445b95522f5c75a845b1b21119e005834f0642001a22dc2d50e55110612c8f74887714ac2ca436380160d3c0018831064209bc132852b0a161ec4349849d02421d347b983630ce910a6214827a886f161c12c82230b66135c2f54429a09216f21cad095244a4a7c97e9255261606fc1cf82a9092e1e22190c52b0699085e1ca8aa4838b39dc5548141199d0486b60856309a50106005834f0006048440983212ac209d4139826d038a14bc0cb82fb10da495484a929f24e60104a048299042e19f20e2c15f05d220c402580830fbe5912090c00b069e000c190827504e609b421b8429000e5584436852f02420c440e2932307d20c4c1e59255253e425414c8b72824314bc4368197000e0e4cab093490d620fa418983cb02424954912929f24c6425221bc00300160d3c190827504e6057c214c2e91062012c358808301665b04a4a835b0fbe44e4436852f0bb611021e9c43b115a3dda1e5c5d70baa348a1c6c24b00aa0112190c00b069e21b42978436862f266ca4a43138a1e0aec9734295803616c20fbc1f71a12349c1f18d331466349c2c985212635099ea798d3283eb349c2cd8d3282bf001c038cae91a1201c425141218a5e21b496d41058226128a038c11d1465018e1e793452cbd003e0af80448017002c17481210fba22f408281f5266601c4315940307a60f3c001934704823edcb8696c30486099c1ae835b02fa0a341ed835d035a05f4042845d010209c40658485001e4a8c95384751c19003e14a8e0d16c2018c23a92bf062e4a5c0079206852b0a5496093a3241a003c94d4267ad82119c053842283eb002c174970d0242021400181052d861f7445e8567071e099c18981f52d82158c18184d30719099e090800b2e1a04ac9a382430fba05d445e838f00e20ba4001810506ca0d6c1468267062617841f483208697290451c8a45146e294452143218c7640a430982e514da0f52133c071184503b62e985c9153d002e082800b061a0c3c117811301da4ccc133431392b60c8435888b084cf34246938ced07c61392076c12100160c3c03880ed117a026430b97351a3903b6095862b061a090c01580c11a39002e09080710c32026445e801d05d60414076826708e20c4c999800b07d21fc2189c07101da08bc22d42838af6220a076c313024201c430c8099117a0074175861b020a03b42d880811a3a11c429e81a9172e1fcc3f842678612092e17680452c26057e05380b30ddd03b62d880ed0496256a038ca4f024201c43ee88bd02be0e3c74841f5832e0d740d681f482d35b04b4780a720d1057e03887dd024222f411d838f268e02ee11785de80e3293c0908071117a34cc0028d091a4e08ec0c588ba80e31624038830d02d2293c00180bb079a10241a5850b0a560f2a05dc58900560484038830f061a041452780bb04ce09c42df85bd0c26057c29f856882bf001c29583e90d62107205dc071061a000c05d84290446057c00383e90d25057e2c4828308be16cc0af442988521dcc23083e882bf0f1434040bb949e01c4187852b09f2044c18682430482000c05d822302be0c6468e41f59fb648048b68f912101057e01585ad0cf6347205dc27f0b7a10a416685ed03e901c6090800300e222f4af88309000a02ec057808f01260b9453b407185da053c527800300e20c4c0af84090a1614ac5198165079709c419083ca82bf01c408281210626071413395ab059200ac176814f0bea0ff4b924071803a00ac176814f05d60414527812100060c240388409081a142c29580ed14661b4412e83fd07961b1c3de4071ab560714164812100560bb430d8105149e17d41fe815f00e20204311c0cb0a7f24b468e44d5847634ca1e5c39310b228cc9658d331a4e34542e88fed193901c617681c502420414ad582c9005617d41fe814f00e20c24140800305da07140908105149e56ac164802b0bea0ff40af811309f20b342f6904903eb11741eb84e882bf053c003852b14661ef44ad80ef0fc5041609081f50fba22f41c7810502be0e3c3468641107d0e3e0c284db08e214f20afc1050c7e20fc1e5800302be5b042b1946509aa11020afc12103ea0ba4082863f107e000c3ee88bd07964d1cb868085045e0d740d4838f079a102441584cf086e001c138815f12923664448438f8b7a099c1c7410583ea048417483cb2e1a021408993470486090400184f90a52149c5278fb7020a5b042b180a728ca224c13f853f0142113c31181d31491188e2b196c109aa3a3c7458afb15162d142ae86231d3207cc6c346238c4629440f98d528abb37b465a8e250282295a211c681295a06d2082c1f505d204843ee88bd079614a452785272e1a021489c835d03522a2c211844f020a0f3a211d1390aba0ba429385290fba22f4211808108ae))) (q (q (ReplayFast.packedGroup 6 0x156005831105da0bac1a78003025217dc2fa816900aa05dc13d85b508c2061c87381b902fe03cc1fe8210830f0bb41c6417780aa4cb40dc416988be118c368904904f504a600e86150c36161c2dd95ab04d20974111840b0bd619c409490e70b2e11140bf95550c7a20fc82e894917a904a6231805d01d20fcc05dc92d01950216005834f003e01c441882431b46021427c8e91017620c2042c01f1062090c038800300160d3c02087dd1b460ba43d8827311ce46cc04285f7029204a41ae817d07b614d441f97208253211c1cc40858006002c020801f00e21f744188241048609cc47387b104ca16f4042840908161dfcb6084ea80e3002c1a78071025213e46998a331a4e2ba4684832103ea04742c894f2825305a400180710082002c1a785a90e4e1354094826904460d8a094c72709aa167420c817704ea04a422683630bce079a094c129030e1162094c3f51a6628cc5748d09023a04a20bbc27b2092061c231416980e2002c1a785a9008201c40b4800b069e13e4006801f06220bb4ad58dc70992053c223844f00ba27445198d2706420f4c2c881f482d301040068071003e002c1a7872702ee05a46e390c9099209b402e818787ae0c820bbc00b069e16a20b4c01f062101c600182e900e217dc0b4814986b605241cc41698bb601c2082c4090b56043c262407180e213e4005834f003e20c413987dd0f6254cc132822f008216f44408409088e131412893270bbe385c5548015873600540ab8b6080e3000c005834f003e20c413982e904861f743d8807104ca010447384cd010a1ee4082814986b607641b041058006002c1a7801f106209cc12187b100e2010447382650bb6021626588310fba161c2de85bb081213141289733030e530414683da80e314a4038401f80160d3c08283070b0e01040018085003e0204136804908aa115c22781770b7a14a430981691a3a24b4b9a814882d31f74b6190690f71007e0428105025604b4005830700820d3c0cd8259047a05a4133812b025a117429485750506024400f4169808204140cd8259047a0974005808509f20d3c09683070616044c00187dd02420e3c29496c302d20d740be83db0e45066e04284f900160d3c08283070616044c020800304f60b340af819b07ae111c2de85ed09d25a6c38b419b820a002c1a7808500820c1c18581f709f2117420481211a66536c68441218fba04840114085820a002c183830b00820d3c001808507260a7c040827504da0a2c81384530b7a1db4a0a834d0b0e066a145c12d05160fc422483c7078a00ac19396ed1a390a2e1c984590812102ca0a828b069b024c00284d50d890a2e2c38023045a0a2c06585db07ea161c2dd8613069a2b1c41f434d929239d46998d1d13ae5c0214fc12b025a239c0fb8259047a117c133c3f1086e500a11ec4090da2003401141f7800609ec214904901ea1024006826700450216082812d00160c1c1858041069e000c3ee80850242008c204838f03ee09a4136825d11ce117c11e878b0ac20f1c2d683f906ba06a40be83db107e0d3414f839487f35a3c0e98422869b223c96d41f7808204143ee800b06160c1c0908023081204b42c3812b00060d3c2de85bf0c2607dc214808108a60c9c3e9817d0bce49a20fbc4090b0e16fc30985bd0bea04842ce841911ce116404084d7064e05f436b926906ba26fc2c1883f03cd066e2df81490c2614fa082c00b020a09b413a8041010201fc183830b02260d3c0018ad502621f7c01386b703ee0d3481385bd029217dc0cd829109aa0d8e82e8b728337066c11d81c483ef009c08984f910ce05240fb819b8dae519c0cd434d86c61354a02845907ea044c1a64363a92a0d7436b93d90b0601c2133c58704b208b41459668820b2c64aa9800b069e0414089826700160d3c02081050226117c1fa84d5069b34cc094c1291e8d0c866848d1510f634ca133c4f903ef07dc69986330efa1ccc2718d030ba234120fbc2671a1104862c38440820b041402c8b1907e104163ee800b060e0c2c089804100060d3c082812108be117421484f904ba0f6c0c4819b88d207120c4c189119a238a090c041020a159c0058307010a1f74185834f00060fd4204812109620f2c225930d04f6097441583db2676237438a8189006a0d940e9819b03ee071418bc8090ba2234a0fbc1130252116a0cdc19b0f925b64b3788d32db5066e8ee90132356489484a819b1ed9048602083f50226000c005834f08c613e40908129038b2aa45a18bd71b2207ac1fc41298c661df43bd87330e7a1aac27188f712323892090c04108c613e40058307010a0c2c089834f024220ac13d95c1038a18d43be873329e604a20afd6c128c9048600580410812048446e8051069e0c1c042815f038b385c0e28a5682bf010420484630242002c46e805109f20c1c04286350efa1ccc089952102531574355412180160c1c1858003267620ac13d80d5062d04160058041069e000c082852908bd0416094844b00e320fc4ac404180e2002c1a78041024209cc0828007106207da082c12d0d62020c05b83e9000e1054295841c80e3002c1a78105000e0484139807082430fa40904071906201c2090c00700160d3c0208321224e14ac349410580160d3c00183070242012c04180b3000e10ac082412180160c1c185834f0082) (ReplayFast.packedGroup 6 0x3763ee812d025605d418582e90c4a17cc06e812082e7007c03887dd02e620c41178241048604a40cd818910124f8434e419b8aa2519c11f4189831205de426817683133a047148a83164a39fc2e586b482e7007c03892f1282a044c17487dd000605cc2a8818900be1e4c27c852b033618cc3c38703034e0d941c483db0601069e8a1835a83370d2c319877d0e66138c5758c9716f235546a28141013a3b1a0b9c173003e2c6408982e900060694b66819b00aa540ca7987031622299c5d0878d1c55069631281a18b0e245a0cdc34b1aea2bb46a48d5714a635ca0b9c113003e01c4001819b0aa2017c3c984f90342540c31987030d321df439988ff09c638f453581eb02e506866c18d5b1b02172ca79419b803e2c6408982e92676061c3128b64830f202402a83fe80e301c441740fb8b1a18942f980dd879e16e2038c01f01ba20c40948273045e000c17480712bfe03ec7408177a7c23a1a07dd5ff02ee03ec9f088e5109903eeaff87cf01f60d941ae835b295e0a3454185291ee610fcb7586a10d72204a0bbc81f109a35c20afc079030a000430e40dd80e20c2c089800301ba397c0af8177030a06a40d685290c661df43c287870e6639ec34b87590e06061c49781f3242241c42b6857320b247846ea82a9039a122c4b0418786ca0e8c0f9868a82ef397c08982e90fba0d741b08365051e008c1c786330efa1e1c3998703074639ec0f9892e82bf397ca458d5c81bb01c400180dd0ba2254a06ec15f0352061406e87cf0a522a0c73c81f31e0905ce3c8816b17622d7a0afc0dd02260ba43ee835d06c20d941478023071e20fc07d85d129e65a2c5d040fb95061dbc73c40dd8226207c06e818502bd037640f811305d21f741b0828f00460e3c0af407180e203749a3824305d20d941ae87df2e1901c617480dd06ca0d74a578003041a007c0bb8071030e05cc418822f04e604a40cd83d30b8e175407189110f36268c07d419ba7c22a7a0b9c2e906ca0d740b981130336260472f95030d4a1a640d0816b15b60504590419b93a62a4446d8e5f0d49061e174835d295e000c1068173003e23e454c89931d2a2ccc4cb932101f6147c3be878508321a8c3ac81a10ada044c2a08831137209cc40983d280e30ba406e836506ba05dc03885d113760ba41b2835d02e6044c0c3883f0ba21a94a8194f30e06066c58981eb0341066e46d81f30f222ac20c3c83f0ba2540ca79870313c627341e08a6880e305dca578003041a007c47c8187106209cc137812900e227ac5e385cb07a5061e0b981130f9e1a94a8181a10e0624a20bbd4af000608340bb8c9d148a2bc46bd81ed1dce05046b54177800605cc0bb85d1103e21343528635045e1df441887330226138c51c8d592b862baa0bbc8f91af22bbc520851f0d4a068408e8d5a82d323e43fd40dd800603740b4818702ee26040cd418791f21f3c4bc4169830e05a4830819b9cbe25e20c3c20d153223e44f5883b05aa3b243538efe82ef174441c97412d1607ac55941698ba25a2c4f4906b13810376001820d01ba05a40bb8af1170235ec6a781ed0a3e027435281a71d92044ca99883082ef1744318931f2a821e1411787591062044c509881f29e635143ed8aea82d3360c47c8d791a9a147c99084bb226103765228a3f13ba27245208a0f146e05a42e884bb013a4c7c3be87830ef655043b8822f047208cc351871d0cce1ba41ee82d705a220c423f8337063a044c24980dd034905a6522906f1481057e6b88d570ba253ca094c26526c904460f981eb165902861f28d00810b02745bf4069948e1704579404183e601a200fc00b069e0104699800b069e010400f81710c621df43af8d091a4e545c67d404180060104050800b069e0214748410587ca139ca8b40a185d2061447080a0810b007c005834f010a20c41178171263e3a12042c01f02263a1402a86310efa1d7c0428e2e80ab18dc74385c71d010106001800b003e0d3c0208831045e041474881710c621e1c381931f00a9041641882430006002c17481050fba0d3c128862b01810416a57949503ba0d72020c2e9003e0104005834f00060c2c08881050389044656a8fb7163209ec1e5815f06ba0d6c3ef828d00b20b943fb845c820b044c03f81310fbe525436b9467047611a2042d4f32a2e1464531407185aa3bfa02acb37142e361a00fc05500160c1400f80712be2090c139822f010a01041a7812909f214a4b0981110bee17d408283fd037246cc22e83d71a6618cc3be873309c210ba088c07100160154182801f2be2090c0d88265010a01042de8409098a044468e4129801601541328273048601c400f804111ce46cc09485bd0bee17d4b098897037104a602a82430082002c13988e7236601c400f95f1010a102426297151a390156038801f062257c4020800b00aa04a413686728253007c03895f100aa13e4188861b0082161c042800b069e04a42648409049611c41ea83d71a66518c6844129803e01c4af880550622186c020808500160d3c09485f70bea14a41fe81b90146188a094c01d0c2a57c42c385bb2b5614a412e82230816111c4b2867100ba05fc05180ca80ab007c18880410016015403f826d1266132202ac04100e2007c188808505da185430d80550992239c2048dc70f16557422f85f7078a0e340dc83fd0e1d)) (q (ReplayFast.packedGroup 6 0x20fca0a811300c6085c779410b8682007c03d802f077a01541a7800f020b044c055ce8d00c7041474485c51d0500be1a78055005e0116294883f1a5e0a7c7a3402f80f6003c095812d060e0c2c1a0801f069e000c055802f2e6e02fc141817f113e413c2a88267047e0f6c12a822c805f15440d4829d1295003e03d8003001e00bc02282e92bfd011603d8003068200bc388834f00aa01141398529107e0cd4154843e808b01ec0078003068200bc388801f069e0154188861b05d60624af68889066a14a441f8f731f1a0942017c00f00f60d0400f8003008a20c40178310808b01ec0078341003e1544b7395f10482090c11f402f8aa25b9c30d86150495003e03d8341003e0d3c02a8003001e00bc1218273060a06c405596a3066a056441f85291ee65bac35c8210805f0d3c15d400f869e003c418807b2be2090cb098181098a09bc13982410f620ba41a0801f00aa056401781b923661604085845d008a018a085c341003e01ec00795f11062090cb098181098a01541a78159005e06e48d9858104de09cc12087b105d2163c022c64315120f4c746818720fe1824853951a805f0ba4b5195f1040600bc1c4847307b617e4203855508d900be17496a30906069c14685550aee0cfa007c07b0682007c1a78003008a090c1399613001e00bc1f8810b000e14ac21d84348217042c0dc91b3104e1602085d4290af615dc22e8417101a03243a5404580f60d0400f8003062218541768745008a584c0d99633009200744a5810b2852104c99c871885a32a945308aa114e2294454d41598a56056215dc8310473015468d423384c23d4c4ef41599026001c1f4850b05764bb2034c20d17062bcc64f80691aa104c61698a4680d335b4034809d2055042e2bb894a80f70d040548003069e015403d81130216079c1728233000601541a7807b0226079c0ac87dd060e0d0400f82670aa240c4a3381a702620e2480f83db131a5cda119c00300aa0d3c03d811303ce0d04054810b035e08e470683430695079e1198d8c82b3000c02a8341069e02a403d8d1b0216044c00f82d1035e079c27c823d05aa0c9c180973709621ddc0f58ae680f70d3c02a83410152000c08582d700f6233c1688529041a20c43d882731ee501ee02a834f068202a403d810b954a27bc5308aa1153627542e2815880f70d040548003069e015400f82d7035e042c3ee88310f620904121827304de066c1908e0d069607ac03d82d515710d2e5938bc11d063f3471643219dca2c9c08e8e2c8217000c02a834f068202a416b81af003e0c84a57814f0216232c68d41af967e07ac0d74321800601541a7834101520b5c19083279c1a0c9c1a1c1eb1676171459a432796e22b9c6928fcd1a0d0c860018055069e0b5c18083d31a360d0400f834f04ce079c22b973686032aac9968f1b05aa2dc2172c8cf02221a0a16bcb8315e635444518d5e85a727bc53089d50f522a4a168c20d1a5e0a7c51881111e0d0aa6697829f9a4a171469540ab80aa0d3c68d40a9aa661a9c35b80a9015609ec05a801b04c10a7630988ca8517044478241cda8b60732133c52b05a508b630997350c22154429b823f0bc208b2128c83f0a520cd47b981ab042202d4148905d16e1092e44f88ca847b2e6c5e78bab14a22f2211cc113020b37ec74181051c5903762ed80dc84673614b6c8d8b1aa229446af41f7841a20fc1b68334839b052c32741a585da0bac2d8804b026106262ad9700830f01ec8608fa102ae44b2050c67b0ec1026605c839701320534b9740718fba0e3c45e405580aa041c0508f2880ab02840e69347045e069400f8003039a0ba43ee80a1031222f49a380fb048201c4121819b2e1a044c02a8186831306240e680a1268e08bc0d2c809062e4c7a0c4c01f039a02849a3824100e21f74121819b2e1a08bc1748b19034a06220fac551209e5b9c45e8031003a08fa0f3c01f0006154405f813f21962aac3a486130d42232a0e6c003003e07340eec6250be6161c0f3407183ba007c31280030be6161c316807103cf16ec2f9862500be2b3c32641dd8c5a01c40e6c0a102e63ca20bbc9150ba2172c6c041739a42250a06ec6af0c9902861a080030c5a037400f80a102e620245158cd919ea348c5b78d030c660b54a81877d20e21c0c39981e51a2e0e844cf84e3017e5cdc2a88365000e058422b84cd0ca2210475d417392de540c31987030efa1ccc0b985d102ee334c0c58cd482ef174431987830cce07340bb8b6a839b213411785d10c6653cc0c5811316d20c4430a895682ef4c4c3c8834319fd0286001862d06820374050881f0f9e397c42485d105aa1dc44d88519136d0286001862d06820374a818703014228ac66c8d231a3e59d45b740a1868218b406e86330efa1ccc050817399ee544c68240a18c661e143ac95030e06000c2e8954102e605dc05083e5050a07cc511417796d233ccb3a8a2082e7335c66a902119a5048667f8d1915c2289c69087d681bb007c0388173077a5b3400f812101ba20c4117812902ed03760908173003e0ba4001811301ba01560e695030da618cc02a87832a8253cc3338ba11bc238ac989968b05aa11ec1b294ab053907366ab805529e504860b98003024220c4121827304de584c6b894af2a061c0c7408a83177a0b5403d87908243007c0b98113030e) (q (ReplayFast.packedGroup 6 0xb4608a800b0006581a08ac077000604542e882cf0c4a17cc02f87d50c9a15041fa83790e863442167c5c70ba256fcabb8bcc858308dc77d8fa4822b045416082d1059e53c4a86823713c10b4681082cfa9e208dc558973f13c50b0608a800b29e208dc559973f13d10456001800b02290aee2f99442822b045412082bb058230b435a89fa8583408411d81ed13f90aee5629021158504566198acb1886045450142ab940a147c63442a9846e3b2a150c2ab27310a7e0018c8284cf5404557423b89b20a12116c00318f1079e2e896b2834b0f846d240778016000c0c6807703ce17443e781a483cf397c4d29506831b000c0c68c830ba231e20d2d5472a0d06763d28656831b000c16e862f18f2550462683e51879002e0058345020e3ca20a1c5fb285902a6a808b6c8017000c00583170152551ca838a0518a6311456694832a4902a600583170ba22694a8380a880d354c43ea936500d20de40a140a98ba25b1c5048c5718922fac56894fd0a82017c641400b8006002caa38657188a281428c94f2801702a4005812d000602a40af800b8c4a17cca98813b06f2002a0afca0d189a0a8461e413986f254c2096d50104590486aa3950729e63112054cf29000604e403b80a9000618d43be87830dbe1ccc33381210c6a1e0c333877d0dbe17b4001818d0c1a002c16685f90bf60de40d241218bda0484258930d0c1626940af812d033a027449e4121a09e5cdc41e8207014102a6054807703ce15442ab85550242072617182e10392032a09cc9e51012540416e412182420de432681a50c2a04e20c6c3c911da06320f3c65107020e0c1d683790d3e0f6cb9b812080ef000c03b412b8bba040a03bc23b0c5e1df436f807702560a7a054c00301520b8c17083ab12be099c328855710e502a631680a90006142c0f342678f7e099a0d2c95f034a0eda0f3c1330a56079a14fc7a505fe3132082c62502090a763b38598851711543864283877e121a139c2c129c502362e9808c847f547c11f426f832e271a133c0770c5e1df43af826f1d46099a137cc3d18fe42fc003426797a22e3c85f8b9c80ef01dc7204255923a3ff2128c0e90f1606bc00c970a8483090461c424b9d461df205dc8610fd602ea121c3e5189906766f4819d1be109066369021189108f61f28bf6847330dc1f28c46845b27c45ce82a11759085e7d884212485084e5d28b4f2b9e2ad203bcb3700ee31e20fac51507be07d20fbc57f0b0907d69288634838b032c0d783db109e153c0e241e7a53e495488c909505321cba0e2d70b036320740d341af840a524a0d3c205128e1d020d2c1ff0d6506861bf86270ca9066e10281b306f255fc0be86f10aaa0304427418d85fe318a0afc133134a3b12096cb51156e23144f6412b8c5e1df4399818b161a37d4a928a62824f02ccb24410b87b2117400341058b0e187407fc05f07a2049a07dc9d1261a1612060c4a1093e1942055d52f004902862fd85f90195014e02994a881331894a9e864d0b72078445b4071870217fa034d04f12021544b9b8207059d018e2f98587081612947c98f6e80b310243384055976e02746f9401f83ca0eb4a5e856c801f478c8a5815b1f71002e318877d1a2e1d7c67f951719e1000e005800f05d2000c1a0862904be56849bf80ff28d1000e00f96630005014671b83e51c01000e005801f001e0ba43ee80630006178c096815f001e002c00f862505d2018c3ee80030bc6187409584df001e0ba407d800a8007000c02a800b003e1894031807100b220fc294820d15aa5054007858715fe0144085828b00d10166005862515aa2c6400782e90fba04ec2a8890d2bd20e2ca33893907b600cc26280812e6e0164078872880e3018c005801f0c4a003c1748b190341018e0078831003e5c34094800a801f002c007862905ce018c12f858726cd003e001800f0015018e001800b0682003e0ee801e8017003c00581a7031a002e031800b001e5c3402a811300e202aa03dc0af0105011621380068017003c02a8045001615c4699404580f60154b31804480f7018c0078055000601ec00582e721a6482c089812d0256090404c88bd02ea525c68e867b125a08fc06084712696041429e81ad0352066c05087f3034a13e42ba83fb05a1066e0cd8081172d066e0cd81a58f7a2aa20cdc7a7034a088c18c407b80c6003c0fa807a826312e42604063801e018c00580550006525c0e2410587d251241f54063801e55b40318105001e4d1c12182410fba066c0018055001e018c9a381312a6614a4106883f0516042a082c00f020a069c007956d020b003c0318055020a5c320d3c5710015018e0078063001615c403180551a65069613f80d527d6582a0c6c00f2ad903f607e8e12830f129c32541319b1a36146c58d511ada35f480d8d5e82230fa4003886d0a4a133c189410b841a04c2031c06305ce003c08583090349042e03182ed05ce053c175861b00aa000c03d8405031a025423880332cc6056403f81f680f70154b318d1a80c7003cab6810b00c6044c00780550006079c03d8187048623743ef82131196083441f8529066a044411e87bd05aa09c48fd4187801e0c32085c00f061d01ee0d78aa480c7003cab68238805f2eac6f5809d1635003e01787dd00f6042c1a0801f001e04b4183812b02ea057c02a834f0a52) (ReplayFast.packedGroup 6 0x171463e41b187ee138485687370a821d8c0d8864a846b54542cc42139c2e0f9472641a58e6a0f940d24137826e3a7c55d8dda83d3153c42781e787b614aa0a1c37f0ff206dc40881430195015e02b824483931ee42dd41b18bda169a0d3c1ff0ef1067612f862907723fdcb7487ec833700b4178825728d1061e00385d50a421424b69950113fd03fea6a827c803f000c00f4069adce08fa00fc01f062e01a40ce801e80d3007c2ea800701fe174403489132d8e51b4432890e81ff007c2e88e5f003e174400980050baa001c167819b0b0e189403885f30faa02649b2864d0cb209641bc820126ba03fc4159563030d06762e8819b83ce320a0c3c2f90c39011e87990eb21f243dc88080470c0e0a0a0bcc653030d04b625484ab0ca1011e07080d91fc1007e096801f002613e446c82052af64da405f85550aae07243e6957f04a2069a00fc6350efa007c75180471722047e5c9886513c1011e096801f0c6a1df4ad98ea30f0a1d643c18667073a004c0cb8ba916ba208c4128047023e2e8a023d5b31d462dac0368ba0803f04b431a87850eb21e0c333877d073a004c0cb8179048226ac0cd8c2d10b62fd41bc801f059a400c2f68651008e30ba00fc3792bbe55fc97981fb0142007a0cdd5b3216a0a145fb82cd126905e6096801302f230b45fa9687033505e60098205025a18d43be95b318922f7c5fb957f059a0b8c61f93c3035e066c4fe814109620604a5781ad2e32295a08fc6a9050a42d419b860f0932047c15041778f0a1d643c186670efa1c7443e860e80030614a4389af0001045e08b84ea82d306141ae82f72cb9057e0d781b10ddd04b6096815e82a754045b54117851e147204cc5f30b0e026208ac3652a61026e11b8b6c8027000c08a809b05a2004a08ac09b0026174461c409b81360454005822f263e17440a941158016026c117811505a64c7a08ad31f0ba24f8459c943328d9026e08a839d0026026c00982d32d8d045600985d1001608bc08b811502d232740bb82fd26ca05e4a9841698ba2363a08ac1170026174408a816882f31b7412383650fa105a6005822f02a7397c80841158026175408a80070b8e17440348d2900da3a1a08ac0130ba2045408b94331c95045e00985d11832004c2e8800b022e5b1c09487971805045e00985d1053d016ea1b805a822b004c2e88af100162d040718625025219dc5724013a592002e001800b002630d40058013160e37bc0f48a5c8017000c005801302a605a4083819d042605e431887830cce08d449587cf1c62045408b423596522ad44de8b328427041c6298c6920ee141411d8c74833b041c5778d67182a35e4282862f0efa1ccc4838d5a82d3002c00981530c5a0d4c0b441798026054c72d8b1f18a61aec53c4153802605e40ce823503d2054c54e8a830aa2017cab8415382f20674009823503d22a0c0a9801302f2067411a81e9153a257400986310f06199c3be86df022e0dac1094235802639ac73382350b96399402f85511ca108d60098657023629e20cec01302a631e463a819d2b7e017c2a88c5e833b004c318895d0f06317c333836b169d05e60a98013166e05e4071805f0aa22c920bcc0130c6225743c18b250cce2ccc1b58ab482a7002c00988011acd045e31688fb20b504560f7823a8027000c08a8013020e045c0a995010cae04945c84153820e0aea08bc2671585045600181150026041ca80810702a504560bc8013022a041c0058f8f07ca303456281071892067408b8c43146a31020cec2d5169104560098107022a041c0ce417982f2004c0838f8f07ca004c083826f0cad05e60098107047a3e3a08bc1ef09761dda08ac2431f1d004e08a80030026045c2e88dff18722c2435d8a5e822f004c08a8003022e540432b8179155e246c5c84179960a04946f141178016302c6198c39158607bc31887870e061e445a34013822a000c009800b0baa001c2e8809b02f2045c55b94331751045eabb811728c105e62e88b2b286638d208bd57709f21c9c154409b8ba25b1c6368ad1183207bc6418c570a0a46144bc854106ca26e2009c00b022a000c7c7931f07ce0f941ee82390c621dec37488d505ae540411a8b7905ba2ac431887870e061e143ac87830cce1df436f86a3022e25cc0f7947b26ea004c32f865b06d20d9c36d93a702f251e404d93ab08f64f0419b84990add0b76a808ba285af002c3168c0d041a0d4c0bd8f008473002c08a8f8f07ca325c56b8cad03de32c441a823a822b000c08a82390ba230e4168c5d1161237a44958df084730b4408ac23900060454169c5d105a60b5c72585f30c4a04ec71542d7a8662d042f9953d0faa150459083f509fe1d0a169cc4907ca21ec62b41159f1e000c1f281150c6108e631682391c1a0b46318877d0dbe0aec32b82d11606231452c42d1aa1a04944e542bb80062b0c61687d713f508e6001862d04721744adf80e328661c2211cc003057608e43858656847308e47c742bb800618c47fe83e5022909be1378ade822b002c08a950102a71cbc32b41158f06199c08a8c0c8243255c5a54115989a31245a48c412d162654b14407787c23e3a005c115001601dc09080030f9e189415d81528243002c08a87cf00060484adf80e32e7e55c20a9cbff14565cfc5714115801604540a982d1022a002c31695010f65))))) (q (q (q (ReplayFast.packedGroup 6 0x57fc10689a52131019e5f48a0718aa019c0a08c012bfe08343859098825f174c2e48c7a80cf305c50381f318d5003e00195bf00ce18b403d826904da0994123800306a60c94195812f182a2814007814b2172317a0a5c2ab02b631a2097c12f0296000c60b8a07001e057463590b918c1057628f815b8c6a1e143ac87af26c1052eb0f93f6825f17b4aac4067800631fc316807b04ca23ac31887870e063074134826d06a62834192832b001e320c0018c1d0f222d52007c1e500ce07cc0f5800f1b2e1ed47f9407b868a01ec00f815c80f70d14988835104d20994001807b16a60edc0ad812f275e1eea097c00304d20d441a2807b076e4c444e881ab06be301203dc35100062d4c1a28f53005a052c1d683510006282c988839d04d209b413281bb001e0a4c03d812e83770d440018199847231da0adc00306a2282c1a28bed0282316203dc07b02b60a4a0aec34506a2091c0018c77140a2f9c04786310ef61ba418f814118a504be8b0821922d5023e00195be80f73ebc8f191fd043247da023c0030012069c0dd8861002e000c013812f011e001404a8093005202441bd837f068a091400581990bd617740239333106605744ce4047812a005c013812f017a02bc015807b07da134c3ff8046833302f488d8600811f00140478017012600a4048837f068a000c1a38245033257ec3f441bb868a52240dd41c5815a12b42c041bb8006069c0048029002e0914005959b11ad069e17792790343000c004419b83d61a220cac6cd0535063e1c3864c80f7005c03d417186460d4a0b7c7a51db504060dc81b502022bd20b3c22f02c7041c98f415da63e3a420a6c9a9028d0206040841f08723ea20a3c21f0006091207fc23700062fb201cc03927f103e60e981d510ed0386b7587fd129a180206dcf7302ce036c7d581631ef5036e0b3815d1ec50366492856481170f3c4314083a6de2b3caab4081a42610b47d340679b2e0e7c0ad8fd880cb105420980b7102901868428f510842420a027c06100ce3f7a025c05704ed00fe10b9240807712843004009868a566c01d803f0a06002409981e904821e7c0af4009868a00fc281803b0012566c0258081009e0df403281e902bd013e0258345007e140c01d81430012566c1ce9489009e1e941998b2f232a43fc04582b90b1605c2027c07f068a0ccc0d3814d005a090a025c345007e140c01d81432b36012c1be8083075e01940f48287032a49fc55481070c5e013c4f84065807600fc1a285030286566c0328d32810700fc0b7404b868a050c1ce948906662cbc02580830f4a022e18a90d921e242cc9c990e081070d1428180fe80970d1419981a704a500fe01d8009068a096c01f8133040a5224120879f101e071201fc25b04ae0d140a1856708320e7401f808104d6069c9e283db0196121402583730f4a43ac87c90ff01c218243f2872d0db60b7c9ae90e080970d14137803f84b600fc1be83db06e60d140a187e70ace566c1ce83150106041c02583af21fe3f9c8bc92c524fe483407c80db028d012e9e2804a81071f9c04183af24fe2aa2041c3db278a429487c90a521d643fc3048d2e807f0d14a448143007e0196083804b8f4a43fa01fc3452912097c0a1959b214a05c487f403b868a566c4174025aa4627ba004c34503420d1406c837d004a097c01d800905c6020c00c801d029a23ccaee4009868a00241dd403b81b20d14012862903360dcc9ae825f06fa0dec01d82e3031d00ee1a282ae8013009412f80d900120d1410383af2d71009606c837306fa0024acd8345062a009401d956100ca0b8c138881301064834846801b0032012c9ae814d21fe57ec01f917880cb0d141dd403b80760dcc1be8345062a09fc3608813090a497c13e8fe7241a0194a6a80d7251a022c38982ad27aa4f040de81bb22f22cbc8e8403b868a00ec13583ba80770dcc1a287e70ace0eec1ce8263102648347f391791732491c06b803b037a07e2027ca9d04962832012c0d900120d1410383af2d72036400482072b360d14150956113e6020c027801d082630841b987e7075e0d142bb857b10264a6c923908d05320092150d59b068a308406c83730fce0cc419683af0012566c1a285770af625f44098281259e109c8bc92bb045e13c46d8931f1b6d03661a283b500120d140ff80d90c52097c7fb96e9029909be13583b281b303641a2959b1841094e13b814d033b00b400c824481b3566c2954009ab360d14296886d0542065c0ce837d06e642a42ce862904be066c06c80092ac209bcad082f315ea06e2004c3452412094c92d8fe30776035c15c86c1251612140044253837a06ec8ba8b2f239d03661a2925b06e60dec1ce8315075e4a64153825327aa1b6406c956113e6491206cd25b25320a9c7f1827701b20b6ca6987c1247506761a2819d21510a86acd83450a5a21b409987a521f506761a2825f24b618a40cd87ab0b3a0e7418a92a51fee06748d18b2f05721af48e786f32515011e6eb80468437019410d428789f2198441f421b84360ab4143423b8a2208ea141cc1503e628120cac195269606ca0c7c5870f72032c0c785c284df4d2c0dc4267978627bc0f68ab884a31fe42af95348487091413c41e9a78a198412082e103d21b02120c37d067106c61f181b0847f0f8c616423d87c2110c85f42399902) (ReplayFast.packedGroup 6 0x3bb40308855019603bc00380e9019a187c010836515f218f42ec8003007a551c4d2872f014a59bc1e989a113ed00f61f48ec5007a020403d80a5008a07ac0428d4c808b011459840a58ba6172409781a51c864fbc59c407b81da20ea022c5c90b9a2cca01ecf7722123eb4888803d222900460219737017e413c00881b70c4e095c0f3401180da000c03080432e6e02fc1a98011059214ac22b90490f850046001806d06a63c2c03080432e6e00fc05f855100f602cc29584570896077c0088645008900460f1817f00d243fc85090fd1ed243d400890f080f7000c036835300c2010cb9b808b209e02b403d971f019501ee2fd806180865cdc04580bf0aa2555c50f813b0ca2184c29b88cb03b201ec05a838909a6115c030407b8aa2194409d86131196555c82780432e6e076403d409f8b9a001a02ac0551645022e2a8849b09420cea01fc03f044d01ee1ed82a0807f010c05f973703ae154401f86130c3e189c03c8537125a0186001806d0aa217643288a4d24465194163835304fd00fe2a8813b014a010cb9b813b0942095c2a8864f032e02fc0eb921d00da413c30d808b015607640d6818507b602b406589b512c603342ed80070a56000c03d94bf006a0d245b38061007e262c04f867927ae52c494340ab827615442ec853a808b04ec03680432e6e41240db84a104ae413c2a884d3039a237a021d04f0aa2010c02282030352232c29d861304ae05e412d4045844e010e0218a1f0c4e413c02285f904b5021e4f78b5302462eaa022c043143e15449b181b70bb20642021c043008a1544328864f0c26232c0e7904f0141011602185510c9e184c46594af0ca214dc2f3878110ee000c058806d019a080c07980eb01ca0d4c022841900d23b1487c90e121d63da485090fd21ea021c24582a5039613c43424069a14a004caa340438162154402180b5219603cc07580f50a462be438c404383a601b482785510086153416584a705520e42021c1d306ca02c4036813b0c26232ca56814b01920b1c1c4820902ba010c2a8806d2aae000c1a9827f0aa215f4aab800300da0d4c09d8613119652bc29b87810516094c055817303f1010e09d86131196065c2a89557000601b41a994af0a6e1e04058857b0e9a059403f932900d2094c10a8989255e4a2c94c8043211505960b28a1d146228bc515968b13b5052e2a8813b0c26232c036904f0296032a058c06d209e03c405894d103a6100c155813b00f20822155c1d300da154425382a98e4a0822058c0f10aa2193c3288613057e14dc25380b082bb06ac4cc414b81921d240c2874a81eb000c03688de8163413c2a886a10a9a502c465406da09e154403680b103fe13bc10380cb0bf61942058c06d0aa202fcb9b80b12aae19440e384cd0a5502c6b9b80b1099a02fc9c4852a816302c403681c7076d02c6b9b806d0aa2413c07a80b10a8d02ee6898a3102823242036c5512a6a01b406480b7018e052cb9b849b0182128405d81908297031c2a8806d040a11bc0c840ff81fe2d8a09fca0d140a0aa4505938913ee282409f814b02b906c62919498827f0aa45059389055a0aa4505813f0a4606c4506413f8552282c5068a010c3e04fa0d8c1b10556281a0d8c2a9141627fc0d889f8855b0aa4505861f0c7213e450182a9141627f415a89fa855727dc154814b14150aa615482a713e90aa6504862d141a27ec50582ab0552281a155ca0b0ba227dc1558a0309761dc416a89d8855717cc3f08a0085533ff41f289fc836306c44fe42a7834e007a150c52b017d0a6e42587f48533000c1a9429386ee0eda143c4d106b503fe07f8cc68507081c0ff80710bfa032a084d4152c9e042213bc3af06b90896852889c83c3047408d8bde82bf078471940bb9c0a057c30980ba82035584080417b98ea315c62484ff0c661df439995131871059e00581670025052e2f9936f06ca555c2a0861f029605ec09d8a0082f7149ca0d414bad4e55b44ff8a0313fa052c0bd937c8363187cb6781b082f727d43d681e502f628043ae818520da59744d7802d24d21784112426faa1a3902018c031003a09120ccd5bf033109ae4508fe884cb2e8c1328d5904d6069c680426b84ca35644a08e391a0209ac1ac8e3684d709946ac801f1c61099668082651c6e000c6218e35119238c2132ce3504ca32b41ce82d51c72389ca9f84f90006310c534819b1626061447e90311c3657b42a087a084cb09941a4956d1c71099671b81070006310ca808e3083bf52bc0ef964f0a71096e1fe82578aa204ec165864e84a73c2c2a28a80849710940034243895a032a120c42d000d08e611c9543153508e62e385b6846710cc0034227800604ca112c67b2dba00ca108c0f90421087e27e9380843312f436a4217823607b44c141f983f239147379627154107e60018c7c83d32dd400341cd8a4619ba0e1c791169d056e5318aa709762a52007c00f02b506ee63685c518d1056e001815a82bb281450385c51411056e63f8c830b8a31e20a5c50109f6280a03dc78b123e06e2033cc1318da0b545a6400f801e01ec00181990692187c119801b005a089411381cd00ce2f9c6398a0518ea1734003953718d2314c0e18135050605045ff95ff041a551c84c4067805a006c09780072a6e070c09a80670b8a28245f58c1918da315c0f981411806)) (q (ReplayFast.packedGroup 6 0x54c5fb4145828a1ab20dcc1450d0d067e93f8024832b009408d819715ba260a08ac2d5287657640ca40df9b0e22cc6b040bf87c208fa046c4192c5d022e0408d712712090a040c0810006318c0398e2b07c62a1c28b96588103020403985d30486000c046808b16960b5412180730ba60f8cb238592811701cc12185d3011a0f8c05f808b0eca1ce40399359175d022e0458072817f01cc1f185d32e8e090a046c003188202fc5d04081822a01cc2e980030102355c6088b7d07c60b02040c2430102187c06f408180e6000c040819f011a313a0cfd49909f201cc0cf953a81030204039419f80e608dc0468bae822b01cc0018c631c5635d45df83e3208a0b0206fc6ff19fd02060468a7480e7090c01b80811d1a001cb50861f270e39ec30f800318c635d47158073150d02a65d081931c51026673c81e1177502060018c63177e3a04abb8e5509fe38aa02ccc63177e540474040378486016401b8099178235dc0f18e832b9259e41b28226806f090c02c80a903c600dc46480810bda35c416a80df020e400a06fc8c91ae232f42f9846b01bd020604088c91ae232f416a80df0b9639fc9b28247022a1be418d40df828a0b544648971279a199432b863120061dc411882b706d2044c3be8787091a1b2c381879103ca037c34386c9051220dc04b819f03722c9201bcbbd0ba200dc5ca40a98132346c0f18b6d1192345a01bc0371741016612181e30132001c12180a91d0625d4126824300b207ac11c8a8280b3172c02c8e7e847332f412186310ef61ba439e8e510a1a050445a937283d7090c3128e7f0b9618c43be8a83118e38a2054c0a9003e2f0411b86bf03f2016631285f326ca1f54326805906f2088a054c3450c4e19dc68d85d10151078e04c800318ca21bc0f18c5f0012007a0f1c003013231940f58c1103c60b545a541eb8006174462f41e38006026463287712006317c5a581450c621e1c381848d0006304443481930f220e842b381eb01be06fc15b8c4f032e1ab428681e283d7000c6088ac9075207ac09f4099800e187c00193870ae254fca9b84f9013230446b18d57193228f46b795b52ace1cc42a086e92d0621da04cc61f2a6e096c11c8a8301322a14b3c89e68473187ca9b825b04720994b138e4e8473187ca9b825b0ae22bdc9c381f300e632ac70c81411dce592c11c8ef084b7187ca9b857115ee000c62f8c4f17c604fc0a08ef50132171463042578b8a3ca2121ca8b1cb238bc001962718cd08f68088bfe815b19440568580847309946f084bb1c5505f60be8293126206ca06ec517000d009654d8025014902ae14880dd003600b42409638804b2aa40558a47154a000c09f8379004a1afc113d53103f102ae5448a7115520044549839d000604fc41f8529044e2aa4055839d0fde0a64792422793aa08340998886843330ec569809d16a5085e58080d083e3520400541df808e064a0d1c12304c9051600181a2823f007c08f814503262ddc0ef8b78828b007c08f819316f5047e08f8145032621aa0a2c5d1032605145da81df915213fca41414583262ea208fc0130326000c08f8f8f12ba0f9413286310ef61e14374875903be2d2432b811316ba208c4129697173e2e840a2875d03ca25e414291850ae60ea41b385430431077e7c783e516d5047e00181931722047c5a341d780062fc20c9c00303ae064cabb81d70326011462d8c4d134e1df439995131879075e0ef80030c5a075c2e8807a83cf182cb42856a83c730c4001818b1881075e00181e703c6075c605818b1819075e0f081e70c6a000c3c3870302f61e440f9813e82c7075c0b141e78006580c0f041e383c2000c00f81072a02078cb01863483c7000c00f942d0bda078408395010c5a01ec3c18667054e0cdc5fa41e1800601140efd5010ba2397cabb41d7845e002a0eacb0b1aa207bc70041cd86fe0d144b441cb83f60eda0ddc83f2e2106de0ea8242835b0274842403f8f3200fa0d4c09d042d06964e281e115ae048c55e4191880619b20c7c0070a1239420b4c16900060664091817882ff4f4c59a41798e1238eca3e416984722a7c54b81658ba207e20aec0f927a1052e8aa85a5232504ee2e28fea825f03e452440f5a2663e9c0ab90c481db12ec283964c81974ee417f40a5946601860528a25145e018451040bf85aa5732030c061145a288c80d8a2a80c301842b880aa80c302ac2f994e700c102c60838630815728ac5188a25144625bc319877d0e6622a451040a5944e0044010408b87c61d5a042d279050d020e2e4823c8103189c0c7407b82f63202036c515133d019e09194ee80c3020c9b2404598e201146378571008a31bc30f813f00c231ac5f28c5115ee05040dd8ef480c331c40228c6f0be64dbc1b294e70ae2304c0338be5027e31440a0878f07410116638804518d2004c3138b4d00da31ac2e3862d18da0184318895718250116636806d18d62d342e586310f0e1c0c634804518260084b45879106ca07940b48c5c80db31a4036801f182630cc5f28b4d0b3a21c443a8c6d00ce1744b45877120060d9c1b484b3097e17c2036d38318e101866378045854e0082021c03d2cf900feb1382648043000c5fe8265004228a201ec6e50e7256d2010d6271a1500462a8805f0022010c05f85230aa201b4b9b84b1007e413c04581f110ee) (q (ReplayFast.packedGroup 6 0x2434d8063002d0016004800506a20cbc1d6802f009a07ec050864d008e344c03c8e56808f07940028351068a0024012804d040a0eb4017832f03f60284328854100aa011c6668cc3194e141c14287530e661d6c6594047800a0d441a28009004a013410283ad005e0cbc0fd80a10ca2150402a80471c02559c6f54047800a0d440048025028207941a281f9009a08141d6802f065e07ec05086510a8201549d783b1008e1564546805b22ce469c03086052349018674f8ea917a6141cabe950480b723a403096271c91011e0028351001200940a0834503f2013410283ad005e0cbc0fd80a10c9a19442a080550c224ebc99b888d267204b4023931100b623a47468061897659e474b405b8296469a02ac009000631645f68c3b00060114076807a809b00bc0028345275e0d44004802503f20ec41d6832f0006013400881ff014219442bb857901f6015462c807b17da08640a09043207a181c819405580123a340048e832cf22f02026c02f000a0d149d7835100120094001820b269a17945468c0500420134689402f800a0d149d7835100120094001820701e600bc62c807b008a2fb461d85070976050429491a0809b014c018c04d192100be00280e50402081c1a88009005e00c2029cca71c021e64585402f8012000c0129627005e0892026c1410f322cfc25d8ef080632c8c02a81948053349411b8c04802f14b4267813710da4b0a002c0092ada07e4001839d000a005c979929b005200c413f8049009a4234122814701a60854946952f0d8500c6117821d04461f04a978b5317921afc5e94029a5360a0413c92470092088c84686f72519005e002956d0012000c17182e1075e005c92388330a9211e407f861500524c4413082a30036029cafd8b7080534ebc9d14017800a000c018826300a6423400b83af05c20b8c004956d03f208c4ab680092576094c2fc84ed0142201c96781fb22f213c402a4005801255b40fc8003102600a41d7805b0062098c1388f0b0b46001406381ff024e105c0b4845d2aa643d2002c2e3000a0284360812d0b3d016e00280290a920b8c004956d0f8e016c05380490529016e0028549075e0b84171956d001207e402d93111e1609f42d1806104a61944096848880c355b44098e0d000a002405085e703f607fc093847702fe11240d6405b800a11e430886150a920ebc00482a3008e17e440380bb0e8d011e32886530bd500a6ab6800925e63494ab6800925e607e42e28d2e801300a400481fb07060ed40e580c7016602e402d862d04d209d409380690a8e14a49b29019289207a2004c009008e007c68b806100d3011c00f805b0f9e1894004862d00e639e473f8df7083212dc2e784cf24d9018602d80090e0d016e0148205008e007c004805b02fa345a02dc02900b60de4004804700d1016e10288610f9a025c2aa80ac808f02c43c18667285a17b41bf810700120d1412683b3059a18344bd4029801200a4015c41900e500a6014801f00122c94014801f0012000c0c78c5f2e7e2a0a014c37f2a6a011c01580610052085c85d40298ff200a40038003020e002c018805b068a104420d4061808e50b43fc8029000e000c7d1800b0062016c138843c8057011c00480b904a100a601480610286018401485fd0056103c0e640618be6007c312800900c21932034c01f1a2d00a60048029003e54c4030c3791a2d00a6004953506fe3fdc9a781cc801301f411c800300520a6c001807d005218b400480688053018403e800b0006005e01480170489018603e80610a8208e400880030012007c3e786330efa1e1436f87590042029417f9385159901f603080110ab201f42ad85410472000c0e3809703ca5b54126801f0f9e18cc3c287590ada008204bc3b7076a205c360407d80c2150411c8011000602bc05a820105c60edc1bf8649003e191c3e786330efa1b7c38e8097015614cc0c182290bd605d4051807d01ee12c49ad80208157000c2ee80ab0bd5025e23288b9036a06cc04b811305fe008461a947f02f5018611e81890402547c11f80b30d820edc1b282392a6a007c00887cf2a0619ac647806126e634320c4c23f2a3e146c2a386510c260624050423f88de261c7cb423d8472002c11780112a6a007c00187cf047908e61bc95f9049a007c00887cf047218b44a74239800600441bc82390be656fcafc824d003e18b43e781692a0d08e61bc95f9049a007c00880030c9a189403c800b2b7e08bc3e7901083db074cb5a412b94f62ecc0f682391ad2000c62a812b1cb908e611c93891ce108e60fc8e65003e069c68741ed9ca60044738412b82565414732412b83e61b7c37d87911cd9022e6ad8003181a357403b8d5f11922de203bc571011500de6ad80371a6e01dc6ae408b9aba356c01b8d370116357c03bc5d700ee3512045c0371a6e022c6b040379ac200dc6af8d5b023e00446ab40379aba00dc6b0408d82821ba439e93732c6a13d203ac2ff00ea1b742a086e92d06193a01bc41919aa18b401b408b811a004404540379abe000c51c8c0d1a6e00dc0998aeb1b9e5a84132820d03da3b6201bc0371abe187c0018a391a8a00443f7818504ca325c6aa90312bda01ac0f2812b2cb901ae28382850eaa1bb49b9836500d600da118c12d082d089e12f833c83d7000c62641e186e21bd40dc41539a06) (ReplayFast.packedGroup 6 0xa9c000800916e600040ef801e8003012c0c98001001623240088d308017012c0c980110015012e009800116e5008e2a98054801700040018c068003000408f810703264c7c117805500161fbc88789f1178a1e745c2400182ce004c6d4805b00aa0bbc0c2910f00020e3c3e5803706c20e141fe8965149626bc0da80230a6217a4a7280490c3a0ca4198804a80b7059c0098da900b601540c28001071e1f2c2a9949505ee1244036807f21ce503c3ec846280db06141c7803700d900060c287cb0e3e000414683fc80e70ac40a240719cd200940018c772c4e38fa036c9af006501ae3ae805480d3320c5538e752c4e392a00ec523000e0074a2083d880cf351c6b38003181e28ec033808a80c75a9c0954061851a021202dc00300b6004c00385d50f7e18d43be8061189a54045d640618dbe56cc531967d18790046008805480b7001c44c86330efa1ccc0098e4100da382a02cc01304de2a7202ac00300b2317c040805480b301540408059197a0154121808100b6187c0398e290246145c03a8e5080b701540408a8280b315c402ac055000631947418bc1046e37ec746807307c2174cacc405787c6001a02ac0130485011e2e2816480630f9411a402f81e2083a015c02f006232bc53580131c7e000c6228e1d005654fc58a85271bca09940098e3f002e10649c3807703e6340c0358e3c8063004c2b88e3e805729ac01f8cae802700ac009803102c500ae00980b10f0e1c0c3c18667020e0c5431680090062011c015800300b2015c5988b2915de20145998ab500aa58a4af58791098612d42f781bf03c1016602c807a80af015c48d808b1c7a0f045d240578f8a0992009c031008e00ac001801300ad016683b81c31829015657793131569004e00180090062011c01580130c5a0154622819900f630d483b823a80ab002c117862d00aa4f3202bc013008a099474a8b291d260494ae5405581c6246c0bc4047806200ac9c180130f9e18cc3c2875900060024009800b045e011c808804520ee24da026c9a9048900de17a90e88063015401b80310442000c3e0805713660132018c055006200ac08f80030f9e18cc3be873300b2584c089950709c6311202cc031001218b402a80170036198c02c82990b610166004862d0b0e17cc33189af0b76097499682990501015601b8185009b00c4015804d00e6047c82a404d806200ac08f80731c5207d46fb4037806200ac08f8009009a18cc3c1802119ea199c6918037216a07740b9404d805600c408f87ce806300c41c387ef005602c43c287590f06199c3be8107002e000c04c80a900b201cc288952d0262079a023d01102f500c6018802b0012008405887830cce041c0238cf51a4600dc85a404781621df43af81070326545c5b4403796de348c16a8cd88063041c001815280570044004801700e6011c02686310efa00ac01880372a5a2ef201bc009002218c446489571ae100c60088003006d00ae00480110056011c02680310c610136023800300220162023c01100e6175c2ea8e80805700ac1c382ef2ba24d8c2a0801101621df43998047009a041c0018058809b005c058877b0e7a041c008800912ae022c0398d63043e089c6b9404780e62e845d79623172900de0908c108057000c0088107005601345fd4031802e00dc4ab8ba080574f345fd40178056005c00880310006189430f808f00f618c43be8c3103c6317c3af90cc806300ac018801700225b94023404d8136345a023c02b0062005c00890110c661df439980471bee25ac03940478c661df439980470b221382023c23703162e52015c61f0c4a00ac0ac4031802e004430f8e2d002e004471480310c661df431280030056001c2ea80471d4602fc7c7404784aa2e9a018c0030062061c015c017002200aa018c017005f00447144017802e00bc01886330efa1b7c3138047023e0bf4117800b1a0601e47144047805e00c4313811f00063112018c627005e047c00480170c4a000c02386330f06199c01895bf008a305461a90b505aa2d3a018c02f0c4e047c3128017008e18cc3be86df009a3a4c01085cb03e201e4018404d805e189c08f891b009a39446868079163d01360178627023e246c02380170c661df402687330cd25274b11811300e6016c02a89cf00f22b6202ac77b0dd2235402a405b8c4a05cc03c80e280ab1e143ac828503ca12ec3c186670efa1b7c0bb81f126261d745b7404d8c661df436f81f11bee01e467a4047802e00bc001861f0c4e047c740905b00f2348a018c0170c3e01cc20c8248805f187c313802f1966330c653861f0c4e331c30f8627197218940fc901b199900be30f862503f2005c01782651c023a7c09d8e96805f187c0178031009a011c02a8b1b00f2341a02ac7990049014e002957e809b187c023802f2c4e0092023c0310c3e005c71180470c3e39cc270861f1be6184c39b87330e421d4c23e86a908ca150429b40318c3e00c472b40479be60f9473440318c3e18940fc8031008e01cc0418dfa808f187c74140318c3e39f2017c61f0c4a07e4001804518b2312c03d8c77203630ea00bc61f107d001600294e70012009400286250be619341d68379001a11e402f807101a20a0c95c80090006005c1008c05005e014c6f9402f9a5e4ebc6898a5500622b0200bc6250be619341bc800d00be)))) (q (q (ReplayFast.packedGroup 6 0x8605180030316006e00680050131004e04c93ef001a01da002c011000a00840408003010600940008029006201e2002c011001a004c002805302721a9c000814b005e006c023967902863c1a017c00302c60664769401380220034001803700da01ec05d8163008a004c16a802e806f00dc008800d00aa013409080d101560b54028804905f90136006804d017e000411b82fd0dce013c14e4051846e0002026c03700aa12ec02680a900ea24fc057404d80aa00dc0068001046e014402640558022006a028c1ef013a12ec16a890b02a6011a026c04d000100de008800d000603ec07b80e301a6014401b80f080a303cc00180f7034e063c07f402380460152027c05b07ca034a026c2fb015204c477c808a806f041c09280d28037006c06480a101da0634056401b801a01f2009c0a7008900360018037001a006c0278071002605e4ae8804d135e01cc00b932d0096021c0b28401053214a40dd404b931e0072009c00d003601c40008179009a439c02c8237028a3c22006c00d24f2023c08b8013009e01440bc83610bb61e54025408f801a0144009804f006e0444b488409011e012c04bc17906b9012e2b196c10096123ca49408f86b65a340a44013801a49e40288587020a1894147816900660f3c3ea400d80a2185404785f3001a193424883550025023e0278da9092205e40094051809e000c000807100a2047c04b807a80a3013c0a58037000201c402880bb01ee0b5409d4051846e05e4b108f5c809f0004038804f046e0bf4028837900a605d4afc86c10bf20304096816502fa12ba028c6e50e720144000808f013659dc0424051800201c4027823705fa00dc0008071046e1b9c028829c814f059c03d404f806e00040018127016203dc022807b2036052c09c8058806f05e40098037009e49e41ae8361058617840a6801d02fe23040bd80c707fa5972027c179006e004c30d82e905ee01540bf804d02f602542f0803306be26bc331820507fa263402740a3800602ea038c0710022028a038c0fb0002000c03680af07ca01c204bc23705fa1b8c0bc874f022a03f42cc408990fe0152039c28d2011004e0bb801302fd013e0b896be803b05e40c140078022000c0038059000e000400e80a3046e54643738145053900d61af835d0bc2186c0bf400783620044a738351000600742b38089032e08144308101278a52243cf81a106060424a5181af07d21b040c09181049e121405e804f000e43cc9018fdd22de1c6c95992852cb606f40678072800f000c04b8135297e596c00d80351ea63c2c0038fc704d63ec47a882970ed1001e00392051eda45c204bcf69000e43d2044c1b129ce0d44001801d026643fc04490f30cfe43d4120824b1ed243e4077865c811310c40c490f9224e43d200ec003003a00443d240498d9e022200ec8610342044cb938205003a160407480a7003646cc02481b3295e025c0ec80db02b2539c2d840db840a1604abd886107560d44295909707b5025e0899727009208140d994af003a16048d996f529120d4401283d30002025c06d81551f4e16447ce40db9efa16447c44097822605840ab80f50b2244a200ec113040a06ccb9381db01b60074a4483b7012e0d4413a80e70326127c25481a90a55036e43081a0803b044c10281b3003a0094a5797270092036c2ba81950a56004402481130366067c1ba815f016e12a40d4c22b08b9067e024938b27c6029c163885d04f5065610281b3003a52bcb9383ab0092056200ed72706a252640d8879f0aea5584053822b0039064eb939369040a06cc0ed81f701d221842a5418f8f3200920c6c1a90049062e0c5801100b1062e022839d00da01ec16a80f702c612ec017c02f1e324c3476640078842001a0c4c41f000d061e1fb8006830b174c00340558a7201520c1c53b00a905fe29e805482fb11bc02a417b8a9e01520bcc18500a905de26d8054818f137402a40bd818e02f20bac1fb02f904be008812e816b0044108400b816a002a0b9c3af03d905be099816e817b02f40e24169803225120b3c4bb01ed00be06a800300c2058c05d81ef0d4e00bcb29905682a717cc312805f0c9a15041b2856f22060e9209dc0470296011409d90b51e2243ba078c0f701e2054c17f86df2ce603b20b2c55900a9021e2ad805480e302bc04387b3108500060008070805300040144163800208620acc001033d0096000802482a700040ea40878002021a0a5c00103f1051600082128287000413341118002044209dc00114210146000805081fb000407e413780024292098c0010f6d049e0008c58824300046be411f80023632083c0011bd503fe0008ca681f700045cd40f7800230ea079c0011be503c60008d5081db000470940e380023802069c001161503460008b2c8193000459f40bf80022ae205dc001183502e60008c04816700045f640b18002312a057c001175502b60008bd2815700045e140a980022e0a051c00117ad02860008e9e8137000470b4099800234ca047c0011ced02160008e4c8107000467c408180022dc203ec0011a5d01e60008d0680ef00045a1407580022eda036c00116a501860008ad280b7000458d40318a2600c202cc0011909012e1ab91c4803f5b9c02a401388e20152000c01300020162009c0130319002e0648060801314dc02a40018002) (ReplayFast.packedGroup 6 0x7cc01194fe8003000c00880450032006c03e84f9003a007c033807129fe0004398401f80060044022807d09f207cc00f8c3f0042008e39d87330e061d4c80b854111a2020a010c003002201f427c801f09c630fa00fc04503e605040b586950d2e1ccc38094ff0f222d2200ecc4918ae55d402c4019803e007400d8011000600940898029002e2bdc00c805b005600fc08e869100d90066014801715ee006405a80290006005c0f98bf717f205040608541013a02b4773401f803a000c0898029034a00645ec401d8036000c0898029024600740d280191915007600d81230006044c00e89a50032341200ec01b024601c40088003004a01f427c801703e6046c089802915ee007400f805b01862c3a00fc01919dd00760088003004a048c03881f30236044c142875100022c3c00c8cfc803701f427c8003027e006c01094fb024a272caa38021000604fc03e84f907ca08d411b872e8037007403e84f90036044c0528003027e004400b94fb04ca296425d82ff0dca4ec42a0804a803b000c09f801114fa29bc548893b0226269400dc0a5003300440358179015a021200ac1f3074e26b2007c093000e1ff416280af036e00ec2be400b8a260092004c00f0015001e039800700b6022c1f480088027074c0314009801601cc03c800700b6022c05e80a70aee00240508b8d04da03ac2df80610d42185c011400780f201cc003808b0aee005410181fd0b0e1ee400985b92686007200ac091012a060a009c00b0b0e006c00180730f7201042dc82231f0e0f0a003c0070a4e01e2003c079011e000c0398007004e00640ce9405002602dc05c8191021609ec2d7804e8027023ca06801e800f161c03c8003011e02ec03981e5002a01fc003844708a25c6487385b90d420334001859d0faa176401880c71dc23cd479d8ebf00723d0a003c00b002a01fc03c801b275e000c05d84f903ca028c058845d07ea001c05993650be6017c09480e5048e01ec2a0805d06ca044c009856d0ea61b7c39982ff09c600b409f40138016006c00184f90026296c02288c701961cfc2798cb6800f000c01880c70016006c0018f311de23c64034800705aa56c2018c0030062004a00ac003010e04d4b09800b00f2073c040809b0356000c00d8073002a0fc40bc868e802b002c001813500364ebc039845d081200cc12c93650b7601242ec8117014a005467d404f82060234b09404180e6161c0e44031809e01145e28ea10f221bec4638a94805b01c46168c4909760102009c07704c900360188b1c801700a4005800302a2053c06280ab005a004c0398261033a09e2005c00d0006002c03a813f18b631e45f7814122f2171464140758016003403a8a9d04ae2a9a03ac00b00ea002cb4e96271969003600680030256002c7238aa32c4e31fa03ac07509f2000c712804318b5031e034815b097630f46f696271be9030608c9016813302a420a404981320122046c10f021a1872000c08d0001001e00380de817f001ca0e40bd800e504a05dc0072e3902e6003815d000102de003812f000102d600381d68167000400380b48163001cb2540af800e0382056c0f9000102ae00380d48153001c2b140a7800e1d22051c007265902860038aaa813b001c4da409b800e292204cc0072d81023e00396ea811754dc0004089ad4e0002043c0072161021600395ec810721dc0004081800e4f4203ed53f000101ee9b7800080f3506c00040778a46000203ac641000101ce310800080cf001c0334071800e022a036c007157d018e003839880c3001c104405b800e083202cc007183101560038c1c80a7001c5ed4051800e2412027c0071afd01360318000804300844e64049800e51aa023c179011100fe09f811d1006069201bc0070726158c06c402b958a0086003808b006209940f78029000600841068133034a3b62010c007000200dc001802b0062187c045826503de00a4010820d15ee030c09f402b800e0004018803701160994010803f2a7e13e4023802b046e278a023c00103de0bf437086e506ca1d648578876806f00a465a803104ca0084539879903d500c6003808b0022000c6268e4b14e6066c16a8bac805f000429196a7016e13344454009a686103c1e68008805315c4000402194ca001c000808b000630fc4628e250dbe187c008953f04ca13e4453401b86920002003c00106a2000c003800b02dd004e31d8000801755b4000400780024e24000801b040a52642938001000e547431d86152b36006c005801320520ebc04b40138002006c003863b0c2a01fc0bc82770002001c31d86150036002cacd81fb076649340a38704800f008468a8d09000e02940098c928037006c3cf9492803705e41da83bb057a00042b8956d27c5001e0018007003630f2003c0012712000c626800100060a7c00394e718fd001e0008003000e06c40228029203631e2014c00100060d44ab68c5a800f0004a4c80070a4d00960d180448043566c000401ba7120002009c0010282526427c8123118e1a54375816b28ee0c72006d51d00010016283850104c9000600080050006003400d80b904e602cc09380010006006c030800d002e02c400295e30a8253f4012400d8026003404c4013800604cc0018013026e14a441f8ee28027001c002c021000300140148001028a004a014c0050109)) (q (ReplayFast.packedGroup 4 0xc549d7800b22d218148d640118036001403b801f002a0c549d78001001645fa002c01f002a0c549d78007001a00040228005009202bc64180551e5e00448c1800b8282316a002c00b000a30fa00dc01b003f000400687a5022600760358c068037005418a93af000e00046418c7f18b6027c0a08187230602648cc4015800200a45f740118c0a180c00a400d8022000c006800118f23134000800d0036007c2e2801d011231fa00fc00d0002006c00f80210047140462d402180ee3d1a00fc001001a0076022851316aa015416a954b2c29006e001800d000231340068001045a000c0c2801b07de3b9200dc18500ae3cca00cc0030052014c0a0806680230034000829e801b00340008011005232d2008d1b1001a00040148cba801b0004006807100a2019c0a08501118e1a54375873f02d605b49b98f8109ea13dc0e080d7056612540dc86f506dd003600082ff0022003428080dd0a261b8c3a78e630002013473a8e6b10322ee2006c01100020bfc36e86e91c4a5b8c9b98005011634241b2800d0c2a025a008c0010022389417f86dd0dd205049b987a31a120d9458e801782f200d2008c03d05fd000603e84f900360064000801129f601c2008c011002e010c1324017802e01ba000c019003600440148003008a00040298be117be) (q (ReplayFast.packedGroup 3 0x1bb468486fd00e201acad28016800f00340028123000232d471287a526e634241b28016800b00140068001000e0d9408987a5180e0074047940d008d001e00a800506ca00340898001062a1e9460381090016320c62d8141000e31fc03580010022022c03b861523560d6c004800f22ae16848d64011830e027c0e891990af6019433f91a51f2a08cc8c74007800200343d28c070226001c035400580020014005c023189900160008015003600140458c830c2a0c54017801f000e00440548173002602fc0e9848f286a0b1c01b8077062a4ebc005930923564c2c94f929124e6126400c813d05b20b5410d400b80ee) (ReplayFast.packedGroup 1 0x1000a000c09f8a73153a298c1f2954f13e100160018029000a003400087a5000e003409180010226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32546 : (runProg 6 (evenMask 217) (s32546,get4 s32546 0) p32546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h106 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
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
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s32546 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4086 u107 107),Z6864,(R u1 Z4 1)⟩,⟨Z798,(R (R Z4791 u45 45) u76 76),(R Z7444 u28 28),Z798⟩,⟨Z1789,(R Z5335 u29 29),Z1789,Z1789⟩,⟨(R Z2876 u120 120),(R Z5736 u102 102),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4303 u120 120),(R Z6992 u28 28),(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z4875 u63 63) u76 76) u107 107),Z7640,(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5415 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3382,(R (R (R Z5825 u45 45) u114 114) u120 120),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R Z7136 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5001 u63 63),Z7831,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2246,(R (R Z5544 u29 29) u106 106),Z2246,Z2246⟩,⟨Z3618,(R u61 (R Z6311 u28 28) 61),Z3618,Z3618⟩⟩,⟨⟨Z631,(R (R Z4647 u45 45) u63 63),Z7262,Z631⟩,⟨Z1588,(R (R Z5244 u86 86) u120 120),Z1588,Z1588⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5638 u114 114),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3861,Z6752,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4211 u86 86) u102 102),Z6893,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4815 u29 29) u76 76) u102 102),Z7482,(R u65 Z845 65)⟩,⟨Z1822,(R Z5353 u106 106),Z1822,Z1822⟩,⟨(R u121 Z3046 121),(R (R (R Z5758 u106 106) u107 107) u120 120),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,Z4342,(R Z7043 u28 28),Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4896 u76 76),Z7729,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z5444 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3449,(R (R Z5851 u63 63) u120 120),Z3449,Z3449⟩⟩,⟨⟨Z455,Z4506,(R Z7178 u28 28),Z455⟩,⟨(R (R Z1367 u25 25) u59 59),(R (R Z5026 u107 107) u120 120),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2262,(R (R Z5572 u29 29) u114 114),Z2262,Z2262⟩,⟨Z3675,(R u61 (R Z6543 u28 28) 61),Z3675,Z3675⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4691 u63 63) u114 114),Z7283,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5269 u45 45) u86 86) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R (R Z5664 u45 45) u106 106),Z2620,Z2620⟩,⟨(R Z3974 u76 76),Z6782,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u86 86),(R Z6915 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R Z4832 u76 76) u114 114),(R Z7523 u28 28),(R u84 Z892 84)⟩,⟨Z1838,(R (R Z5374 u45 45) u106 106),Z1838,Z1838⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5778 u63 63) u106 106) u114 114),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4384 u29 29) u106 106),Z7071,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z4940,(R (R Z7757 u28 28) u116 116),(R u71 Z1167 71)⟩,⟨Z2047,(R (R Z5485 u45 45) u120 120),Z2047,Z2047⟩,⟨Z3517,(R u61 Z6019 61),Z3517,Z3517⟩⟩,⟨⟨Z503,(R Z4564 u106 106),Z7203,Z503⟩,⟨(R u84 Z1422 84),(R (R Z5055 u63 63) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,(R Z5595 u120 120),Z2401,Z2401⟩,⟨Z3719,(R u61 Z6675 61),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4734 u76 76) u86 86),Z7337,(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5290 u45 45) u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R (R Z5684 u45 45) u120 120),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z4011 u76 76) u106 106),Z6813,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4276 u106 106),(R Z6957 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z4857 u76 76) u102 102),(R Z7596 u28 28),Z969⟩,⟨(R Z1869 u116 116),(R Z5392 u45 45),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3325,(R Z5800 u107 107),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z344 7),Z4424,(R Z7108 u28 28),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),(R (R Z4971 u29 29) u45 45),Z7799,(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R Z5524 u29 29) u45 45),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3566,(R u61 Z6151 61),Z3566,Z3566⟩⟩,⟨⟨Z557,(R Z4602 u107 107),(R Z7236 u116 116),Z557⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5219 u86 86) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R (R Z5616 u63 63) u106 106),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3778,Z6732,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4773 u76 76) u86 86) u102 102),Z7407,(R u71 Z751 71)⟩,⟨Z1724,(R Z5318 u107 107),Z1724,Z1724⟩,⟨(R u118 (R u117 Z2755 117) 118),(R (R (R Z5709 u45 45) u102 102) u106 106),(R u118 (R u117 Z2755 117) 118),(R u118 (R u117 Z2755 117) 118)⟩,⟨(R Z4044 u76 76),(R Z6843 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4102,Z6869,(R u1 Z13 1)⟩,⟨(R Z805 u76 76),(R (R Z4796 u76 76) u120 120),(R Z7449 u28 28),(R Z805 u76 76)⟩,⟨Z1794,Z5340,Z1794,Z1794⟩,⟨Z2897,(R (R Z5741 u102 102) u114 114),Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4308,(R Z6996 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z4881 u45 45) u76 76),(R Z7647 u28 28),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u7 Z1984 7),(R (R Z5420 u29 29) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3390,(R Z5830 u45 45),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R Z4467 u63 63),(R Z7150 u116 116),(R u65 Z427 65)⟩,⟨Z1322,(R (R Z5009 u102 102) u120 120),(R Z7849 u116 116),Z1322⟩,⟨Z2250,(R (R (R Z5550 u29 29) u63 63) u106 106),Z2250,Z2250⟩,⟨Z3644,(R u61 Z6371 61),Z3644,Z3644⟩⟩,⟨⟨Z641,Z4666,Z7266,Z641⟩,⟨Z1594,(R (R Z5249 u86 86) u107 107),Z1594,Z1594⟩,⟨(R u121 Z2547 121),(R Z5644 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,Z6756,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4218 u86 86) u107 107),Z6897,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4819 u29 29) u76 76),(R Z7502 u28 28),(R u65 Z854 65)⟩,⟨Z1826,Z5358,Z1826,Z1826⟩,⟨(R u121 Z3059 121),(R (R (R Z5762 u45 45) u106 106) u114 114),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4352,Z7049,(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z4903 u63 63) u76 76),(R Z7741 u28 28),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R (R Z5464 u106 106) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3456,(R (R Z5860 u114 114) u120 120),Z3456,Z3456⟩⟩,⟨⟨Z461,(R Z4528 u102 102),Z7188,Z461⟩,⟨Z1374,(R Z5036 u114 114),Z1374,Z1374⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5578 u29 29) u120 120),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3690,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z679,(R Z4700 u120 120),Z7287,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5274 u86 86) u106 106) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z5670 u106 106),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨(R Z3986 u76 76),Z6786,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4258 u29 29),Z6925,(R u65 Z62 65)⟩,⟨Z932,(R (R Z4837 u63 63) u76 76),Z7535,Z932⟩,⟨Z1848,(R (R Z5379 u106 106) u120 120),Z1848,Z1848⟩,⟨Z3257,(R (R Z5786 u106 106) u120 120),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z332 71),(R Z4396 u29 29),Z7076,(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z4944 u45 45),(R Z7763 u28 28),(R u71 Z1174 71)⟩,⟨Z2055,(R Z5500 u120 120),Z2055,Z2055⟩,⟨Z3524,(R u61 Z6043 61),Z3524,Z3524⟩⟩,⟨⟨Z515,(R Z4571 u106 106),Z7211,Z515⟩,⟨(R u84 Z1429 84),(R (R Z5198 u86 86) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z5600 u45 45) u102 102),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3753,(R (R u61 Z6703 61) u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z722 7),(R Z4738 u76 76),(R Z7354 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5301 u86 86) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z5691,Z2669,Z2669⟩,⟨(R (R Z4018 u45 45) u76 76),Z6822,(R (R Z4018 u45 45) u76 76),(R (R Z4018 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4281 u45 45),Z6971,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z4861 u76 76) u106 106),(R Z7616 u116 116),(R u84 Z1001 84)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5397 u114 114),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3337,(R (R Z5805 u107 107) u114 114),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),(R Z4432 u106 106),Z7117,(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R (R Z4978 u29 29) u63 63),Z7809,(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5529 u29 29) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3572,(R u61 Z6183 61),Z3572,Z3572⟩⟩,⟨⟨Z568,(R (R Z4612 u107 107) u120 120),Z7244,Z568⟩,⟨Z1559,(R (R (R Z5224 u29 29) u86 86) u102 102),Z1559,Z1559⟩,⟨Z2463,(R Z5620 u107 107),Z2463,Z2463⟩,⟨Z3789,(R Z6738 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z768,(R (R Z4777 u76 76) u86 86),Z7416,Z768⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),Z5322,(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R u117 Z2764 117),(R (R (R Z5714 u102 102) u106 106) u120 120),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨(R Z4056 u86 86),(R Z6847 u28 28),(R Z4056 u86 86),(R Z4056 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4120 u63 63),Z6878,(R u1 Z17 1)⟩,⟨(R Z809 u76 76),(R (R Z4803 u76 76) u106 106),Z7457,(R Z809 u76 76)⟩,⟨Z1814,(R Z5344 u45 45),Z1814,Z1814⟩,⟨(R u121 Z2955 121),(R (R Z5746 u63 63) u102 102),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u29 29),Z7017,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u86 86),(R (R Z4886 u76 76) u120 120),(R Z7683 u116 116),(R Z1070 u86 86)⟩,⟨(R u7 Z1992 7),(R Z5429 u29 29),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3427,(R (R Z5837 u45 45) u63 63),Z3427,Z3427⟩⟩,⟨⟨Z436,(R Z4478 u107 107),(R Z7156 u116 116),Z436⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5013 u45 45) u106 106),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2254,(R (R (R Z5556 u29 29) u107 107) u120 120),Z2254,Z2254⟩,⟨Z3658,(R u61 (R Z6455 u28 28) 61),Z3658,Z3658⟩⟩,⟨⟨Z649,(R Z4676 u114 114),Z7272,Z649⟩,⟨Z1600,(R (R (R Z5258 u86 86) u102 102) u106 106),Z1600,Z1600⟩,⟨Z2576,(R Z5652 u63 63),Z2576,Z2576⟩,⟨(R Z3895 u76 76),Z6760,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4228 u86 86),Z6905,(R u65 Z33 65)⟩,⟨Z869,(R (R Z4824 u29 29) u76 76),Z7509,Z869⟩,⟨Z1830,(R (R Z5365 u45 45) u102 102),Z1830,Z1830⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5768 u106 106) u114 114),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4364,Z7056,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z4927 u86 86) u106 106),(R (R Z7746 u28 28) u116 116),(R u7 Z1145 7)⟩,⟨Z2030,(R (R Z5470 u106 106) u120 120),Z2030,Z2030⟩,⟨Z3472,(R (R Z5867 u63 63) u120 120),Z3472,Z3472⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4544 u102 102) u120 120),Z7193,(R (R Z488 u76 76) u106 106)⟩,⟨Z1385,(R Z5042 u114 114),Z1385,Z1385⟩,⟨Z2332,(R (R (R Z5585 u29 29) u63 63) u120 120),Z2332,Z2332⟩,⟨Z3707,(R u61 Z6611 61),Z3707,Z3707⟩⟩,⟨⟨(R Z700 u110 110),(R Z4706 u63 63),Z7295,(R Z700 u110 110)⟩,⟨Z1649,(R (R (R Z5279 u86 86) u107 107) u114 114),Z1649,Z1649⟩,⟨Z2656,(R (R Z5674 u107 107) u114 114),Z2656,Z2656⟩,⟨(R (R Z3994 u29 29) u76 76),(R Z6796 u28 28),(R (R Z3994 u29 29) u76 76),(R (R Z3994 u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4264,(R Z6936 u28 28),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4842 u76 76),Z7549,(R Z941 u20 20)⟩,⟨Z1855,(R Z5383 u107 107),Z1855,Z1855⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z5790 u45 45) u107 107) u114 114),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4403 u29 29),Z7084,(R u7 Z336 7)⟩,⟨Z1186,(R Z4949 u120 120),(R (R Z7768 u28 28) u116 116),Z1186⟩,⟨(R Z2078 u102 102),(R Z5509 u29 29),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3533,(R u61 Z6079 61),Z3533,Z3533⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4583 u106 106),Z7219,(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1438 84),(R (R Z5205 u86 86) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2430,(R Z5606 u102 102),Z2430,Z2430⟩,⟨Z3758,(R Z6721 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z736 71),(R Z4746 u76 76),(R (R Z7360 u28 28) u116 116),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R (R Z5306 u63 63) u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R Z5696 u114 114),Z2677,Z2677⟩,⟨(R (R Z4026 u76 76) u114 114),(R Z6829 u28 28),(R (R Z4026 u76 76) u114 114),(R (R Z4026 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨Z141,Z4285,Z6977,Z141⟩,⟨(R u84 Z1008 84),(R (R Z4866 u76 76) u106 106),Z7627,(R u84 Z1008 84)⟩,⟨(R u117 Z1914 117),(R Z5402 u63 63),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3353,(R (R Z5810 u63 63) u107 107),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),(R Z4440 u45 45),(R Z7128 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z4988 u120 120),(R Z7821 u116 116),(R u121 Z1276 121)⟩,⟨Z2207,(R (R (R Z5534 u29 29) u45 45) u102 102),Z2207,Z2207⟩,⟨Z3609,(R u61 Z6215 61),Z3609,Z3609⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4625 u45 45) u114 114),(R Z7250 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5233 u29 29) u86 86),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2479 u64 64),(R (R Z5626 u45 45) u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3828,Z6743,Z3828,Z3828⟩⟩,⟨⟨Z775,(R (R (R Z4783 u63 63) u76 76) u86 86),(R Z7421 u116 116),Z775⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5327 u29 29),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R (R Z5722 u102 102) u107 107) u120 120),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,⟨Z4062,Z6853,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4198 u29 29) u86 86),Z6885,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4810 u76 76) u120 120),(R Z7466 u116 116),(R u1 Z817 1)⟩,⟨Z1818,(R Z5349 u120 120),Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z261,Z4322,Z7038,Z261⟩,⟨Z1088,(R (R (R Z4891 u76 76) u114 114) u120 120),(R Z7693 u28 28),Z1088⟩,⟨(R u7 Z1997 7),(R Z5435 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3439,(R (R Z5842 u63 63) u114 114),Z3439,Z3439⟩⟩,⟨⟨Z450,(R Z4490 u114 114),(R Z7168 u116 116),Z450⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z5018 u106 106) u120 120),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2258,(R (R (R Z5563 u29 29) u45 45) u120 120),Z2258,Z2258⟩,⟨Z3668,(R u61 Z6515 61),Z3668,Z3668⟩⟩,⟨⟨Z653,(R Z4686 u114 114),(R Z7276 u116 116),Z653⟩,⟨Z1604,(R (R (R Z5265 u86 86) u102 102) u120 120),Z1604,Z1604⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z5660 u102 102) u120 120),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨(R Z3939 u107 107),(R Z6769 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4243 u86 86) u120 120),Z6910,(R u1 Z37 1)⟩,⟨Z883,(R (R Z4828 u76 76) u106 106),Z7517,Z883⟩,⟨Z1834,(R (R Z5370 u102 102) u120 120),Z1834,Z1834⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5773 u63 63) u106 106),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4376 u29 29),Z7062,(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4935 u86 86),(R Z7751 u28 28),(R u71 Z1158 71)⟩,⟨Z2042,(R Z5479 u107 107),Z2042,Z2042⟩,⟨Z3500,(R u61 Z5971 61),Z3500,Z3500⟩⟩,⟨⟨Z496,(R (R Z4558 u45 45) u106 106),Z7199,Z496⟩,⟨Z1391,(R Z5048 u120 120),Z1391,Z1391⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5589 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3713,(R (R u61 Z6647 61) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4724 u120 120),Z7325,(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1657 u128 128),(R (R (R Z5284 u63 63) u86 86) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2660 u116 116),(R (R Z5679 u63 63) u107 107),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4002 u76 76),(R Z6804 u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u102 102),Z6942,(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4849 u76 76) u102 102) u106 106),(R Z7592 u28 28),(R u84 Z947 84)⟩,⟨(R Z1865 u116 116),(R Z5388 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z3319,(R (R (R Z5795 u45 45) u63 63) u107 107),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4418 u29 29) u63 63),(R Z7097 u28 28),(R u7 Z340 7)⟩,⟨Z1202,(R Z4960 u114 114),Z7791,Z1202⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5515 u29 29) u114 114),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3547,(R u61 Z6111 61),Z3547,Z3547⟩⟩,⟨⟨Z550,(R Z4594 u107 107),Z7224,Z550⟩,⟨Z1490,(R Z5210 u86 86),Z1490,Z1490⟩,⟨Z2441,(R Z5610 u106 106),Z2441,Z2441⟩,⟨Z3762,Z6725,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4768 u76 76) u86 86),Z7383,(R u71 Z745 71)⟩,⟨Z1715,(R Z5313 u29 29),Z1715,Z1715⟩,⟨(R u118 (R u117 Z2748 117) 118),(R Z5701 u63 63),(R u118 (R u117 Z2748 117) 118),(R u118 (R u117 Z2748 117) 118)⟩,⟨(R Z4032 u76 76),(R Z6837 u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4292 u114 114),Z6981,(R Z165 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z7633 u28 28),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R (R Z5407 u63 63) u114 114),Z1931,Z1931⟩,⟨Z3372,(R (R Z5817 u45 45) u114 114),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R Z4447 u114 114),(R Z7132 u28 28),(R u1 Z389 1)⟩,⟨Z1282,(R Z4993 u107 107),(R Z7825 u116 116),Z1282⟩,⟨Z2242,(R (R Z5540 u29 29) u102 102),Z2242,Z2242⟩,⟨Z3614,(R u61 Z6247 61),Z3614,Z3614⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4631 u45 45),(R (R Z7255 u28 28) u116 116),(R (R Z625 u29 29) u45 45)⟩,⟨Z1583,(R (R Z5237 u86 86) u106 106),Z1583,Z1583⟩,⟨Z2489,(R Z5632 u114 114),Z2489,Z2489⟩,⟨Z3854,Z6748,Z3854,Z3854⟩⟩,⟨⟨Z783,(R Z4787 u76 76),Z7439,Z783⟩,⟨Z1779,(R (R Z5331 u29 29) u107 107),Z1779,Z1779⟩,⟨(R u117 Z2865 117),(R (R (R Z5729 u45 45) u102 102) u120 120),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨(R Z4080 u102 102),Z6858,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u45 45),Z6865,(R u1 Z5 1)⟩,⟨Z799,(R Z4792 u76 76),(R Z7445 u28 28),Z799⟩,⟨Z1790,(R (R Z5337 u29 29) u120 120),Z1790,Z1790⟩,⟨Z2884,(R (R Z5737 u63 63) u102 102),Z2884,Z2884⟩⟩,⟨⟨(R Z189 u76 76),(R Z4304 u120 120),(R Z6993 u28 28),(R Z189 u76 76)⟩,⟨Z1023,(R (R (R Z4877 u45 45) u76 76) u114 114),(R Z7641 u116 116),Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5416 u63 63) u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3384,(R (R Z5826 u45 45) u114 114),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),Z4464,Z7145,(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5002 u102 102) u106 106),(R Z7842 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R (R (R Z5545 u29 29) u106 106) u114 114),Z2247,Z2247⟩,⟨Z3619,(R u61 Z6323 61),Z3619,Z3619⟩⟩,⟨⟨Z632,(R Z4651 u114 114),(R Z7263 u116 116),Z632⟩,⟨Z1589,(R Z5245 u86 86),Z1589,Z1589⟩,⟨(R Z2505 u128 128),(R (R Z5640 u114 114) u120 120),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3862,Z6753,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4213 u86 86) u106 106),Z6894,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4816 u29 29) u76 76) u106 106),Z7483,(R u65 Z849 65)⟩,⟨Z1823,(R Z5354 u107 107),Z1823,Z1823⟩,⟨(R u121 Z3048 121),(R (R Z5759 u106 106) u107 107),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z284,(R Z4346 u114 114),Z7046,Z284⟩,⟨Z1129,(R (R Z4897 u63 63) u76 76),(R Z7736 u28 28),Z1129⟩,⟨(R u71 Z2016 71),(R Z5445 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3452,(R (R Z5854 u114 114) u120 120),Z3452,Z3452⟩⟩,⟨⟨Z456,(R Z4510 u63 63),Z7179,Z456⟩,⟨Z1368,(R Z5027 u107 107),Z1368,Z1368⟩,⟨Z2285,(R (R (R Z5574 u29 29) u114 114) u120 120),Z2285,Z2285⟩,⟨Z3677,(R u61 (R Z6551 u28 28) 61),Z3677,Z3677⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4697 u120 120),Z7284,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5270 u86 86) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z5665 u106 106),Z2623,Z2623⟩,⟨(R Z3975 u76 76),(R Z6783 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4251 u63 63) u86 86),Z6916,(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R Z4833 u76 76),(R Z7524 u28 28),(R u84 Z904 84)⟩,⟨Z1839,(R Z5375 u106 106),Z1839,Z1839⟩,⟨Z3254,(R (R Z5780 u106 106) u120 120),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4386 u29 29) u107 107),(R Z7072 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z4941 u102 102),(R Z7759 u28 28),(R u71 Z1169 71)⟩,⟨Z2050,Z5492,Z2050,Z2050⟩,⟨Z3519,(R (R u61 Z6023 61) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z509,(R (R Z4566 u106 106) u114 114),Z7204,Z509⟩,⟨Z1424,(R Z5056 u63 63),Z1424,Z1424⟩,⟨Z2406,Z5596,Z2406,Z2406⟩,⟨Z3722,(R (R u61 Z6683 61) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z716 7),(R Z4735 u76 76),Z7339,(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5296 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z5685 u45 45),Z2665,Z2665⟩,⟨(R (R Z4012 u76 76) u106 106),Z6815,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4278 u107 107),Z6959,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R (R (R Z4858 u63 63) u76 76) u102 102),Z7612,(R u84 Z997 84)⟩,⟨(R Z1870 u116 116),(R (R Z5394 u45 45) u120 120),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3326,(R (R Z5801 u63 63) u107 107),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R Z4426 u102 102),Z7110,(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R (R Z4973 u29 29) u114 114),Z7800,(R u84 Z1225 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z5525 u29 29),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3568,(R u61 Z6155 61),Z3568,Z3568⟩⟩,⟨⟨Z559,(R Z4603 u107 107),(R Z7238 u28 28),Z559⟩,⟨(R Z1499 u125 125),(R Z5220 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2452 u107 107),(R (R Z5617 u45 45) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3780,Z6733,Z3780,Z3780⟩⟩,⟨⟨Z754,(R (R (R Z4774 u76 76) u86 86) u106 106),(R Z7409 u116 116),Z754⟩,⟨Z1726,(R Z5319 u45 45),Z1726,Z1726⟩,⟨(R u117 Z2757 117),(R (R Z5710 u102 102) u106 106),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨(R (R Z4046 u63 63) u76 76),(R Z6844 u28 28),(R (R Z4046 u63 63) u76 76),(R (R Z4046 u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4114,Z6871,(R u1 Z14 1)⟩,⟨(R Z806 u76 76),(R Z4797 u76 76),(R Z7450 u28 28),(R Z806 u76 76)⟩,⟨Z1797,(R Z5341 u102 102),Z1797,Z1797⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R (R Z5742 u63 63) u102 102) u114 114),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4310 u63 63),(R Z6997 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1062 117),(R (R (R Z4882 u45 45) u63 63) u76 76),(R Z7648 u28 28),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),(R (R Z5421 u29 29) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3415,(R (R Z5831 u45 45) u63 63),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),(R Z4472 u102 102),Z7153,(R u65 Z428 65)⟩,⟨Z1328,(R Z5010 u102 102),(R Z7851 u116 116),Z1328⟩,⟨Z2251,(R (R Z5552 u29 29) u107 107),Z2251,Z2251⟩,⟨Z3645,(R u61 (R Z6411 u28 28) 61),Z3645,Z3645⟩⟩,⟨⟨Z644,(R Z4670 u63 63),Z7267,Z644⟩,⟨Z1595,(R (R Z5250 u45 45) u86 86),Z1595,Z1595⟩,⟨(R u121 Z2548 121),Z5645,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,Z6757,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4220 u86 86) u107 107),Z6902,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4820 u29 29) u76 76) u114 114),Z7504,(R u65 Z856 65)⟩,⟨Z1827,(R Z5362 u63 63),Z1827,Z1827⟩,⟨(R Z3069 u107 107),(R (R (R Z5765 u45 45) u106 106) u120 120),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4358 u120 120),Z7050,(R (R Z298 u86 86) u102 102)⟩,⟨(R u7 Z1139 7),(R Z4921 u86 86),(R Z7742 u28 28),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R (R Z5465 u45 45) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3458,(R (R (R Z5861 u63 63) u114 114) u120 120),Z3458,Z3458⟩⟩,⟨⟨Z472,(R (R Z4531 u102 102) u114 114),Z7189,Z472⟩,⟨Z1375,(R Z5039 u120 120),Z1375,Z1375⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5579 u29 29),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3691,(R u61 (R Z6567 u28 28) 61),Z3691,Z3691⟩⟩,⟨⟨Z680,Z4702,(R Z7288 u116 116),Z680⟩,⟨Z1637,(R (R Z5275 u86 86) u106 106),Z1637,Z1637⟩,⟨Z2651,(R (R Z5671 u63 63) u106 106),Z2651,Z2651⟩,⟨(R Z3987 u76 76),Z6789,(R Z3987 u76 76),(R Z3987 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u29 29),Z6926,(R u65 Z63 65)⟩,⟨Z935,(R (R Z4839 u76 76) u106 106),Z7539,Z935⟩,⟨Z1849,(R Z5380 u106 106),Z1849,Z1849⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R (R Z5787 u63 63) u106 106) u120 120),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4398 u29 29) u114 114),Z7078,(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z4945,(R (R Z7764 u28 28) u116 116),(R u71 Z1175 71)⟩,⟨Z2061,Z5501,Z2061,Z2061⟩,⟨Z3528,(R u61 Z6047 61),Z3528,Z3528⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4578 u106 106) u120 120),(R Z7213 u116 116),(R Z540 u76 76)⟩,⟨(R u84 Z1431 84),(R (R Z5200 u45 45) u86 86),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2426 u63 63),(R Z5601 u102 102),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3755,(R (R u61 Z6711 61) u116 116),Z3755,Z3755⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4740 u76 76) u102 102),(R Z7355 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5302 u63 63) u86 86) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z5692 u63 63),Z2671,Z2671⟩,⟨(R (R Z4020 u45 45) u76 76),Z6823,(R (R Z4020 u45 45) u76 76),(R (R Z4020 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4282 u45 45),(R Z6972 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z4862 u76 76) u106 106) u114 114),(R Z7621 u116 116),(R u84 Z1002 84)⟩,⟨Z1908,Z5398,Z1908,Z1908⟩,⟨Z3339,(R (R (R Z5806 u63 63) u107 107) u114 114),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z365 71),(R Z4434 u107 107),(R Z7118 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z4981 u106 106),(R Z7810 u116 116),(R u121 Z1270 121)⟩,⟨Z2194,(R Z5530 u29 29),Z2194,Z2194⟩,⟨Z3574,(R u61 (R Z6195 u28 28) 61),Z3574,Z3574⟩⟩,⟨⟨(R Z569 u28 28),(R Z4614 u107 107),(R Z7246 u116 116),(R Z569 u28 28)⟩,⟨(R Z1574 u29 29),(R (R (R Z5225 u29 29) u86 86) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5622 u107 107) u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3823,Z6739,Z3823,Z3823⟩⟩,⟨⟨Z770,(R (R (R Z4778 u76 76) u86 86) u114 114),Z7417,Z770⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5324 u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z5715 u102 102) u106 106),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z4058,Z6848,Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4191 u86 86),(R Z6879 u116 116),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R Z4806 u76 76),Z7461,(R Z810 u76 76)⟩,⟨(R Z1815 u107 107),Z5345,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2956 121),(R (R Z5750 u102 102) u120 120),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4318,(R Z7020 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4887 u76 76),(R Z7689 u28 28),Z1077⟩,⟨(R u7 Z1993 7),(R (R Z5430 u29 29) u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3428,(R Z5838 u114 114),Z3428,Z3428⟩⟩,⟨⟨Z440,(R Z4481 u45 45),Z7158,Z440⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5014 u106 106),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2255,(R (R Z5557 u29 29) u107 107),Z2255,Z2255⟩,⟨Z3663,(R u61 Z6471 61),Z3663,Z3663⟩⟩,⟨⟨Z650,(R (R Z4681 u114 114) u120 120),Z7273,Z650⟩,⟨Z1601,(R (R (R Z5259 u86 86) u102 102) u107 107),Z1601,Z1601⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R Z5655 u45 45) u102 102),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z3899,Z6761,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4232 u86 86) u114 114),Z6906,(R u65 Z34 65)⟩,⟨Z871,(R (R (R Z4825 u29 29) u63 63) u76 76),(R Z7510 u116 116),Z871⟩,⟨Z1831,(R Z5366 u102 102),Z1831,Z1831⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z5769 u106 106),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4366 u63 63),(R Z7058 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4930 u86 86),(R Z7747 u28 28),(R u7 Z1146 7)⟩,⟨Z2033,(R Z5471 u106 106),Z2033,Z2033⟩,⟨Z3489,(R Z5868 u63 63),Z3489,Z3489⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4546 u102 102),Z7194,(R (R Z489 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5044 u114 114) u120 120),Z1388,Z1388⟩,⟨Z2334,(R (R Z5586 u29 29) u63 63),Z2334,Z2334⟩,⟨Z3708,(R (R u61 Z6623 61) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4707 u63 63),(R Z7297 u28 28),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5280 u86 86) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2657,(R Z5675 u107 107),Z2657,Z2657⟩,⟨(R (R Z3996 u29 29) u76 76),Z6799,(R (R Z3996 u29 29) u76 76),(R (R Z3996 u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4266,Z6939,(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z4844 u76 76),(R Z7550 u116 116),(R Z942 u20 20)⟩,⟨Z1857,(R (R Z5384 u107 107) u114 114),Z1857,Z1857⟩,⟨(R Z3263 u125 125),(R (R Z5791 u45 45) u107 107),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4412 u29 29) u120 120),Z7087,(R u7 Z337 7)⟩,⟨Z1191,Z4950,Z7778,Z1191⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5510 u29 29) u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3534,(R (R u61 Z6095 61) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4586 u63 63) u106 106),Z7220,(R Z545 u107 107)⟩,⟨(R Z1443 u76 76),(R Z5206 u86 86),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2431,(R (R Z5607 u63 63) u102 102),Z2431,Z2431⟩,⟨Z3759,Z6722,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4748 u76 76) u120 120),Z7367,(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R (R Z5310 u86 86) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,(R (R Z5697 u63 63) u114 114),Z2678,Z2678⟩,⟨(R (R Z4027 u76 76) u114 114),Z6832,(R (R Z4027 u76 76) u114 114),(R (R Z4027 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4286,Z6978,(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),(R (R (R Z4867 u63 63) u76 76) u106 106),(R Z7628 u116 116),(R u84 Z1010 84)⟩,⟨(R Z1919 u102 102),(R Z5403 u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3355,(R (R Z5814 u107 107) u120 120),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),Z4442,(R Z7129 u28 28),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z4989,Z7822,(R u121 Z1277 121)⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z5535 u29 29) u102 102),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3610,(R u61 Z6219 61),Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R Z4627 u45 45) u114 114),(R Z7252 u28 28),Z599⟩,⟨Z1580,(R (R (R Z5234 u29 29) u63 63) u86 86),Z1580,Z1580⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5627 u45 45),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3829,Z6744,Z3829,Z3829⟩⟩,⟨⟨Z777,(R Z4784 u76 76),Z7422,Z777⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),(R Z5328 u29 29),(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,⟨(R u117 Z2862 117),(R (R Z5723 u102 102) u107 107),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z4064,(R Z6854 u116 116),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4199 u29 29) u86 86),Z6886,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4811 u76 76),Z7469,(R u1 Z823 1)⟩,⟨Z1819,Z5350,Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R (R Z5754 u106 106) u107 107),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z262,(R Z4330 u106 106),Z7040,Z262⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4892 u76 76) u114 114),(R (R Z7695 u28 28) u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5437 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3441,(R Z5844 u120 120),Z3441,Z3441⟩⟩,⟨⟨Z452,(R Z4491 u114 114),(R Z7170 u116 116),Z452⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5019 u106 106),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2259,(R (R Z5564 u29 29) u45 45),Z2259,Z2259⟩,⟨Z3670,(R (R u61 Z6527 61) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z654,(R Z4687 u114 114),Z7277,Z654⟩,⟨Z1605,(R (R Z5266 u86 86) u102 102),Z1605,Z1605⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5661 u102 102),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3955,Z6776,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4244 u86 86) u120 120),Z6911,(R u1 Z38 1)⟩,⟨Z884,(R (R Z4829 u76 76) u107 107),Z7518,Z884⟩,⟨Z1835,(R Z5371 u102 102),Z1835,Z1835⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5774 u106 106) u114 114),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4380 u29 29) u102 102),Z7064,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z4936 u63 63) u86 86),(R (R Z7752 u28 28) u116 116),(R u71 Z1161 71)⟩,⟨Z2044,(R (R Z5480 u63 63) u107 107),Z2044,Z2044⟩,⟨Z3501,(R u61 Z5987 61),Z3501,Z3501⟩⟩,⟨⟨Z497,(R (R Z4559 u45 45) u106 106),(R Z7200 u116 116),Z497⟩,⟨Z1392,Z5049,Z1392,Z1392⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5590 u45 45),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3715,(R u61 Z6655 61),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4726 u63 63) u120 120),Z7326,(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5285 u45 45) u86 86),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z5680 u45 45),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4004 u76 76),(R Z6808 u28 28),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4272 u102 102),(R Z6949 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R (R Z4852 u76 76) u102 102),(R Z7593 u28 28),(R u84 Z948 84)⟩,⟨Z1866,(R (R Z5389 u63 63) u107 107),Z1866,Z1866⟩,⟨Z3321,(R (R Z5796 u107 107) u114 114),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4419 u29 29) u63 63),Z7100,(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R Z4963 u120 120),(R Z7792 u116 116),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5521 u29 29) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3550,(R u61 (R Z6131 u28 28) 61),Z3550,Z3550⟩⟩,⟨⟨Z551,(R (R Z4598 u107 107) u114 114),(R Z7225 u116 116),Z551⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5211 u86 86) u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2443,(R (R Z5611 u106 106) u114 114),Z2443,Z2443⟩,⟨Z3763,Z6726,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4770 u29 29) u76 76) u86 86),Z7387,(R u71 Z746 71)⟩,⟨Z1717,Z5314,Z1717,Z1717⟩,⟨(R u118 (R u117 Z2749 117) 118),(R Z5705 u120 120),(R u118 (R u117 Z2749 117) 118),(R u118 (R u117 Z2749 117) 118)⟩,⟨(R (R Z4038 u76 76) u120 120),(R Z6839 u28 28),(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4294,Z6988,(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4871 u76 76) u107 107),Z7635,(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,(R Z5409 u120 120),Z1937,Z1937⟩,⟨Z3373,(R (R Z5820 u45 45) u120 120),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R Z7133 u28 28),(R u1 Z392 1)⟩,⟨Z1288,(R Z4994 u45 45),Z7827,Z1288⟩,⟨Z2243,(R (R (R Z5541 u29 29) u63 63) u102 102),Z2243,Z2243⟩,⟨Z3615,(R u61 (R Z6255 u28 28) 61),Z3615,Z3615⟩⟩,⟨⟨Z626,(R (R Z4640 u45 45) u120 120),(R Z7256 u28 28),Z626⟩,⟨Z1584,(R (R Z5238 u86 86) u107 107),Z1584,Z1584⟩,⟨Z2498,(R Z5635 u120 120),Z2498,Z2498⟩,⟨Z3858,Z6749,Z3858,Z3858⟩⟩,⟨⟨Z787,(R (R Z4788 u76 76) u102 102),Z7440,Z787⟩,⟨Z1782,(R (R Z5332 u29 29) u45 45),Z1782,Z1782⟩,⟨(R u117 Z2866 117),(R (R Z5730 u45 45) u102 102),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨(R Z4082 u106 106),Z6859,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4097 u114 114),Z6866,(R u1 Z6 1)⟩,⟨Z800,(R (R Z4793 u76 76) u114 114),(R Z7446 u28 28),Z800⟩,⟨Z1791,(R Z5338 u29 29),Z1791,Z1791⟩,⟨Z2885,(R (R Z5738 u102 102) u114 114),Z2885,Z2885⟩⟩,⟨⟨Z194,Z4306,(R Z6994 u28 28),Z194⟩,⟨(R Z1044 u29 29),(R (R Z4878 u45 45) u76 76),(R Z7644 u28 28),(R Z1044 u29 29)⟩,⟨Z1977,(R Z5417 u63 63),Z1977,Z1977⟩,⟨Z3385,(R (R (R Z5827 u45 45) u63 63) u114 114),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4465 u63 63),Z7146,(R u65 Z422 65)⟩,⟨Z1316,(R Z5005 u102 102),(R Z7844 u116 116),Z1316⟩,⟨Z2248,(R (R (R Z5548 u29 29) u106 106) u120 120),Z2248,Z2248⟩,⟨Z3620,(R u61 Z6335 61),Z3620,Z3620⟩⟩,⟨⟨Z635,Z4654,Z7264,Z635⟩,⟨Z1590,(R (R Z5246 u63 63) u86 86),Z1590,Z1590⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5641 u114 114),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3863,(R Z6754 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4215 u86 86) u106 106),Z6895,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4817 u29 29) u76 76) u107 107),(R Z7484 u116 116),(R u65 Z851 65)⟩,⟨Z1824,(R Z5355 u45 45),Z1824,Z1824⟩,⟨(R u121 Z3055 121),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4348 u114 114),Z7047,(R Z294 u86 86)⟩,⟨(R u7 Z1132 7),(R (R Z4901 u76 76) u120 120),(R Z7737 u28 28),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5452,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3454,(R Z5855 u114 114),Z3454,Z3454⟩⟩,⟨⟨Z459,(R (R Z4514 u102 102) u106 106),Z7181,Z459⟩,⟨Z1372,(R (R Z5030 u45 45) u114 114),Z1372,Z1372⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5575 u29 29) u114 114),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3679,(R u61 (R Z6555 u28 28) 61),Z3679,Z3679⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4698 u120 120),(R Z7285 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5271 u86 86) u106 106) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,(R Z5667 u106 106),Z2632,Z2632⟩,⟨(R Z3976 u76 76),Z6784,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4254,Z6920,(R u1 Z43 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z4835 u76 76) u120 120),(R Z7527 u28 28),(R (R Z915 u86 86) u114 114)⟩,⟨Z1845,(R (R Z5376 u106 106) u114 114),Z1845,Z1845⟩,⟨Z3255,(R Z5781 u106 106),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4388 u29 29) u107 107),Z7074,(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z4942 u106 106),(R (R Z7761 u28 28) u116 116),(R u71 Z1171 71)⟩,⟨Z2052,(R (R Z5496 u114 114) u120 120),Z2052,Z2052⟩,⟨Z3521,(R u61 Z6031 61),Z3521,Z3521⟩⟩,⟨⟨Z512,(R (R Z4567 u106 106) u114 114),(R Z7205 u28 28),Z512⟩,⟨(R u84 Z1425 84),(R Z5196 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2408,(R (R Z5598 u102 102) u106 106),Z2408,Z2408⟩,⟨Z3724,(R u61 Z6691 61),Z3724,Z3724⟩⟩,⟨⟨(R u7 Z719 7),(R Z4736 u76 76),Z7347,(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5297 u63 63) u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R (R Z5686 u45 45) u63 63),Z2667,Z2667⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z6816 u116 116),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4279 u107 107),Z6964,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R (R (R Z4859 u76 76) u106 106) u107 107),Z7613,(R u84 Z998 84)⟩,⟨Z1871,(R Z5395 u45 45),Z1871,Z1871⟩,⟨Z3333,(R (R Z5802 u107 107) u114 114),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),(R Z4428 u102 102),Z7113,(R u71 Z362 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z4976 u29 29) u120 120),(R Z7801 u116 116),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R Z5526 u29 29) u114 114),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3569,(R (R u61 Z6163 61) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z561,(R Z4604 u107 107),Z7241,Z561⟩,⟨Z1553,(R (R Z5221 u63 63) u86 86),Z1553,Z1553⟩,⟨(R Z2453 u107 107),(R Z5618 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3782,Z6735,Z3782,Z3782⟩⟩,⟨⟨Z758,(R (R (R Z4775 u76 76) u86 86) u107 107),Z7412,Z758⟩,⟨Z1729,Z5320,Z1729,Z1729⟩,⟨(R u117 Z2758 117),(R (R (R Z5711 u102 102) u106 106) u114 114),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨(R (R Z4048 u63 63) u76 76),(R Z6845 u28 28),(R (R Z4048 u63 63) u76 76),(R (R Z4048 u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,Z6874,(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R (R Z4798 u63 63) u76 76),(R (R Z7451 u28 28) u116 116),(R Z807 u76 76)⟩,⟨Z1803,(R Z5342 u106 106),Z1803,Z1803⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5744 u102 102) u120 120),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u63 63),(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4883 u76 76) u114 114),(R (R Z7650 u28 28) u116 116),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),(R Z5424 u29 29),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3422,(R (R Z5835 u45 45) u120 120),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R Z4474 u106 106),Z7154,(R u65 Z430 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5011 u63 63) u102 102),(R Z7852 u116 116),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2252,(R (R (R Z5553 u29 29) u107 107) u114 114),Z2252,Z2252⟩,⟨Z3647,(R u61 Z6435 61),Z3647,Z3647⟩⟩,⟨⟨Z646,(R Z4674 u114 114),Z7269,Z646⟩,⟨Z1597,(R Z5256 u86 86),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5650 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3875,Z6758,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4223 u45 45) u86 86),Z6903,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4821 u29 29) u76 76),Z7507,Z859⟩,⟨Z1828,(R (R Z5363 u102 102) u106 106),Z1828,Z1828⟩,⟨Z3071,(R (R Z5766 u45 45) u106 106),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4360 u120 120),(R Z7051 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4925 u86 86),(R Z7743 u28 28),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z5466 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3469,(R (R Z5862 u63 63) u114 114),Z3469,Z3469⟩⟩,⟨⟨Z483,(R (R Z4532 u102 102) u114 114),Z7191,Z483⟩,⟨Z1378,Z5040,Z1378,Z1378⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5580 u29 29) u63 63),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3694,(R u61 Z6587 61),Z3694,Z3694⟩⟩,⟨⟨Z683,Z4703,Z7289,Z683⟩,⟨Z1638,(R (R (R Z5276 u63 63) u86 86) u106 106),Z1638,Z1638⟩,⟨Z2652,(R (R Z5672 u45 45) u107 107),Z2652,Z2652⟩,⟨(R Z3988 u76 76),Z6790,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4262,Z6928,(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R Z4840 u76 76) u107 107),Z7541,(R Z938 u20 20)⟩,⟨Z1851,(R (R Z5381 u63 63) u106 106),Z1851,Z1851⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z5788 u63 63) u106 106),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4399 u29 29) u114 114),Z7079,Z334⟩,⟨Z1182,(R Z4946 u114 114),(R Z7765 u28 28),Z1182⟩,⟨Z2074,(R Z5506 u120 120),Z2074,Z2074⟩,⟨Z3530,(R u61 Z6059 61),Z3530,Z3530⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4579 u106 106) u120 120),(R Z7217 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1433,(R Z5201 u86 86),Z1433,Z1433⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z5602 u102 102) u114 114),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3756,Z6714,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4741 u76 76) u106 106),(R Z7356 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R Z5304 u86 86) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,(R Z5693 u114 114),Z2672,Z2672⟩,⟨(R Z4022 u76 76),Z6826,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4283 u45 45),Z6975,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4863 u76 76) u106 106),Z7622,(R u84 Z1004 84)⟩,⟨(R u117 Z1909 117),(R Z5400 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3351,(R (R Z5808 u107 107) u120 120),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4436 u107 107),Z7120,(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z4983 u45 45),(R Z7813 u116 116),(R u121 Z1271 121)⟩,⟨Z2196,(R (R Z5531 u29 29) u63 63),Z2196,Z2196⟩,⟨Z3575,(R u61 Z6199 61),Z3575,Z3575⟩⟩,⟨⟨(R Z570 u28 28),(R Z4616 u107 107),(R Z7248 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1576 u29 29) u63 63),(R (R (R Z5227 u29 29) u45 45) u86 86),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5623 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3825,Z6740,Z3825,Z3825⟩⟩,⟨⟨Z771,(R (R (R Z4781 u76 76) u86 86) u120 120),Z7418,Z771⟩,⟨(R (R Z1761 u102 102) u114 114),Z5325,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2825,(R (R (R Z5716 u63 63) u102 102) u106 106),Z2825,Z2825⟩,⟨Z4059,Z6850,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4192 u86 86),(R Z6881 u116 116),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4807 u76 76) u114 114),Z7463,Z811⟩,⟨(R Z1816 u107 107),(R Z5346 u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2957 121),(R (R (R Z5751 u63 63) u102 102) u120 120),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4320,(R Z7032 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z4888 u63 63) u76 76),(R Z7690 u28 28),Z1079⟩,⟨(R u7 Z1995 7),Z5431,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3433,(R (R Z5840 u114 114) u120 120),Z3433,Z3433⟩⟩,⟨⟨Z444,(R Z4483 u45 45),(R Z7161 u116 116),Z444⟩,⟨Z1341,(R (R Z5015 u106 106) u114 114),Z1341,Z1341⟩,⟨Z2256,(R (R (R Z5558 u29 29) u63 63) u107 107),Z2256,Z2256⟩,⟨Z3665,(R (R u61 Z6487 61) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z651,(R (R Z4682 u114 114) u120 120),Z7274,Z651⟩,⟨Z1602,(R (R (R Z5260 u45 45) u86 86) u102 102),Z1602,Z1602⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z5657 u102 102) u114 114),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨(R Z3919 u29 29),(R Z6762 u116 116),(R Z3919 u29 29),(R Z3919 u29 29)⟩⟩⟩,⟨⟨⟨Z35,(R Z4234 u86 86),(R Z6907 u28 28),Z35⟩,⟨Z873,(R Z4826 u76 76),(R Z7512 u28 28),Z873⟩,⟨Z1832,(R (R Z5367 u102 102) u114 114),Z1832,Z1832⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5771 u106 106) u120 120),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4370 u29 29),Z7059,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z4931 u86 86) u114 114),(R Z7749 u28 28),(R u7 Z1148 7)⟩,⟨Z2038,(R (R Z5472 u63 63) u106 106),Z2038,Z2038⟩,⟨Z3491,(R (R Z5872 u63 63) u120 120),Z3491,Z3491⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4554 u106 106) u107 107),Z7195,(R (R Z490 u76 76) u106 106)⟩,⟨Z1389,(R Z5045 u114 114),Z1389,Z1389⟩,⟨Z2336,(R Z5587 u102 102),Z2336,Z2336⟩,⟨Z3710,(R u61 Z6635 61),Z3710,Z3710⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4708 u63 63),Z7300,(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5282 u86 86) u107 107) u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,(R (R Z5677 u107 107) u120 120),Z2658,Z2658⟩,⟨(R Z3998 u76 76),Z6800,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4267,Z6940,(R u65 Z68 65)⟩,⟨(R u84 Z944 84),(R Z4847 u76 76),(R Z7562 u116 116),(R u84 Z944 84)⟩,⟨Z1859,(R Z5385 u107 107),Z1859,Z1859⟩,⟨Z3317,(R (R (R Z5793 u45 45) u107 107) u120 120),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z4414 u29 29),Z7089,(R u7 Z338 7)⟩,⟨Z1197,(R Z4951 u63 63),Z7779,Z1197⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5511 u29 29) u106 106),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3545,(R u61 Z6103 61),Z3545,Z3545⟩⟩,⟨⟨Z547,(R (R Z4587 u63 63) u106 106),Z7222,Z547⟩,⟨Z1485,(R (R Z5207 u63 63) u86 86),Z1485,Z1485⟩,⟨Z2435,(R (R Z5608 u106 106) u107 107),Z2435,Z2435⟩,⟨Z3760,Z6723,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z740 71),(R Z4749 u76 76),Z7377,(R u71 Z740 71)⟩,⟨Z1706,(R (R (R Z5311 u63 63) u86 86) u120 120),Z1706,Z1706⟩,⟨Z2680,(R Z5699 u120 120),Z2680,Z2680⟩,⟨(R (R Z4028 u76 76) u114 114),Z6833,(R (R Z4028 u76 76) u114 114),(R (R Z4028 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨Z163,Z4287,Z6979,Z163⟩,⟨(R u84 Z1013 84),(R (R (R Z4868 u45 45) u76 76) u107 107),(R Z7630 u116 116),(R u84 Z1013 84)⟩,⟨Z1925,(R (R Z5405 u114 114) u120 120),Z1925,Z1925⟩,⟨Z3357,(R (R (R Z5815 u63 63) u107 107) u120 120),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),Z4444,(R Z7130 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z4990 u63 63),Z7823,(R u121 Z1279 121)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R (R Z5536 u29 29) u102 102) u114 114),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3611,(R (R u61 Z6227 61) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4628 u45 45) u114 114),(R Z7253 u28 28),(R Z621 u45 45)⟩,⟨Z1581,(R Z5235 u86 86),Z1581,Z1581⟩,⟨Z2485,(R (R Z5629 u45 45) u120 120),Z2485,Z2485⟩,⟨Z3830,Z6745,Z3830,Z3830⟩⟩,⟨⟨Z779,(R (R Z4785 u29 29) u76 76),(R Z7424 u28 28),Z779⟩,⟨Z1765,(R (R Z5329 u29 29) u102 102),Z1765,Z1765⟩,⟨(R u117 Z2863 117),(R (R (R Z5724 u63 63) u102 102) u107 107),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z4068 u29 29),Z6856,(R Z4068 u29 29),(R Z4068 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4203 u86 86),Z6889,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4813 u29 29) u76 76),Z7471,(R u65 Z840 65)⟩,⟨Z1820,(R Z5351 u63 63),Z1820,Z1820⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5755 u106 106) u107 107) u114 114),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z267,(R Z4334 u107 107),Z7041,Z267⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4893 u63 63) u76 76) u114 114),Z7723,(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5440 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3443,(R Z5846 u63 63),Z3443,Z3443⟩⟩,⟨⟨Z453,Z4494,Z7173,Z453⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5020 u63 63) u106 106),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2260,(R (R (R Z5565 u29 29) u45 45) u63 63),Z2260,Z2260⟩,⟨Z3672,(R u61 (R Z6535 u28 28) 61),Z3672,Z3672⟩⟩,⟨⟨Z657,(R Z4688 u114 114),Z7278,Z657⟩,⟨Z1606,(R (R (R Z5267 u63 63) u86 86) u102 102),Z1606,Z1606⟩,⟨Z2613,(R (R Z5662 u63 63) u102 102),Z2613,Z2613⟩,⟨Z3967,Z6779,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4246 u86 86),Z6912,(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z4830 u45 45) u76 76),Z7519,(R Z885 u20 20)⟩,⟨Z1836,(R (R Z5372 u63 63) u102 102),Z1836,Z1836⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R (R Z5776 u106 106) u114 114) u120 120),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4382 u29 29) u106 106),Z7069,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z4937,(R Z7753 u28 28),(R u71 Z1163 71)⟩,⟨Z2045,(R (R Z5482 u45 45) u114 114),Z2045,Z2045⟩,⟨Z3503,(R u61 Z6003 61),Z3503,Z3503⟩⟩,⟨⟨Z499,(R Z4562 u106 106),Z7201,Z499⟩,⟨Z1393,(R Z5050 u63 63),Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),Z5591,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3716,(R u61 Z6659 61),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z4730 u63 63),Z7328,(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5286 u45 45) u86 86) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R (R Z5681 u45 45) u114 114),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4008 u76 76) u102 102),Z6811,(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z87,(R Z4274 u106 106),Z6955,Z87⟩,⟨(R u84 Z950 84),(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z7594 u28 28),(R u84 Z950 84)⟩,⟨(R Z1867 u116 116),(R Z5390 u45 45),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3322,(R Z5797 u107 107),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4420 u29 29) u63 63),Z7104,(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R Z4967 u29 29),Z7793,(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R (R Z5522 u29 29) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3563,(R u61 Z6139 61),Z3563,Z3563⟩⟩,⟨⟨Z553,(R (R Z4599 u107 107) u114 114),Z7227,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5212 u86 86) u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z5614 u106 106) u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3764,Z6728,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4771 u76 76) u86 86),(R Z7393 u116 116),(R u71 Z748 71)⟩,⟨Z1718,Z5315,Z1718,Z1718⟩,⟨(R u118 (R u117 Z2751 117) 118),(R (R Z5706 u63 63) u120 120),(R u118 (R u117 Z2751 117) 118),(R u118 (R u117 Z2751 117) 118)⟩,⟨(R (R Z4040 u76 76) u120 120),(R Z6840 u28 28),(R (R Z4040 u76 76) u120 120),(R (R Z4040 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4295,Z6989,(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4873 u76 76) u107 107) u120 120),Z7638,(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5410,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3375,(R Z5821 u45 45),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),Z4451,(R Z7134 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z4996 u114 114),(R Z7828 u116 116),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R (R (R Z5542 u29 29) u106 106) u107 107),Z2244,Z2244⟩,⟨Z3616,(R u61 Z6271 61),Z3616,Z3616⟩⟩,⟨⟨Z628,(R Z4644 u45 45),Z7258,Z628⟩,⟨Z1585,(R (R Z5239 u45 45) u86 86),Z1585,Z1585⟩,⟨(R (R Z2501 u110 110) u128 128),Z5636,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3859,Z6750,Z3859,Z3859⟩⟩,⟨⟨Z788,(R (R Z4789 u76 76) u106 106),(R Z7442 u116 116),Z788⟩,⟨Z1787,(R Z5333 u29 29),Z1787,Z1787⟩,⟨Z2868,(R (R Z5732 u102 102) u114 114),Z2868,Z2868⟩,⟨(R Z4083 u106 106),Z6860,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u114 114),(R Z6867 u116 116),(R u1 Z7 1)⟩,⟨Z804,(R Z4794 u76 76),(R Z7448 u28 28),Z804⟩,⟨Z1792,(R (R Z5339 u29 29) u63 63),Z1792,Z1792⟩,⟨Z2888,(R (R (R Z5740 u102 102) u114 114) u120 120),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4307,(R Z6995 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z4880 u45 45) u76 76) u120 120),(R Z7645 u28 28),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),(R Z5419 u29 29),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3388,(R (R Z5829 u45 45) u120 120),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R Z4466 u63 63),Z7147,(R u65 Z424 65)⟩,⟨Z1317,(R (R Z5006 u102 102) u114 114),Z7845,Z1317⟩,⟨Z2249,(R (R Z5549 u29 29) u106 106),Z2249,Z2249⟩,⟨Z3642,(R (R u61 Z6343 61) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z637,Z4655,Z7265,Z637⟩,⟨Z1592,(R (R Z5248 u86 86) u106 106),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5642 u63 63) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3864,Z6755,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4216 u86 86) u106 106),Z6896,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4818 u29 29) u45 45) u76 76),(R Z7488 u116 116),(R u65 Z853 65)⟩,⟨Z1825,(R Z5357 u114 114),Z1825,Z1825⟩,⟨(R u121 Z3057 121),(R (R Z5761 u45 45) u106 106),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4350,Z7048,(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z4902 u63 63) u76 76) u120 120),(R (R Z7739 u28 28) u116 116),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5462 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3455,(R (R Z5856 u63 63) u114 114),Z3455,Z3455⟩⟩,⟨⟨Z460,(R (R Z4518 u102 102) u107 107),Z7185,Z460⟩,⟨Z1373,(R Z5034 u45 45),Z1373,Z1373⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z5576 u29 29) u63 63) u114 114),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3689,(R u61 (R Z6559 u28 28) 61),Z3689,Z3689⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4699 u120 120),Z7286,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5272 u86 86) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R Z5669 u106 106) u120 120),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨(R (R Z3984 u76 76) u86 86),Z6785,(R (R Z3984 u76 76) u86 86),(R (R Z3984 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4256,(R Z6922 u28 28),(R u1 Z44 1)⟩,⟨Z917,(R Z4836 u76 76),(R (R Z7529 u28 28) u116 116),Z917⟩,⟨Z1846,(R Z5377 u106 106),Z1846,Z1846⟩,⟨Z3256,(R (R Z5782 u63 63) u106 106),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z331 71),(R Z4394 u29 29),Z7075,(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z4943 u107 107),(R Z7762 u28 28),(R u71 Z1172 71)⟩,⟨Z2053,(R Z5497 u114 114),Z2053,Z2053⟩,⟨Z3522,(R u61 Z6035 61),Z3522,Z3522⟩⟩,⟨⟨Z514,(R Z4570 u106 106),Z7208,Z514⟩,⟨Z1427,(R (R Z5197 u86 86) u102 102),Z1427,Z1427⟩,⟨(R Z2423 u45 45),(R (R Z5599 u102 102) u107 107),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3750,(R (R u61 Z6695 61) u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4737 u29 29) u76 76),Z7349,(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5298 u86 86) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z5690 u120 120),Z2668,Z2668⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z6819 u28 28),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4280 u107 107),Z6968,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R (R Z4860 u45 45) u76 76) u106 106),Z7615,(R u84 Z999 84)⟩,⟨(R Z1893 u45 45),(R (R Z5396 u45 45) u63 63),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3335,(R (R (R Z5804 u107 107) u114 114) u120 120),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z363 71),(R Z4430 u106 106),Z7115,(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z4977 u29 29),Z7808,(R u121 Z1265 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z5527 u29 29),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3570,(R u61 Z6175 61),Z3570,Z3570⟩⟩,⟨⟨Z564,(R (R Z4610 u107 107) u120 120),Z7243,Z564⟩,⟨Z1558,(R (R Z5223 u29 29) u86 86),Z1558,Z1558⟩,⟨Z2454,(R (R Z5619 u107 107) u114 114),Z2454,Z2454⟩,⟨Z3783,Z6737,Z3783,Z3783⟩⟩,⟨⟨Z764,(R (R (R Z4776 u45 45) u76 76) u86 86),(R Z7413 u28 28),Z764⟩,⟨Z1731,(R Z5321 u114 114),Z1731,Z1731⟩,⟨(R u117 Z2761 117),(R (R Z5712 u102 102) u106 106),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R Z4055 u86 86),(R (R Z6846 u28 28) u116 116),(R Z4055 u86 86),(R Z4055 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4118 u63 63),(R Z6876 u116 116),(R u1 Z16 1)⟩,⟨Z808,(R Z4800 u76 76),(R Z7452 u28 28),Z808⟩,⟨(R Z1813 u107 107),(R Z5343 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5745 u102 102),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4314 u29 29),Z7005,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4884 u76 76),Z7673,(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),(R (R Z5425 u29 29) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3425,(R (R (R Z5836 u45 45) u63 63) u120 120),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R Z4475 u106 106),Z7155,(R u65 Z431 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5012 u106 106) u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2253,(R (R Z5554 u29 29) u107 107),Z2253,Z2253⟩,⟨Z3649,(R (R u61 Z6443 61) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z647,(R Z4675 u114 114),(R Z7270 u116 116),Z647⟩,⟨Z1598,(R (R Z5257 u63 63) u86 86),Z1598,Z1598⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5651 u63 63) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3881,Z6759,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4227 u86 86),Z6904,(R u65 Z32 65)⟩,⟨Z864,(R (R (R Z4823 u29 29) u76 76) u120 120),Z7508,Z864⟩,⟨Z1829,(R (R Z5364 u102 102) u107 107),Z1829,Z1829⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z5767 u45 45) u63 63) u106 106),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4362,Z7053,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z4926 u86 86) u102 102),(R Z7744 u28 28),(R u7 Z1143 7)⟩,⟨Z2024,(R (R Z5467 u106 106) u114 114),Z2024,Z2024⟩,⟨Z3471,(R Z5866 u120 120),Z3471,Z3471⟩⟩,⟨⟨(R Z487 u76 76),(R Z4535 u102 102),(R Z7192 u28 28),(R Z487 u76 76)⟩,⟨Z1384,(R Z5041 u63 63),Z1384,Z1384⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5584 u29 29) u120 120),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3696,(R u61 Z6599 61),Z3696,Z3696⟩⟩,⟨⟨Z689,Z4704,(R Z7292 u116 116),Z689⟩,⟨Z1640,(R (R (R Z5277 u45 45) u86 86) u107 107),Z1640,Z1640⟩,⟨Z2655,(R Z5673 u107 107),Z2655,Z2655⟩,⟨(R Z3990 u76 76),(R Z6791 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4263,Z6934,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R Z4841 u45 45) u76 76),Z7547,(R Z940 u20 20)⟩,⟨Z1853,(R (R Z5382 u45 45) u107 107),Z1853,Z1853⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z5789 u45 45) u107 107),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4400 u29 29) u114 114),(R Z7080 u116 116),(R u7 Z335 7)⟩,⟨Z1184,Z4947,(R (R Z7766 u28 28) u116 116),Z1184⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5508 u63 63),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3531,(R u61 Z6071 61),Z3531,Z3531⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4582 u106 106),Z7218,(R (R Z543 u76 76) u107 107)⟩,⟨(R u84 Z1435 84),(R (R Z5202 u86 86) u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,(R (R Z5605 u102 102) u120 120),Z2429,Z2429⟩,⟨Z3757,Z6718,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4745 u76 76) u114 114),(R Z7358 u28 28),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z5305 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,(R (R Z5695 u114 114) u120 120),Z2674,Z2674⟩,⟨(R Z4024 u76 76),(R Z6827 u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4284 u45 45),Z6976,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),(R (R (R Z4865 u76 76) u106 106) u120 120),Z7624,(R u84 Z1007 84)⟩,⟨(R u117 Z1911 117),Z5401,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3352,(R Z5809 u107 107),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R Z4439 u45 45),Z7125,(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z4985 u114 114),(R Z7815 u116 116),(R u121 Z1274 121)⟩,⟨Z2198,(R (R (R Z5532 u29 29) u102 102) u106 106),Z2198,Z2198⟩,⟨Z3579,(R u61 Z6207 61),Z3579,Z3579⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4618 u63 63) u107 107),(R Z7249 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R (R Z5229 u29 29) u86 86) u114 114),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5625 u45 45),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3827,Z6741,Z3827,Z3827⟩⟩,⟨⟨Z774,(R (R Z4782 u76 76) u86 86),Z7420,Z774⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5326 u63 63),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2832,(R (R (R Z5719 u102 102) u107 107) u114 114),Z2832,Z2832⟩,⟨Z4060,Z6852,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u86 86),Z6884,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4808 u76 76),Z7465,(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z5347,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2961 121),(R (R Z5752 u63 63) u102 102),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4321,Z7037,Z247⟩,⟨Z1082,(R (R Z4889 u76 76) u114 114),(R Z7692 u28 28),Z1082⟩,⟨(R u7 Z1996 7),(R Z5433 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3437,(R Z5841 u114 114),Z3437,Z3437⟩⟩,⟨⟨Z446,Z4486,(R Z7165 u116 116),Z446⟩,⟨Z1358,(R Z5016 u106 106),Z1358,Z1358⟩,⟨Z2257,(R (R (R Z5560 u29 29) u45 45) u114 114),Z2257,Z2257⟩,⟨Z3666,(R u61 (R Z6495 u28 28) 61),Z3666,Z3666⟩⟩,⟨⟨Z652,(R (R Z4683 u114 114) u120 120),Z7275,Z652⟩,⟨Z1603,(R (R (R Z5262 u86 86) u102 102) u114 114),Z1603,Z1603⟩,⟨(R (R Z2584 u49 49) u58 58),(R Z5658 u102 102),(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,⟨(R Z3935 u106 106),Z6766,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4235 u86 86),Z6909,(R u1 Z36 1)⟩,⟨Z882,(R (R Z4827 u76 76) u102 102),Z7514,Z882⟩,⟨Z1833,(R Z5368 u102 102),Z1833,Z1833⟩,⟨Z3107,(R Z5772 u106 106),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R Z4374 u29 29),Z7061,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z4934 u86 86) u120 120),(R Z7750 u28 28),(R u7 Z1149 7)⟩,⟨Z2041,(R Z5474 u107 107),Z2041,Z2041⟩,⟨Z3498,(R u61 Z5963 61),Z3498,Z3498⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z4556 u106 106) u107 107),Z7198,(R (R Z492 u76 76) u106 106)⟩,⟨Z1390,(R (R Z5046 u63 63) u114 114),Z1390,Z1390⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5588 u106 106),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3712,(R u61 Z6639 61),Z3712,Z3712⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4722 u120 120),Z7303,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5283 u86 86) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2659,(R Z5678 u107 107),Z2659,Z2659⟩,⟨(R Z4000 u76 76),Z6803,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4270 u102 102),Z6941,(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R (R Z4848 u63 63) u76 76),(R Z7590 u28 28),(R u84 Z945 84)⟩,⟨Z1862,(R (R Z5387 u107 107) u120 120),Z1862,Z1862⟩,⟨Z3318,(R (R Z5794 u45 45) u107 107),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R Z4416 u29 29),Z7090,(R u7 Z339 7)⟩,⟨Z1198,(R Z4956 u106 106),Z7783,Z1198⟩,⟨(R Z2081 u120 120),(R Z5514 u29 29),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3546,(R u61 Z6107 61),Z3546,Z3546⟩⟩,⟨⟨Z548,(R (R Z4590 u45 45) u107 107),Z7223,Z548⟩,⟨Z1487,(R Z5209 u86 86),Z1487,Z1487⟩,⟨Z2437,(R (R Z5609 u45 45) u106 106),Z2437,Z2437⟩,⟨Z3761,Z6724,Z3761,Z3761⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4750 u63 63) u76 76),(R Z7381 u116 116),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5312 u63 63) u86 86),Z1712,Z1712⟩,⟨Z2683,Z5700,Z2683,Z2683⟩,⟨(R Z4030 u76 76),Z6835,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4291 u114 114),(R Z6980 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R (R Z4869 u76 76) u107 107),Z7631,(R u84 Z1017 84)⟩,⟨Z1928,(R Z5406 u114 114),Z1928,Z1928⟩,⟨Z3359,(R (R Z5816 u63 63) u107 107),Z3359,Z3359⟩⟩,⟨⟨Z386,(R Z4446 u114 114),(R Z7131 u28 28),Z386⟩,⟨(R u121 Z1280 121),(R Z4992 u106 106),Z7824,(R u121 Z1280 121)⟩,⟨(R (R Z2213 u41 41) u59 59),(R (R (R Z5539 u29 29) u102 102) u120 120),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3613,(R u61 Z6231 61),Z3613,Z3613⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R Z4630 u45 45),(R Z7254 u28 28),(R (R Z623 u29 29) u45 45)⟩,⟨Z1582,(R (R Z5236 u86 86) u102 102),Z1582,Z1582⟩,⟨Z2487,(R Z5630 u45 45),Z2487,Z2487⟩,⟨Z3832,(R Z6746 u116 116),Z3832,Z3832⟩⟩,⟨⟨Z780,(R Z4786 u76 76),(R Z7432 u116 116),Z780⟩,⟨Z1773,(R (R Z5330 u29 29) u106 106),Z1773,Z1773⟩,⟨(R u117 Z2864 117),(R (R (R Z5726 u45 45) u102 102) u114 114),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z4072,Z6857,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4204 u86 86),(R Z6891 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z4814 u29 29) u76 76),(R Z7472 u116 116),(R u65 Z843 65)⟩,⟨Z1821,(R Z5352 u102 102),Z1821,Z1821⟩,⟨(R u121 Z3045 121),(R (R Z5756 u106 106) u107 107),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z268,(R Z4338 u45 45),Z7042,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4895 u76 76) u120 120),(R Z7728 u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5441,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3446,(R Z5850 u120 120),Z3446,Z3446⟩⟩,⟨⟨Z454,(R Z4502 u120 120),Z7175,Z454⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5023 u107 107) u114 114),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2261,(R (R Z5566 u29 29) u114 114),Z2261,Z2261⟩,⟨Z3674,(R u61 (R Z6539 u28 28) 61),Z3674,Z3674⟩⟩,⟨⟨Z663,(R (R Z4690 u63 63) u114 114),Z7280,Z663⟩,⟨Z1614,(R (R (R Z5268 u86 86) u106 106) u107 107),Z1614,Z1614⟩,⟨Z2619,(R (R Z5663 u106 106) u107 107),Z2619,Z2619⟩,⟨(R Z3971 u63 63),Z6780,(R Z3971 u63 63),(R Z3971 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4247 u86 86),Z6913,(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R Z4831 u76 76),(R Z7520 u116 116),(R Z888 u20 20)⟩,⟨Z1837,(R (R Z5373 u106 106) u107 107),Z1837,Z1837⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z5777 u106 106) u114 114),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4383 u29 29) u106 106),Z7070,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z4939,(R Z7754 u28 28),(R u71 Z1165 71)⟩,⟨Z2046,(R Z5483 u45 45),Z2046,Z2046⟩,⟨Z3505,(R u61 Z6011 61),Z3505,Z3505⟩⟩,⟨⟨Z500,(R Z4563 u106 106),Z7202,Z500⟩,⟨Z1421,(R Z5054 u120 120),Z1421,Z1421⟩,⟨(R Z2347 u125 125),Z5593,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3718,(R (R u61 Z6667 61) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z713 7),(R Z4732 u63 63),Z7329,(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5289 u45 45) u86 86) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),(R Z5682 u45 45),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4010 u76 76) u106 106),Z6812,(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨Z88,(R Z4275 u106 106),Z6956,Z88⟩,⟨(R u84 Z952 84),(R (R (R Z4856 u76 76) u102 102) u120 120),(R (R Z7595 u28 28) u116 116),(R u84 Z952 84)⟩,⟨(R Z1868 u116 116),(R (R Z5391 u45 45) u114 114),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3323,(R (R Z5799 u107 107) u120 120),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),Z4422,Z7107,(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R (R Z4969 u29 29) u106 106),Z7798,(R Z1207 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5523 u29 29) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3564,(R u61 Z6143 61),Z3564,Z3564⟩⟩,⟨⟨Z555,(R (R Z4600 u107 107) u114 114),(R Z7228 u28 28),Z555⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5216 u86 86) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2449 u107 107),(R Z5615 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3776,Z6731,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4772 u76 76) u86 86),Z7398,(R u71 Z749 71)⟩,⟨Z1723,(R Z5317 u106 106),Z1723,Z1723⟩,⟨(R u118 (R u117 Z2752 117) 118),(R Z5707 u63 63),(R u118 (R u117 Z2752 117) 118),(R u118 (R u117 Z2752 117) 118)⟩,⟨(R Z4042 u76 76),(R Z6841 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4302 u120 120),(R Z6990 u116 116),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4874 u76 76) u107 107),Z7639,(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5411 u63 63),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3378,(R (R Z5823 u45 45) u114 114),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R Z4458 u120 120),(R (R Z7135 u28 28) u116 116),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z4999 u120 120),(R Z7830 u116 116),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R (R Z5543 u29 29) u45 45) u106 106),Z2245,Z2245⟩,⟨Z3617,(R u61 Z6307 61),Z3617,Z3617⟩⟩,⟨⟨Z629,(R (R Z4646 u45 45) u63 63),Z7261,Z629⟩,⟨Z1586,(R (R Z5241 u86 86) u114 114),Z1586,Z1586⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5637 u63 63),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3860,Z6751,Z3860,Z3860⟩⟩,⟨⟨Z794,(R (R Z4790 u76 76) u107 107),Z7443,Z794⟩,⟨Z1788,(R (R Z5334 u29 29) u114 114),Z1788,Z1788⟩,⟨Z2869,(R (R Z5735 u102 102) u120 120),Z2869,Z2869⟩,⟨(R Z4084 u106 106),(R Z6861 u116 116),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32546 ok32546)
