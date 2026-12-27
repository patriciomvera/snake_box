import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s15996 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704391786) (lf 155653) (lf 155653)) (lf 15637880969) (lf 1008921229322158224) (lf 810731504870522904)) (node (node (lf 80999653353768227677749252) (lf 855785093665898508) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12953460909) (lf 123709890896033) (lf 12886007872)) (node (node (lf 954862087250813074) (lf 127553684439066) (lf 954862087250813074) (lf 954862087250813074)) (lf 175926223028272) (lf 140753462083774) (lf 13422362652)) (node (node (lf 14966595743) (lf 1071984267011932264) (lf 14966595743) (lf 14966595743)) (lf 12101532530700077023300) (lf 3391803) (lf 12482953274))) (node (node (node (lf 1335443) (lf 82472499068936) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 47834326425623) (lf 102263641554972)) (node (node (lf 1695903) (lf 87970862596116) (lf 1695903) (lf 1695903)) (lf 103366442524836) (lf 1908841) (lf 123154362794070)) (node (node (lf 18143619768341) (lf 7305766427282834440228) (lf 18143619768341) (lf 18143619768341)) (lf 9445602264933595545776) (lf 3178765) (lf 98967589650476)) (node (node (lf 87046200935750735069642768) (lf 127556905664586) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8634004080183119200394) (lf 3244363) (lf 12885884992))) (node (node (node (lf 11074117765) (lf 93467615510536) (lf 11074117765) (lf 11074117765)) (lf 103915728511147) (lf 15101305051) (lf 94567060668460)) (node (node (lf 10805715081) (lf 114359142055956) (lf 10805715081) (lf 10805715081)) (lf 1414164371814629418) (lf 876621) (lf 9060614246)) (node (node (lf 1269787) (lf 114360350015526) (lf 1269787) (lf 1269787)) (lf 112713432342661) (lf 3490073) (lf 11543642156)) (node (lf 2885984291) (lf 990906280989769868) (lf 3539297) (lf 128656551526476))) (node (node (node (lf 79791760533807327459983364) (lf 122054918258696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 15101321435) (lf 9060401206)) (node (node (lf 46730922074117) (lf 107762206408726) (lf 46730922074117) (lf 46730922074117)) (lf 12685058221) (lf 7584161841) (lf 119856968712216)) (node (node (lf 1279039888305635340) (lf 891817192172601406) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 927851487757353094) (lf 3309863) (lf 98964100481076)) (node (lf 30239724199971) (lf 16040714439) (lf 3187075) (lf 119854821228630)))) (node (node (node (node (lf 548883) (lf 5903588682303826657288) (lf 548883) (lf 548883)) (lf 1044936280432230536) (lf 6107619411) (lf 900803497418096664)) (node (node (lf 112711552835717) (lf 12349177868) (lf 112711552835717) (lf 112711552835717)) (lf 3691421747) (lf 1153045214564941984) (lf 109960223178824)) (node (node (lf 30238650343447) (lf 96767761055776) (lf 30238650343447) (lf 30238650343447)) (lf 106115691421881) (lf 3162371) (lf 704540)) (node (node (lf 12819095703) (lf 127556100358206) (lf 12819095703) (lf 12819095703)) (lf 1044945627757707400) (lf 3375425) (lf 12483166266))) (node (node (node (lf 872488965) (lf 84671522357256) (lf 872488965) (lf 872488965)) (lf 8633913991695749628042) (lf 1540278906820018198) (lf 9060401180)) (node (node (lf 1140957193) (lf 90169885884436) (lf 1140957193) (lf 1140957193)) (lf 846777897163456660) (lf 66528037642313) (lf 9060679766)) (node (node (lf 1261025489527685140) (lf 122056797306916) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9445602263833815416992) (lf 3211535) (lf 837764096744439852)) (node (node (lf 123708011454623) (lf 127558247841886) (lf 123708011454623) (lf 123708011454623)) (lf 42336231399437) (lf 3424597) (lf 119860189937736))) (node (node (node (lf 13221798021) (lf 936849886690279432) (lf 13221798021) (lf 13221798021)) (lf 103915460010125) (lf 15101305037) (lf 918833289090400308)) (node (node (lf 1543675923) (lf 84672461881366) (lf 1543675923) (lf 1543675923)) (lf 105016045559963) (lf 630829) (lf 83569729044504)) (node (node (lf 120409073901723) (lf 891813892698193962) (lf 120409073901723) (lf 120409073901723)) (lf 954873085387358340) (lf 3440925) (lf 105565196386356)) (node (lf 11208532131) (lf 5302214727) (lf 3342703) (lf 116555749441620))) (node (node (node (lf 13490069641) (lf 81373255860236) (lf 13490069641) (lf 13490069641)) (lf 12819226795) (lf 14967070879) (lf 9060532278)) (node (node (lf 46732801187861) (lf 122055857782806) (lf 46732801187861) (lf 46732801187861)) (lf 35738356211759) (lf 25233924200) (lf 10201464856)) (node (node (lf 2214846487) (lf 936856486981271620) (lf 2214846487) (lf 2214846487)) (lf 113263053914246) (lf 3244331) (lf 13690830902)) (node (lf 10847144907794593103878) (lf 62128917192781) (lf 83571943604235) (lf 983126)))) (node (node (node (node (lf 1204357) (lf 7453115184498247565320) (lf 1204357) (lf 1204357)) (lf 90068884478223274941366282) (lf 186922681532436) (lf 1008889888475185176)) (node (node (lf 1187975) (lf 111060070252556) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 7181492323) (lf 13691314252)) (node (node (lf 84022336846697872777953286) (lf 107762877497376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 141300197744801) (lf 3514795) (lf 123152148201500)) (node (node (lf 53328528793629) (lf 127556503011396) (lf 53328528793629) (lf 53328528793629)) (lf 99740291179273090748661770) (lf 3522881) (lf 116561118134336))) (node (node (node (lf 1409392645) (lf 8560009900915381501960) (lf 1409392645) (lf 1409392645)) (lf 3288703019) (lf 1558297154224275482) (lf 128651921014812)) (node (node (lf 3288473609) (lf 828759098391920660) (lf 3288473609) (lf 3288473609)) (lf 1396146124410372118) (lf 58830516477995) (lf 123154362990688)) (node (node (lf 101715631349909) (lf 891813892429758502) (lf 101715631349909) (lf 101715631349909)) (lf 13356277955) (lf 3326223) (lf 112161729380396)) (node (lf 123708011454609) (lf 114912724082885) (lf 3391835) (lf 13422690376))) (node (node (node (lf 319495) (lf 7305766411889671651336) (lf 319495) (lf 319495)) (lf 846771849111306380) (lf 53332690034767) (lf 12080701492)) (node (node (lf 5570224147) (lf 7305649325995941199894) (lf 5570224147) (lf 5570224147)) (lf 104466222637210) (lf 13503521126143398363182) (lf 102264782405656)) (node (node (lf 981886983952621706) (lf 891813893100847152) (lf 981886983952621706) (lf 981886983952621706)) (lf 56629748359235) (lf 3277089) (lf 954862084565925940)) (node (lf 1351717) (lf 7449731143) (lf 3252619) (lf 123159530176596))) (node (node (node (lf 221195) (lf 7010456379322219577356) (lf 221195) (lf 221195)) (lf 16040583343) (lf 193520556818512) (lf 900822189115768890)) (node (node (lf 117108257235091) (lf 91269800181786) (lf 117108257235091) (lf 117108257235091)) (lf 12953575611) (lf 2105565) (lf 12080021532)) (node (node (lf 4228112411) (lf 1044943977549987910) (lf 4228112411) (lf 4228112411)) (lf 40136939708425) (lf 3375413) (lf 15033172022)) (node (lf 15637880999) (lf 123709085573321) (lf 9060139019) (lf 14630649946)))) (node (node (node (node (lf 1335431) (lf 81372987424776) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 120960574849172) (lf 83571944390680)) (node (node (lf 1302663) (lf 828744804740546580) (lf 1302663) (lf 1302663)) (lf 169328347742228) (lf 56631493189671) (lf 116557293076564)) (node (node (lf 83573018345606) (lf 91270471270436) (lf 83573018345606) (lf 83573018345606)) (lf 106115288670369) (lf 3211529) (lf 917532)) (node (node (lf 53330676293661) (lf 122059079008326) (lf 53330676293661) (lf 53330676293661)) (lf 129207314784459) (lf 3227975) (lf 1008911877701107776))) (node (node (node (lf 9463472261) (lf 7305658325498614562824) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 122060556427466) (lf 94567060127788)) (node (node (lf 9731940489) (lf 12349243412) (lf 9731940489) (lf 9731940489)) (lf 12953526425) (lf 130857655943338) (lf 917515)) (node (node (lf 720660063086346376) (lf 1071957877524906022) (lf 720660063086346376) (lf 720660063086346376)) (lf 11953832472922519257092) (lf 3277079) (lf 119858310889516)) (node (lf 1008911880453079184) (lf 121510062301381) (lf 3408225) (lf 112157702930508))) (node (node (node (lf 1368199) (lf 108860778528776) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 105784551419033653416149022) (lf 102263641554998)) (node (node (lf 1220629) (lf 855785094336987158) (lf 1220629) (lf 1220629)) (lf 12685107381) (lf 7584210993) (lf 112160387203096)) (node (node (lf 18143888236557) (lf 108863462883376) (lf 18143888236557) (lf 18143888236557)) (lf 56630687883331) (lf 3162407) (lf 12080431156)) (node (lf 12148056227) (lf 16040730831) (lf 3449251) (lf 14228062292))) (node (node (node (lf 1269899) (lf 6272640659568023879692) (lf 1269899) (lf 1269899)) (lf 62125695672337) (lf 123710025212113) (lf 12482723851)) (node (node (lf 117110136316053) (lf 12349292570) (lf 117110136316053) (lf 117110136316053)) (lf 12819325087) (lf 1958111) (lf 12885426204)) (node (node (lf 6375858207) (lf 13960151120) (lf 6375858207) (lf 6375858207)) (lf 57729796874309) (lf 3522869) (lf 983094)) (node (lf 12416491657) (lf 1008921229322191048) (lf 119855827861515) (lf 15033368672))))) (node (node (node (node (node (lf 286725) (lf 15704457322) (lf 286725) (lf 286725)) (lf 828759099600830600) (lf 1008921229187940496) (lf 83571943850008)) (node (node (lf 81000833945388945089052676) (lf 882806691430170636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11879686289) (lf 141302345375905) (lf 12886040640)) (node (node (lf 954862087049461892) (lf 90170691190816) (lf 954862087049461892) (lf 954862087049461892)) (lf 175926223028256) (lf 2105569) (lf 13690830876)) (node (node (lf 10671579287) (lf 107764890763326) (lf 10671579287) (lf 10671579287)) (lf 1044949476249747652) (lf 3506491) (lf 119859250413626))) (node (node (node (lf 1597587) (lf 8559964864919107715080) (lf 1597587) (lf 1597587)) (lf 6862972516324592599178) (lf 52232641372183) (lf 109960223064092)) (node (node (lf 1695919) (lf 8560009907512451268628) (lf 1695919) (lf 1695919)) (lf 103366442524820) (lf 66528037642343) (lf 1106006)) (node (node (lf 13745439023113) (lf 107763145932836) (lf 13745439023113) (lf 13745439023113)) (lf 9445602264933595545760) (lf 3195149) (lf 810742498980167724)) (node (node (lf 87046201075363972919787536) (lf 122059750096976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1679437) (lf 3178833) (lf 112163608428616))) (node (node (node (lf 13221601413) (lf 96766150443016) (lf 13221601413) (lf 13221601413)) (lf 103915460059301) (lf 14832853205) (lf 98965106638900)) (node (node (lf 11879587985) (lf 122055723565076) (lf 11879587985) (lf 11879587985)) (lf 1414164371814629402) (lf 876589) (lf 9060679782)) (node (node (lf 50031738724379) (lf 122056931524646) (lf 50031738724379) (lf 50031738724379)) (lf 954875284611965122) (lf 3162395) (lf 11543707692)) (node (lf 2886000675) (lf 990904631520952460) (lf 3457383) (lf 13691125836))) (node (node (node (lf 9740205138888510980100) (lf 127552476479496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819243183) (lf 15101321423) (lf 119855827861558)) (node (node (lf 46732801155093) (lf 108861718052886) (lf 46732801155093) (lf 46732801155093)) (lf 864795044787683500) (lf 7583965233) (lf 123155503644696)) (node (node (lf 1279038238836817932) (lf 12752191550) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 927851487757353094) (lf 3326247) (lf 12482723894)) (node (lf 56628540137507) (lf 1712209) (lf 3219847) (lf 123153356161110)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6051162634893771505672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1044936280432214152) (lf 1744981) (lf 954846692946640920)) (node (node (lf 774698310208405636) (lf 8191210129628363997196) (lf 774698310208405636) (lf 774698310208405636)) (lf 3959857203) (lf 9445746397716005126304) (lf 13422878792)) (node (node (lf 47832447000599) (lf 891813892027105312) (lf 47832447000599) (lf 47832447000599)) (lf 106115691421857) (lf 3195139) (lf 8053768220)) (node (node (lf 14966579351) (lf 108864805060676) (lf 14966579351) (lf 14966579351)) (lf 1044949476249747592) (lf 3408193) (lf 12483231802))) (node (node (node (lf 1409359877) (lf 828750301493461000) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 1794139) (lf 119855827861532)) (node (node (lf 2214731789) (lf 91269397528596) (lf 2214731789) (lf 2214731789)) (lf 34638307581975) (lf 1908936) (lf 14630838362)) (node (node (lf 1261025489527685128) (lf 127554355527716) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 5033730115) (lf 3244303) (lf 105564659515436)) (node (node (lf 106113677861009) (lf 130857453863016) (lf 106113677861009) (lf 106113677861009)) (lf 5436448837) (lf 3490133) (lf 123158724870216))) (node (node (node (lf 1105927) (lf 12349145096) (lf 1105927) (lf 1105927)) (lf 846773498580123812) (lf 14832804045) (lf 954862086109429812)) (node (node (lf 1812111379) (lf 828750302432985110) (lf 1812111379) (lf 1812111379)) (lf 103916399583387) (lf 62129856929895) (lf 94568200896536)) (node (node (lf 120409073868947) (lf 12349423658) (lf 120409073868947) (lf 120409073868947)) (lf 954875284410613892) (lf 3490077) (lf 109963242962996)) (node (lf 11476967587) (lf 6375989323) (lf 3482023) (lf 116556286312532))) (node (node (node (lf 13490135177) (lf 5682272791614206427148) (lf 13490135177) (lf 13490135177)) (lf 16040452267) (lf 1008928926708908190) (lf 128651921014838)) (node (node (lf 46732801122309) (lf 127553416003606) (lf 46732801122309) (lf 46732801122309)) (lf 35738356211743) (lf 25233924200) (lf 10201530392)) (node (node (lf 4228128799) (lf 13154844740) (lf 4228128799) (lf 4228128799)) (lf 1646665) (lf 3178801) (lf 14227767350)) (node (lf 10847144912193109417990) (lf 62128917192777) (lf 9059926027) (lf 123159932829786)))) (node (node (node (node (lf 1335429) (lf 76974940848136) (lf 1335429) (lf 1335429)) (lf 90068884532267569981440010) (lf 121510330671253) (lf 10201653272)) (node (node (lf 1302673) (lf 8191264172823892541452) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 6913024067) (lf 13690830859)) (node (node (lf 84023517438318590189256710) (lf 108862389141536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115557171377) (lf 3547567) (lf 123152819290140)) (node (node (lf 35736342749209) (lf 130855037943876) (lf 35736342749209) (lf 35736342749209)) (lf 129206509478091) (lf 3547567) (lf 12885606464))) (node (node (node (lf 2483134469) (lf 6272631650169745866760) (lf 2483134469) (lf 2483134469)) (lf 24741897609229) (lf 1558295504352788506) (lf 9060614172)) (node (node (lf 3288604689) (lf 96766955749396) (lf 3288604689) (lf 3288604689)) (lf 12953526453) (lf 131407411765419) (lf 1106022)) (node (node (lf 101715094446217) (lf 936849888703545382) (lf 101715094446217) (lf 101715094446217)) (lf 13624713411) (lf 3227925) (lf 116559775957036)) (node (lf 864779649745617040) (lf 114912724082829) (lf 3490139) (lf 13422755912))) (node (node (node (lf 581639) (lf 104462731952136) (lf 581639) (lf 581639)) (lf 846773498580074636) (lf 53332690001999) (lf 98965107032116)) (node (node (lf 10134659219) (lf 90170020102166) (lf 10134659219) (lf 10134659219)) (lf 855787295844155546) (lf 16040943823) (lf 105563317338136)) (node (node (lf 981886983751221386) (lf 12349472816) (lf 981886983751221386) (lf 981886983751221386)) (lf 47834058006599) (lf 3178789) (lf 12080300084)) (node (lf 10773132750418740527108) (lf 14027448523) (lf 3375481) (lf 14227914836))) (node (node (node (lf 352267) (lf 84671790792716) (lf 352267) (lf 352267)) (lf 1450033) (lf 193520556818464) (lf 954865384644313146)) (node (node (lf 117110136283283) (lf 8191102050933888303130) (lf 117110136283283) (lf 117110136283283)) (lf 12953575599) (lf 2105533) (lf 98963563118620)) (node (node (lf 6375596059) (lf 1071965575314260038) (lf 6375596059) (lf 6375596059)) (lf 57729796874311) (lf 3391797) (lf 835638)) (node (lf 12416589989) (lf 123709085556937) (lf 102263641554955) (lf 14630715482)))) (node (node (node (node (lf 1597575) (lf 8559955857719852957704) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 120960574849172) (lf 94567060045852)) (node (node (lf 1433735) (lf 82473304375316) (lf 1433735) (lf 1433735)) (lf 103916265447573) (lf 61029808136231) (lf 116557293158484)) (node (node (lf 86871620378758) (lf 7305676355290286866468) (lf 86871620378758) (lf 86871620378758)) (lf 141300197695649) (lf 3227913) (lf 983068)) (node (node (lf 35736342700049) (lf 127556637229126) (lf 35736342700049) (lf 35736342700049)) (lf 129206509461699) (lf 3293511) (lf 12885737536))) (node (node (node (lf 10000343173) (lf 91268592222216) (lf 10000343173) (lf 10000343173)) (lf 3288702989) (lf 122060556427418) (lf 94567060389932)) (node (node (lf 10805715085) (lf 999900282278887444) (lf 10805715085) (lf 10805715085)) (lf 105565532881048) (lf 15772237994) (lf 1138800)) (node (node (lf 828746454143238280) (lf 104464745218086) (lf 828746454143238280) (lf 828746454143238280)) (lf 117111478853827) (lf 3293463) (lf 123156845821996)) (node (lf 8265006124671624741008) (lf 114912724033677) (lf 3440993) (lf 119860458373196))) (node (node (node (lf 1630343) (lf 8191246156226359771144) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 12913153249393756454942) (lf 109960223064118)) (node (node (lf 46732801122323) (lf 891813891356016662) (lf 46732801122323) (lf 46732801122323)) (lf 12685107373) (lf 62129856913457) (lf 116558433779736)) (node (node (lf 15944730714125) (lf 114361021104176) (lf 15944730714125) (lf 15944730714125)) (lf 98530627489893313900199942) (lf 3211559) (lf 128654940913716)) (node (lf 12148121765) (lf 13893198023) (lf 3473785) (lf 1053958868554301524))) (node (node (node (lf 1400971) (lf 91268860657676) (lf 1400971) (lf 1400971)) (lf 11215908654132681342992) (lf 123710025212065) (lf 102263641915450)) (node (node (lf 117110136283269) (lf 8191210137324945391642) (lf 117110136283269) (lf 117110136283269)) (lf 864796144299262110) (lf 1958079) (lf 105559961894940)) (node (node (lf 10805829787) (lf 1044949475108126800) (lf 10805829787) (lf 10805829787)) (lf 44535120437257) (lf 3359031) (lf 109963645616186)) (node (lf 15637880997) (lf 8265082710607389065360) (lf 123154362793995) (lf 15704342630))))) (node (node (node (node (node (lf 548869) (lf 983152) (lf 548869) (lf 548869)) (lf 1044931881714614408) (lf 5839167571) (lf 837753102634795032)) (node (node (lf 81000834017446539126980612) (lf 909828289194442764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953460881) (lf 1153045214564942032) (lf 105562176946240)) (node (node (lf 954862087250813060) (lf 828753601639006240) (lf 954862087250813060) (lf 954862087250813060)) (lf 1441187619047604256) (lf 2105537) (lf 14227767324)) (node (node (lf 12819095707) (lf 108864402407486) (lf 12819095707) (lf 12819095707)) (lf 936859236700815496) (lf 3211583) (lf 123157785346106))) (node (node (node (lf 1597603) (lf 828747002958528520) (lf 1597603) (lf 1597603)) (lf 8633859947400709554314) (lf 1540282755446358086) (lf 112159246352412)) (node (node (lf 7600842271574581133446) (lf 6272631656766815633428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 101167217803412) (lf 62129454243913) (lf 9060532310)) (node (node (lf 18143619768329) (lf 108862657576996) (lf 18143619768329) (lf 18143619768329)) (lf 9445602264933595480224) (lf 3244301) (lf 11543167020)) (node (node (lf 106113677910169) (lf 127557308317776) (lf 106113677910169) (lf 106113677910169)) (lf 44535388921925) (lf 3375445) (lf 116561655005256))) (node (node (node (lf 11074183301) (lf 855785093397463048) (lf 11074183301) (lf 11074183301)) (lf 103915728511141) (lf 14832853197) (lf 837768495797583924)) (node (node (lf 14027071633) (lf 127553281785876) (lf 14027071633) (lf 14027071633)) (lf 1414162721943142426) (lf 925773) (lf 9060679792)) (node (node (lf 85231410240267290920763402) (lf 127554489745446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7822338331541218279556) (lf 3244315) (lf 12080037940)) (node (lf 3422871587) (lf 5436465223) (lf 3285391) (lf 13691191372))) (node (node (node (lf 9740205143286557491204) (lf 130851011411976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 16040468655) (lf 15101321375) (lf 1105974)) (node (node (lf 29139004465157) (lf 111060741341206) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 679987) (lf 1008889886260592664)) (node (node (lf 1279039888305586188) (lf 999903583229689918) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 109964519030918) (lf 3162411) (lf 12885426230)) (node (lf 56628540203047) (lf 53331750412365) (lf 3416479) (lf 15704342614)))) (node (node (node (node (lf 1106053) (lf 6272523563778688778248) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 186922681647172) (lf 83571944112152)) (node (node (lf 918813498284261508) (lf 107761535320076) (lf 918813498284261508) (lf 918813498284261508)) (lf 3959873587) (lf 1153045214564843680) (lf 109960223457352)) (node (node (lf 47832446984211) (lf 936849888300892192) (lf 47832446984211) (lf 47832446984211)) (lf 106115691389089) (lf 3318163) (lf 14630469660)) (node (node (lf 14966841503) (lf 114362363281476) (lf 14966841503) (lf 14966841503)) (lf 1044949476249731208) (lf 3440961) (lf 109964048269376))) (node (node (node (lf 2483101701) (lf 7305631303900850290696) (lf 2483101701) (lf 2483101701)) (lf 26941055131685) (lf 52232909840411) (lf 1105948)) (node (node (lf 3288473613) (lf 6494019607249497178132) (lf 3288473613) (lf 3288473613)) (lf 1396149973036711974) (lf 1925227) (lf 119855827959898)) (node (node (lf 101715094462613) (lf 96768163708966) (lf 101715094462613) (lf 101715094462613)) (lf 5033746499) (lf 3260687) (lf 864785694508711980)) (node (lf 123705863905425) (lf 44535388872717) (lf 3539285) (lf 13422608456))) (node (node (node (lf 73735) (lf 999900281473581064) (lf 73735) (lf 73735)) (lf 792728653582860428) (lf 1826911) (lf 98965106901044)) (node (node (lf 1812127763) (lf 87970996813846) (lf 1812127763) (lf 1812127763)) (lf 105015911211163) (lf 61030076833839) (lf 98966247473176)) (node (node (lf 837756402512576650) (lf 107763548586026) (lf 837756402512576650) (lf 837756402512576650)) (lf 954875284611965060) (lf 3522845) (lf 112162266251316)) (node (lf 11476983971) (lf 7449731147) (lf 3359091) (lf 119860995244116))) (node (node (node (lf 7379382255801213173892) (lf 82472767504396) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 1843297) (lf 9060614198)) (node (node (lf 83418980732527781374738436) (lf 7305649328194964455450) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11732412989545260630046) (lf 3080313) (lf 11543085084)) (node (node (lf 6375612447) (lf 936857586492899398) (lf 6375612447) (lf 6375612447)) (lf 44535120453701) (lf 3211569) (lf 704566)) (node (lf 95668720124038) (lf 53331750363153) (lf 94567060045835) (lf 14630568026)))) (node (node (node (node (lf 1597573) (lf 8190984947447971807240) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 14765695172) (lf 83571944243224)) (node (node (lf 1433745) (lf 122055186694156) (lf 1433745) (lf 1433745)) (lf 169328347856932) (lf 61029942616103) (lf 116557292945492)) (node (node (lf 84023517546408279848181766) (lf 114359947362336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 106115557171361) (lf 3383707) (lf 835612)) (node (node (lf 35736342732825) (lf 111063962566726) (lf 35736342732825) (lf 35736342732825)) (lf 120410282221763) (lf 3227973) (lf 119859653066816))) (node (node (node (lf 2483200005) (lf 90169080578056) (lf 2483200005) (lf 2483200005)) (lf 3020251149) (lf 122610379350171) (lf 9060679708)) (node (node (lf 5436088337) (lf 891813891221798932) (lf 5436088337) (lf 5436088337)) (lf 106115288703129) (lf 15973834954) (lf 917511)) (node (node (lf 101715631349897) (lf 12349390886) (lf 101715631349897) (lf 101715631349897)) (lf 13624729795) (lf 3162391) (lf 954857687056285740)) (node (lf 1008894837821472912) (lf 121509793849541) (lf 3318163) (lf 116561923440716))) (node (node (node (lf 1122439) (lf 8191210127429340741640) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 53332690001951) (lf 98965107114036)) (node (node (lf 10403094675) (lf 91269531746326) (lf 10403094675) (lf 10403094675)) (lf 103366643761306) (lf 16040943791) (lf 864774699392434200)) (node (node (lf 8043618172539877081226) (lf 7305766433879904206896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 56630151028807) (lf 3195173) (lf 119858847760436)) (node (lf 1315075282931302404) (lf 14027448519) (lf 3408249) (lf 128657088397396))) (node (node (node (lf 614411) (lf 87970325725196) (lf 614411) (lf 614411)) (lf 62126769446959) (lf 1585320401457250336) (lf 102263641784378)) (node (node (lf 99516071190661) (lf 96767358402586) (lf 99516071190661) (lf 99516071190661)) (lf 12953575583) (lf 1810621) (lf 442396)) (node (node (lf 4228112407) (lf 936859785516154954) (lf 4228112407) (lf 4228112407)) (lf 44535120453641) (lf 3424565) (lf 15704342582)) (node (lf 11879620745) (lf 123709085556881) (lf 116557292929035) (lf 128657893703776)))) (node (node (node (node (lf 1335435) (lf 828744803935240200) (lf 1335435) (lf 1335435)) (lf 129204361715875) (lf 52232641470535) (lf 98965106622492)) (node (node (lf 1695879) (lf 8559964871516177481748) (lf 1695879) (lf 1695879)) (lf 101716973625493) (lf 13208364209916567371846) (lf 116557293224020)) (node (node (lf 86871553228934) (lf 96768029491236) (lf 86871553228934) (lf 86871553228934)) (lf 141300197630113) (lf 3260681) (lf 128650377510940)) (node (node (lf 53330676293657) (lf 130855172161606) (lf 53330676293657) (lf 53330676293657)) (lf 129207314768067) (lf 3408201) (lf 128655746220096))) (node (node (node (lf 11074084997) (lf 8191102041038283653128) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 999920078253801626) (lf 11543085067)) (node (node (lf 11879456909) (lf 107762072190996) (lf 11879456909) (lf 11879456909)) (lf 1531963) (lf 130857655943338) (lf 1106040)) (node (node (lf 828750302635278472) (lf 107763280150566) (lf 828750302635278472) (lf 828750302635278472)) (lf 117111747289283) (lf 3326231) (lf 11543560236)) (node (lf 1008911880453030032) (lf 121510062301325) (lf 3490145) (lf 123158993305676))) (node (node (node (lf 40133852209157) (lf 111059801817096) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 12913153249393488019486) (lf 112159246352438)) (node (node (lf 29139004497941) (lf 936849887629803542) (lf 29139004497941) (lf 29139004497941)) (lf 12953559221) (lf 62129856716849) (lf 954846691403137048)) (node (node (lf 18143888187405) (lf 122057602613296) (lf 18143888187405) (lf 18143888187405)) (lf 98531217785703672605851654) (lf 3227943) (lf 12080513076)) (node (lf 12148056197) (lf 16040714443) (lf 3506553) (lf 116556286525524))) (node (node (node (lf 1663115) (lf 8191102043237306908684) (lf 1663115) (lf 1663115)) (lf 11216124826914795126800) (lf 141302345490641) (lf 102263642062906)) (node (node (lf 810731505810817156) (lf 107762474844186) (lf 810731505810817156) (lf 810731505810817156)) (lf 1581121) (lf 1827007) (lf 105560632983580)) (node (node (lf 10805829783) (lf 14899675230) (lf 10805829783) (lf 10805829783)) (lf 57729259970569) (lf 3522871) (lf 112162668904506)) (node (lf 12416589961) (lf 941365585509941392) (lf 83571943637016) (lf 917606))))) (node (node (node (node (node (lf 286739) (lf 5534653800828964536328) (lf 286739) (lf 286739)) (lf 1044936279761125512) (lf 6107603027) (lf 864774700399067160)) (node (node (lf 112711552868493) (lf 936849886958714892) (lf 112711552868493) (lf 112711552868493)) (lf 864788446912544912) (lf 1013431976714698912) (lf 954873081225707592)) (node (node (lf 30238247673875) (lf 91270202834976) (lf 30238247673875) (lf 30238247673875)) (lf 175926222913568) (lf 17248821441) (lf 116555749425180)) (node (node (lf 14966579355) (lf 114361960628286) (lf 14966579355) (lf 14966579355)) (lf 8560226109437932765320) (lf 3350935) (lf 12483084346))) (node (node (node (lf 7158066364012550996100) (lf 7305604282303086018568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8633913991695816810634) (lf 1540282755446358038) (lf 116557292929052)) (node (node (lf 1187857) (lf 6493992585651732906004) (lf 1187857) (lf 1187857)) (lf 103366241058964) (lf 66527500755017) (lf 9060614230)) (node (node (lf 18143619751945) (lf 114360215797796) (lf 18143619751945) (lf 18143619751945)) (lf 9445602264933327044768) (lf 3162383) (lf 102266124582956)) (node (node (lf 123705863954585) (lf 130855843250256) (lf 123705863954585) (lf 123705863954585)) (lf 44535388921869) (lf 3391829) (lf 13422477384))) (node (node (node (lf 13221666949) (lf 891813890416492552) (lf 13221666949) (lf 13221666949)) (lf 103915728511117) (lf 15101305045) (lf 900818890580885556)) (node (node (lf 14027202705) (lf 828747003898052630) (lf 14027202705) (lf 14027202705)) (lf 105016045559979) (lf 925741) (lf 10200776728)) (node (node (lf 85232590957989897410068490) (lf 96768432144426) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 918844288368394372) (lf 3391773) (lf 102266661453876)) (node (lf 6644097059) (lf 6376005711) (lf 3309935) (lf 14227783764))) (node (node (node (lf 9740205143287027277830) (lf 8781650052977196253192) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 11745452199) (lf 14967070927) (lf 1138742)) (node (node (lf 46731190509573) (lf 114359276273686) (lf 46731190509573) (lf 46731190509573)) (lf 35738356244535) (lf 203416228479026) (lf 128653061865496)) (node (node (lf 2214846491) (lf 909834889216999492) (lf 2214846491) (lf 2214846491)) (lf 113263121064070) (lf 3195179) (lf 13422362678)) (node (lf 10846928735012479320070) (lf 53331750412361) (lf 3383707) (lf 917590)))) (node (node (node (node (lf 1138821) (lf 7305541231908302716936) (lf 1138821) (lf 1138821)) (lf 90067113590792198824411146) (lf 186922681647124) (lf 981868290710913048)) (node (node (lf 81605370723245044590002182) (lf 108861046964236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3691405347) (lf 1153045214430625952) (lf 954875280248963148)) (node (node (lf 47832447049751) (lf 12349341728) (lf 47832447049751) (lf 47832447049751)) (lf 106115691323553) (lf 3449251) (lf 15033171996)) (node (node (lf 1318945) (lf 122058944790596) (lf 1318945) (lf 1318945)) (lf 1663051) (lf 3506497) (lf 112163071557696))) (node (node (node (lf 4630585349) (lf 87970057289736) (lf 4630585349) (lf 4630585349)) (lf 26941055131661) (lf 1558297154224275530) (lf 9060532252)) (node (node (lf 2214731785) (lf 828755799856988180) (lf 2214731785) (lf 2214731785)) (lf 1396149973036711958) (lf 61030076604459) (lf 15033491552)) (node (node (lf 88520954912905) (lf 855785095410728998) (lf 88520954912905) (lf 88520954912905)) (lf 6644359235) (lf 3293455) (lf 109962706092076)) (node (lf 123708011454617) (lf 5436448781) (lf 3359063) (lf 128656283091016))) (node (node (node (lf 188423) (lf 1044936277747367944) (lf 188423) (lf 188423)) (lf 846773498580123788) (lf 53332690034775) (lf 981883683873701940)) (node (node (lf 3422740499) (lf 8560009908611962896406) (lf 3422740499) (lf 3422740499)) (lf 104466222637226) (lf 110620845065368920025317422) (lf 10200989720)) (node (node (lf 981871590588432522) (lf 127554758180906) (lf 981871590588432522) (lf 981871590588432522)) (lf 47833655337027) (lf 3244321) (lf 116560312827956)) (node (lf 93469629776035) (lf 6375989319) (lf 3391859) (lf 981901275053113428))) (node (node (node (lf 106507) (lf 6125012663782550487052) (lf 106507) (lf 106507)) (lf 16040452263) (lf 53332689952801) (lf 9060679734)) (node (node (lf 99516071190675) (lf 828753601236353050) (lf 99516071190675) (lf 99516071190675)) (lf 106115691405487) (lf 25233924200) (lf 94566053412892)) (node (node (lf 2080595991) (lf 13289062470) (lf 2080595991) (lf 2080595991)) (lf 57729259987013) (lf 3244337) (lf 14630469686)) (node (lf 12416589991) (lf 101553901283135817486237712) (lf 98965106622475) (lf 128657491050586)))) (node (node (node (node (lf 1204359) (lf 828743704423596040) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 14765695124) (lf 83571944325144)) (node (node (lf 1695889) (lf 127552744914956) (lf 1695889) (lf 1695889)) (lf 169328347856916) (lf 57731273252903) (lf 14228185172)) (node (node (lf 711652314142883974) (lf 127554087092256) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115557105825) (lf 3178761) (lf 15704342556)) (node (node (lf 53328528777241) (lf 114362497499206) (lf 53328528777241) (lf 53328528777241)) (lf 129206375243971) (lf 3162439) (lf 123158187999296))) (node (node (node (lf 4630814725) (lf 6272640657369000624136) (lf 4630814725) (lf 4630814725)) (lf 26941055082509) (lf 121510733373595) (lf 810742499986800684)) (node (node (lf 5436219409) (lf 936849887495585812) (lf 5436219409) (lf 5436219409)) (lf 12416622745) (lf 15973834922) (lf 1106032)) (node (node (lf 6789122479188201341064) (lf 999900283486847014) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1613893) (lf 3227927) (lf 11543429164)) (node (lf 1008911880453079192) (lf 112713566560397) (lf 3342687) (lf 13690912844))) (node (node (node (lf 1237127) (lf 107761266884616) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 52232909938767) (lf 98965107179572)) (node (node (lf 10403111059) (lf 96767089967126) (lf 10403111059) (lf 10403111059)) (lf 12953559227) (lf 131407344681134) (lf 109961363914776)) (node (node (lf 18143888236565) (lf 107763951239216) (lf 18143888236565) (lf 18143888236565)) (lf 56630687899719) (lf 3227941) (lf 123157382692916)) (node (lf 11611185315) (lf 14966989007) (lf 3424633) (lf 14227996756))) (node (node (node (lf 1155211) (lf 90169349013516) (lf 1155211) (lf 1155211)) (lf 62126769446957) (lf 193520556703776) (lf 981886982408585274)) (node (node (lf 117108257235077) (lf 891813891624452122) (lf 117108257235077) (lf 117108257235077)) (lf 12819325103) (lf 17181671612) (lf 12482723868)) (node (node (lf 6375596055) (lf 13557497930) (lf 6375596055) (lf 6375596055)) (lf 57729259986953) (lf 3506485) (lf 917558)) (node (lf 15637815461) (lf 123709085524113) (lf 9060401163) (lf 15033303136)))) (node (node (node (node (lf 1597579) (lf 7305586267904576503816) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 52232641470487) (lf 9060139036)) (node (node (lf 1433759) (lf 828750302298767380) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 13208364209916567371814) (lf 119855827861590)) (node (node (lf 1253401) (lf 891813892295540772) (lf 1253401) (lf 1253401)) (lf 7121298999747529801888) (lf 3293449) (lf 8053981212)) (node (node (lf 87045020344130017658339344) (lf 122059347443786) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8043708269824413548682) (lf 3424585) (lf 12885819456))) (node (node (node (lf 10000375941) (lf 7305676339897124077576) (lf 10000375941) (lf 10000375941)) (lf 97318390292645) (lf 120960977551514) (lf 11543863340)) (node (node (lf 14026940557) (lf 108861583835156) (lf 14026940557) (lf 14026940557)) (lf 34638576050203) (lf 925803) (lf 1138808)) (node (node (lf 828750302635262088) (lf 108862791794726) (lf 828750302635262088) (lf 828750302635262088)) (lf 117111747322053) (lf 3408153) (lf 128654404042796)) (node (lf 2617548835) (lf 990906280989769924) (lf 3514795) (lf 13691043916))) (node (node (node (lf 9739988966106397196292) (lf 114358336749576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 123710025195727) (lf 116557292929078)) (node (node (lf 46731190542357) (lf 12349259798) (lf 46731190542357) (lf 46731190542357)) (lf 12953559213) (lf 7584161873) (lf 83570937479192)) (node (node (lf 1279039888305635348) (lf 127555160834096) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 98531217821735768159698950) (lf 3260711) (lf 12080578612)) (node (lf 810742502000967812) (lf 14966972615) (lf 3539321) (lf 14630469718))) (node (node (node (lf 1155085) (lf 96766418878476) (lf 1155085) (lf 1155085)) (lf 12953460911) (lf 123710025113761) (lf 105562176667712)) (node (node (lf 954846693886673028) (lf 108861986488346) (lf 954846693886673028) (lf 954846693886673028)) (lf 35738356162593) (lf 16040845503) (lf 105561169854492)) (node (node (lf 12819112095) (lf 15570763880) (lf 12819112095) (lf 12819112095)) (lf 57729796874249) (lf 3359035) (lf 116560715481146)) (node (lf 15637881009) (lf 1008921229322190992) (lf 774702707851493400) (lf 983142))))))
set_option maxRecDepth 524288 in
private def p15996 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28c41814a3b843612da51bc21b059d0b1614582c4946b0a041904a2380e201bc0b0c19902c128862eb84ec8867101c21943cd80ea0f342c94a1f888a10fa50dc0430119178606285e0942f25644abc37112ad285601c808c93cf01e42318461014a179e00b814e891b12342788486822305d415581108bcb03542f1c17b029914e621c815086d3126429d435d85560da429c81e6863b0d740f44317863a0c5c27b436387aa0d8a2acc1bf0a3e15640f345e188fe06e22ccc44b09ed084e131818d0b3108460e082130421176615081048ba3034c08e45cf85160b022e6c0bb0b35172e0c7813887df164c1f745c989ce15c2124c3d5064d010602080bb0492022a2e3c51b00bd159e0b381570056159a2b6c0ad006608dc2b6459b890610021aec59b06b915b6037856c8a5701bc295456180a21582055c0ab144117160b48a148b8701bc51b45bf82d2285a003c169000d168e03785a28ab7096c2ad4063809a018a02fc04d00bd0196026806480c3013403041e780a2079a042c06f010908460398210828f01c40a3435d80a60d72040c06f01010e4603a839086bf014c1af41eb80a207aa089c04f0225045602781148223013c088408380de020a2cfc5d90b3d151e2f285468aaf17442ab45338ba214ca2c9c5e10b9d14262f085088b23164c2c845798b2615e22a6c5930a9916f62df85bc8b6716fc2d945ab8b7e16aa2a5c5bf0a9516de2e585c289cf179c27345878b0e17222dac5870b6d15562da85c68aa317142a8400b8bc6002a285c5e30aa9139e2e684e68017142c00545098a12002a2b3c0af009a159a0a2c1670289274616c89e68b0b01ec4e8439f80fa0e7a1d0c07d074107b602c81ec845301ec114422380f6088a112c07b0449089e03d822686c7016c1b1411b80ae046a08ec057023901b602a806c811b01dc046408b80ee022a08cc0570231045e02b8116829f01e40a7414d80f205320a9c07902a50d9602d836486cf016c1b34361866a0d820e6c059039915a628184f68acf153c02f414580e2032c0ab814485db0eec1fe42bf8162288a109ca1b0ad105c60388171057e09740e182ab0426159c2f1858505d90da60b88051055628d2193c05b06d10c7e19384f3063d000e0ba80028a8717842a14a1b8ba2155c0ea4a17819204840884a1180460d2a296c489080107a602881e8811f14b4047453780a214da2ccc0c707ae0292295ca1f0109149e13f80a486b7023c50b8112800b023c293852b0bc2174428b859906b600140314a0d8556000a2d1c02901090fbe2d183ee8a6314c404745cf8a4e023a2b0ca0d03d114ee2f285cf09cd147e026851e80cf0134033451f805a017a003c125015e095c001c04d0a3e16d42b081e7000e000c508451f809a147c29d8a1a8a6f03340b78073057e0aac0a28a350a6e15122afc00b011e157c28545958ba2165250fca1f011d14a6294808e947328c4183454f8a9e067a51bc04d01520204030851b0a4928d60668110946710242278430841f01cc10745818bca1602518c5d70b1928be2038a028a2314442d54a2d880611ca2d8c5e50b61175e2ec85d68a5f14bc04745a78bca169a515c121052d162614582968aff0c042c4857e93eb27d414a4a2985160a52503c0bb140d15962f085648abb17442ae454f8a9e146e2e8851a944701445114a278bce15fa512c9f509d526e601d89b8944700ac02f4a1d851627de4fb84ea8a47178c291456b8ad609f22adc07300a2070c50e82110ab6178c2b34a2182ce05640478083143f149c2f085208b3715842da859a943b070c0f44a1b80be0004088456d810209ee13d85230bc615b250cc3d3014926de4db808e8a6f174429b4a178a6e174429549b78a5a26dc0884a0780ee281a29ac5e10a692856027802d015e0494507c05f1413023c50485168ab3283c2ac4a138bc215622cbc5e10b2d157e2f1852882a301e40a845398a7217142af4a118222017c29a8a0f8bc2145a286c50d0ac128362b0808f0a1a14ba505c27b0ad7023c2b58a098bc2149a503c03f0115055603c8154939f0fac25489ce940b0cfc2bec44b0829144e289857c9407103c500c5ab09da144628885dc93ff01a41c349fd832e11ca4fdc14302bd27e62d5828b0a2215dc14b49df93be15fa4fbc29713eb17542b9c5e50ae516be2ea84ec8a2b16bc28a85d309d927ce202840e89cb139414b49f182be1bb22c4c5150b1127be203843093db16242bdc5e70af527ae0cc83028aeb0b644f5450f8aea0c0c287858c93d70adc4f349e985120a5a4f3c0f90545279622284f693c7042c15745a98a9217642d449e1818a0ca22a0c5110a81277e2f385d293bb050c37649db8b4a27662f385ae93af15244eac5d90ae9274e085842693a309a411149cf89d211c4201c5d70bb216ea1fcc3f9012e100a4e6c4050819272e17882d093930acc4e3c2dd054127163e287c309461efa4e1c85f06e621624e0c2db05a926fe28289bd85be13da4ddc097014206d24dcc055018204bc03649b78b8a14e24dac2d905410d8602d83db06c106f60488099037106de0de8093036d26ce18b80c3050d120e241848109ed26c623e847909ed11ee0c081b3036a141c23d84f6935f01f419983b107a60e7a1f8c3f107ee0292133c28d05ce0b020e6c1cd04ce07b2217c44f081210ba4d6c3570701) (q (ReplayFast.packedGroup 6 0x2a9423f84790136026402d805900ae015402583a3006602ac42c8821107620bc41a885702d200dc1b7886303fe210c12b80b3136202b440983b3045a2174115838d05b601d41e48a0b05f60bfc42940ad84ae06fc11b80ac845b0244006808a815b14ac04283550a4a15740f440ab853a005c006834d020500ce56c83a311862a9423f8099001a00641d883bb13620a6c01980ab045a077c12182db020a02b2116c017001a03f2056c0550136026402c8057023e0bec410883b105e204c414884104f6214a055c8c315b22a941d183b1077600cc4d8829b08fe026c04c8091002e0034056822d020a2b7c143824101fa026c04c805900aa012c08f82fb08fa20ec417885d102620d441480ab10a511f602d805900ae015440f8839105a203c413883f10a209ee0ac853681570974055422d8136024416d828715bd02b6570805900aa2a72055c075079202aa019c47f08fa11e454980ad00660a7400b800d057203f2056c05513620c4c421403385fa09cc01982df04a500ce1168055015a026c00c82230bda201c4048835006609ec042480980b2015412b8255106d201e02a80ad00b6016402b804b101e2024408880710f205a41e48a0a845b026c02a80190456088c419880b045a2032572c6370c8218e4571ca2513d129be12d8a6e95c30dac2554833845e08dc4194adf80aa210a56ec01b001a0ee4209834495b729dc2c44ad995461aba55bc09901222ada56bc5d50ae627a256ac05b00b224fa4f6c99706fe266a461c05b117e2b341b588c313b623061ba88c091870dac56683751186230402b805508fe226c4508139024a27b2569c09d01220ff22e3c1590b8d071e0e381c509cd2b462748acf89ce174a566c0551031172e02a80570b952a8e23689a715460dac04e809100aa100442f40ab806602aa297c017001a03fa083c63503321a12067c257009614a429785870016143424c80cf01a2079c27381070ba613a430c4acb86aa07a2563c25d14192afe0ff895a95472b1c55f89a706d602740488059154610044a081fb124e00b40df81ff12b602c412b8acb00be156428b8987142607a2565c05711ce0264048811f024a06d448a4ac7934e0dac04e809100b62b1c200899695930adc0814ac786ee269c1b5809d012210044d24ac58ae60a6255fc9a706d602740488abe958725bc1bb897e9583237c092890e957f10044bc4abd86d6276a55dc01b001a0d222e3c0290b8e020a55cc46b14a20d2255bc13103692ad602d88be9567049444d4ab1873212d2557c05500b621624d3c3eb0d6d179e18681ba89a302642f3425f80b2015441d804b10ca269c12f84d0955b0264048811f0376227e02b8055113d041e08481070abd2aae02d805706ea238c09289129553147c28b81e50b25269e02d805510ca126c42c498780b6015c47389970556126c4c384ff134d2a9e02c805700aa20ec46a8125120d2a9602a886095470274048840113452a8602a884a913f227c550881700ae0154090881c9543015c44f80551055227e44f8125024e226244fc89f0246232a54fc09d012227941fd4a9d84e6081254ac2d7064916ce2d98a9493db185430483570c19276e04e809108011686202859513b6274a2cac0e313e5161e12b85608ac727b4181455b85b60b4201cc039017201b2267c5950b4112be02781770a5d09e624d8075095e070c2b081e90ab6158c13c8587099d28f651e84ee953713043e14583818a1222218c4310b052a6654c8a9b0d8e038c3824a9b81ba03a436d4a998d9a1bc406f874e952f015c02a81af02712a562fe860b01d218022d9c5b30c3a038c31345b381be037432544318b6610c2549c2d709ed0e3628389bc84930e24124838c952311fc21d85e514a128460088a10951f18fc03b807b0502076c12642a983b60aa2546c0df13e529fe0d7832887830fcc247401f80fa01dc00f800f078118fe53f863e950f11045434a8b81c629e21e0c3c307820fcc1a4487181d229e2437c28901ba0a5a2aac2b9056603f2268c4d10aaa14ba435c86b10de0aac4384a898baa15cc5144a8780fa01e4230843c950b101c20745ad8aee16ac4f94579852e15e42d64a8380ee01ec1274a7b85c229ea540c2df00ee01ec53e4a7f898e1aea53ec281049d29ee0ed82508a270abc27685130bbd1446288840e94f30a5c53bc5790bbe13b252cc2df14b129d62b9823d053129ce22785b10b7211ca063c0c707fd29c602881bf0a1129be066820e879701d41e58592815b02b4059880894db06fc0e94a6b81ea0aa2534c0c314c305fc052495584c208fc0e5822292a3244c4c2895912aa05fc530430f921625444b0817f04c60c3c17d495586320c344aa4a678946129c3d84a658a061212531c1cd040909a613480a500f20b5243cc25504ae21e2530c26305f5171e2e3852484d301ec13480a486b7002c28c420f809e0d6a0e0c1c10466083a52fc18301ae0472166c185059a09a417d4a5d859a161252dc9d50b19084e0d7844704252966140832894af076c1504a5581f20ad41514a53888e13da1a6c4470829041606a814c8203041400881008427123c244832904260c8a1a1c343002a0d32528c443082d293e15a82a8949b141c2424a4b85ba13da524c2dd0545291e10d89c0948b11141cc8438948728842dd4a4185b613da51fc4ed147b) (ReplayFast.packedGroup 6 0x74c019805b13da2b542268057132e256447183c704ae07ec492805d156e244c23785fb0b89017604c8091090a121c2838131036500ce0e9805900ae0f3c019837706ea2504473895b03f605dc21180b10002249c2fb811f00ba06fc2c38351019d0106084802f089a0dac04e809100ae012c13d8041157a08b41b8837704f2091c44d88d711c223ac12180b103f6120c46983fd119a00b41d183bb02da02b4436424786d600bc084827b00822af4116837106ee09e42268247118a257c12180010906049448b4247805e08b41b5810904f6010455e837106ee09e422680990122091c4598001023e049412081b31141091e211817706d60dc4226809d0122012c12183fd0d4e0e8c12389570162000402e812503f6244449185cd015a223213cc44d013a024402c80571156235449e89450486108c1fe82470d4d08b60178041157a113402d8279117d00061e7804b02ee108c2fb80b104ae164c10785170002017a020c36b013a0244200827b00b60424017844d06d6016402b80550096006c00688b912de237c49a8953079e0dc411681770846095c058896b09e617dc244859304061484020829f068e222411583a30b4509ee02a884b157a00bc2268acd04f3090c2b4424783f60eec1298245898e18ea121c4f304f61222120c50709ee0c54244410980aa042440c8109156a0ddc46281ff1171070e02d8acd118222fa084c02f0386090408481d2848313cc139844d06d6027404d80990122016c02c8057048609e42008489031e0c5c4d981b304820b6c1228247023e179414388db1262247c4a488f7037e096c1ae830e850f016402b83cf11be24d4444894b11f205dc211806f015229ba13cc4f3089a0dac04e809104f1090e279844d06d60274048824304f309ec296424389e611341b5809d0136024402d805700aa005c0068847103a108c2008489136618a417082db02062a442f286750d3e050c41241c3805e01540e1884b03a60dac04e809100b610044b7822d83a6015c02a88df0846120c09e8ac10c19074e02d8aa112de0dd44bc41c38386042201bc033006d070e27b836b013a024428184008383262c1be899a82cf0dc41bb899082b3015c02a882f10be208423784230d41042613981ff006e00cc29b403780b601544e1886280670dd41bb89a4805f0dac55188c315b200cc017837506e20ddc0b38037021226940ff897882130dac1ba837102ce0ddc281809b0122015c02a8017001a13dc0848159027a070414382dd01f9070600b800d05c203f20acc09b0132024402b831303e607fc495891711d600b4057812502d2017c28e855103420a1c16d8247020a225c0ac8900834725ac0ff899082cf090c4c78479131900de019802f06ea230c56c85030ad200dc4bc827b091d00de4618ad9006600bc2b483710a06026c04c805900ae04242448037122225ac470893d12ae02bc092816904ae28344c1830905f613fc16482c7132623f44a683d1093601c40e18560806f230c56c80330a0600bc2b4810909120ddc04d809900b6016402b80371586245c4a288eb12be02bc092816904ae28344c4830905f6118427f82c7135e26ac4a789a107a209e201bc8c315b200cc017856902120ddc02c8057006e233446f88d711aa0a6c0fd825711a6059c116886d046e2b920b3c05700b223540df80af0132012c00b800d05b6041407e88c9023e01c40b3851f0a2e284c5658592806f230c56c803302122a8c1b580990036003401b895312120a6c0fd80af024a05a448e851f0a2e14742b285510342068c17e81c105b6041447a834702b20eec43f41c180b224b411682e310fe0af40ac88f50596251c12d81c0806f230c56c803302122a8c02c80b1006e24d44838aa703f605a448c802d00be14742a881a103460bf417f893b03a60b6c164822d11e2056443d41d38136026417d410988fe09ec4be4037806600bc01b83a307620a741dd822b03a6042403a8890853b00cc017822d07020a7214fc00d00320a7c0ef4381898e1ada14ec36b013a02442f683fd03a7095c1d183b10212222443a889103f60f242e288768213095c0588057009600a404285250a36157402f8ac1024a07ec48181bf015a04240f3402f91862b640198503005e016c1b5896f132e0dec4c58243053900be56c8033100e140c02d805900ae11e423f896f11c624fc48980af024a05a4017899b09ee074c4ac8257141a261427f899d092a136c36041d380b60c4c0f98925005a016c02c893f0136024402f85190a160a1c0df822b03a900be019805700b6238c56c880708fe244c09280af12de2a8c0e9898b005e017c02b805b11c611fc4898169024a02bc02c893f013a026c04c80910096006c28b851d0aa206840d181ff12b2095c17f898509fe11844f3899d11fe0f340ac8995111e0ecc1cf41d38942015c02d88e315b200cc403847f122604940578059127e25bc1f1833703f60e04492859d005a06fc28f85730a32142c0ff8959000e27a411c81d28d8b1b1413b8684900f016c4cc453780b627b40ff89588a5725f44d481ff12b911f60ba8a0c80672b64461805b00aa00cc42c8aa100aa0dac42f836d10ae090c281829d891e13dc13dc131002e003414d80fc8487006c0068413015711241a2403380aa212c1b5809d012200cc1fe403786d62b4a019cad91186))) (q (q (ReplayFast.packedGroup 6 0x15c09c812302da134452881750c0a0b642d941758132005c15e814c82db015406c8057027217f40ae815710e502ce1b5803306e200bc06c898f010601740594111822202ac23f802f011e048c019837706e2016449e898f034600044ab4111805e0364055847f08da0dac019808f02460324041805d016605dc1e78423038614f42da845c816700cc1bb802f0056002c02c89a9128622544cf852b00de0cb415f851714e207ec49440ab806602ac05984230d5102ce01980ab0d62023c017812306ea032400580d900b2015c02a86190272063c23a85c10b222af401b894105721a140ff895b057e145c29a8111060502ae1b5809d01221004019808f06ea0dc44c6802f01b20dac04e80990036003405584231572268a055c02f011e048c019837706ea036402b80550d42183427781390bba063c2de8476811f00bc01980d900ae01540f080ab0272023c1aa8614811f078402a802f01b2015c05581390bd220bc005803306d602cc047886306de215c02e881302ba17f2059c055005e036402b813900660dac42f836d134e215c30880410a06123a047c16900b2015441d80c9013a024402581ff1086095c059808f041e15442118aa50802026c04c809100aa11b40d0815713ce20a2055c1e1001600cc017805503ce00dc42f836d078a215c123825f04f605b40ba80ab10a505b60648055009626dc0378075102621741db816c81570dac02a803303ce217c1b68857048601040b78829015615a212fc36b00aa00cc0f3885f06da215c1218041078a016441d809b0132024415588530a06121427f89e7105201c4143816f04be210a143c03303ce002c0ff803684bf015443280b709ba097a121c00b0066079c01780c903c2015442f83c5048606f2123c05900aa20ec12b824684f7015405b824783fe210a121c05900aa20ec0258319061a210c4298257016e0aac0ba85f1136d079e0f08033005e0dac04e809103ce1002116c30708ee16f42c741e7819202640488055002e0034236847f10c205dc1e78423038614f42da862908b210ac0a7882902b610b4409885d076602320f0c055001600cc01780990122047c090882f03c2215c1b6885f036603640f384810836091a0f3c099012206d20f0c055005e0484417811f013202440da836b005e002c02a8121105e01040f0831b062a13da0f0c055005e047c090882f013202440d9400b805e015400581d30246212a0e9c05711bd002e02a800b1095017604e809105d9002e00580a900660dc41b5809d0122074c1fe8889077625aa005c02f0056017c0e9805d0016015c46f8055006600bc06c836b00ae04ec4ed847f12fa033e211860c8017145c29a8519005e00ac01980d906d6016402b8055009604dc2f480cf121e237c49a80830b7e05a4064897707920cb400540cf80aa00bc06c8057026e17a428b85350a3200cc1ba802b00b2012c48688dd126616fc0b480c902260d3c1a9800b819e002a0e1c1770846044a067c1e10b25017602e803380b625bc0678aaf00b6079c0198958828f146402f403386d6051c067802f155e00cc255805b012200340e1808c806709ec06c836b00b600cc4f68083024602c404c805b00b2012c49f8243132a095c15f830d0a2e178414389988107006c00683b1135e29441a2403384f6048c058802b06d6016c56a82bf0a2e146429a852303f6223c00d800d00660e8c1a3403380b60064041808502b600cc115822f045a23b452e891a850f05dc1e5427b80b6015c4714081846e095c2b6808105fa14942ab8a6d05260aea040c237010108b602d805711a224840648110828f033c557802f00b6051c116427984ee0c1a123c1af056616ca0a3cabd08fe12041208146848702c402d805900ae238c49f898504ae11f20a3c1e700b60dac04d809900b2015c0258a170162238c49f812301920afc12b85170a6a150c088898513b6120c23f80ab133223fc0b980710b26044c22b82fb057a051a116c98b06f6265a0f3c1ff0632079c139818f00b60dac04d8099012227b412181b3023e26cc16d822c84870274048859a845b016c02c805711c6223c4a8893f02b302a40ac41e780b605b40ff81c393da0eec0e0416d8122003404640cf819e016c489415982ea2b1a084c2bf04ae2822076c5150849033e0178aaf024e036402b80550272184a056c0ed0a661512055c099002e0b240a640418036003422380aa806708dc042402f805e0104019836b00b6015445c884b12de2b7402ec37112d500be019836b0036005c006802f0892111c1a2805d02060adc07f402f808200cc1b5809d01220fec1dc802f00bb016c02a8819117e0dc445e402f80660dac020809d01220fec27884f5153e13441de844b07720e8c1f1802f00ae015400b800d156e14bc081811f056a0174056842310420dc447040ad8d4218a4354867f1486066423b405d80b6015442c8913111e23fc05785c6808300cc017844d00b6005c00681d30386010455b805d155e265c489837b155611bc4c5861108262b2202ec44d00822adc01b805900ae05641ba894111ce24540928001157d010600b800d091a111c09880fe806700bc226805900ae0154084804103a6070c0198aaf079e00dc421885f104220ec05b8257084617dc0fd84af106a14340df81e70556214c53280990122056409885e68067) (ReplayFast.packedGroup 6 0x139c301861f0c22164a273c10b0c2512be330860d0c5210761448592865f026400b814f00e60cbc145841d0c1a164c314441d889e198c227810b0c1d0cbe33a844f0ced0c7614582c284bb1a8c22686510d5e1af42278453083a19a4356828909da144c2e9857b0562097420285fb0d31097612e89d9001610a40e384e7065e0c7220ec6af089e1af4328841d09da174c2bd89d9085215b414482b1093212ba2b6c4ed0ba6276421485d50b4e016402b86630c2215b446a46158cda0fa432e46118a0a0a2c32c82d70c3e13dc221830f0cbd107602d8057083a238a2fdc5050bed04de15c81368bef110c21d85f18132005c549814c8bdb016c02c8931084624da090c123024220c22f4c1bd02710d6e22184f680c70d6c03145118a2213a22f3c28d05ce0ab22f0c08d04a5174616d8a368a1b0484286436f8a0a0dba017c2db005d173616c82a28b93014455442138a0e084a286c169022508ee11d8a750a19171e223848e8803140c22084008a37065428d45c585c2295a2e1c0e90b1116fe17084f68b5327ec2d1c9d70b1116760d8848a8b370a2c2c9c0dd14f1161e2818a528a37101c06f840f0b5227ea245c2f505e60292200c46109150dbe16b851a831b22e4425812311bd059e0b3885706de218a0c1c4010445045e0c682d081af060c06b81168af315744508ab31031044e06481128abb15744108127119915760908123105d0dbe1b788588967157425987ce86e70dcc1bf88468adb12642734567801a006c02a805b06960e222b2c1d104050cc619883648ac3042c46f454d8a9a0a82265c2e5147d0c4e26583128abb101c20487ca8ab30cf420c454d83b20774013454581b227ca14bc28901c60a5a26ec4dd097e130c3a0453f8ae614fa2a1c76b0db6042c3e3453d889e11ca29bc357133509ae051826b0a67141423585008a5f102422789d288fb038c23e4519839614621e6c491159e0f32296c289055914ae00586088a4b015409e45218c6e131c32a400391be24d442589531172258c12e82ab024602c4001451f8812274a0f9c32303e60c9228dc2f10645146613082248a2b0ccc1d0450f81b229e2286c58b060d1396221841489bb2004263873e89b70664239435383320d4a268ca2d09d912ce20287e0895f0a2429d85ae891b053c0108224890f052421d44818512139a055c7330156130c399445788ae13b223fc07f02c911f62bc859488f30a2414a447587ba0292237c0e9077911661448458860b0f4c242424f8a9a16440cc82db13820b3c0a082e502c20c1403f8273049d117605f808c88b3074414a4457851227d2216c589052e0a243b1441b83320654371430d85be0c321d9c3b309d90a7614e86f888270d1c239429f853e200a206c2e7147d100e005868c880300840aa43fd947213b21fdc0e3145d0f462488ad0879b128c27443cb851217244f443c582ae0c0a1dec4ed041f17542b985a7041d0ede28789e887672b142ea435d81d20d564f48a5b060d0d4e1838a3109d50c26202830886a310145014111822204f21a7c477068f100c27743458bba177c2de8591063711dc271830686270d5c24e430f81d227ca186c28104a50c260748a0285ff12fc3f342ed95ae13b2165c28910e10b260cc8a3e858f1c7c07487dc857f05ec05242bd8016191a14fc4bf10090a760cb86d28537002c34342878332057a13dc25f0e39098e25f879e84bf12fc38c4247897e1fda121c4bf0fad083e272840e83d7175c2a441e78eb612fc3ae41c1830e279a0b3c167038107860168a6c8393098c53441a3824e159a0d0c0290b85007e224801e83030b7452a417583021782039c2d7139501c60388073058905ce0c78281064905be16c82ce82db0b6416841118236174409f410f87ba09ac25984d682130114081410589461e1a06dc4a30ff5033606680db098a1f0206dc801019b12fc54d40ab898e1f6a047c4050851020e22384168103129425487fe80eb1d2c3d280e90e0101763d98a670f59010605c8a14806f061c0824033839207b2017c21b049500ae03880cd02de157a005c05706d600cc01b80ab06ea239c4ed805700b200dc019802f001602ac46a836b00aa0dd4473837111c20ddc47581ff11ae017443680a90056036402088e908fe04e446681fb02ba0204469404186d6015c055837111c201541ba88e700ba21b406c8041027223340ae81270bf901061b580ab00ae0dc44708041089a090404c80910366015c02c80ab11aa0ddc475837111c207ec46981bf06d60dd447381ff11ae095c02e886d0152036404188e5065a0f2403a802b0096047c15f85170b26023c0b98a5109a22322055c05700aa2082047c04b142607a41ab80ab0bee142415b80db011d033e22584188167101c20640ab8d2a0d5c34c408f8c9a0d5c3294037805e0324005803300b2023c1ba8123015600dc4a081ff12b602c415f82570a2e14d450981fb124e15640df81e90386261c4d140ab805e023c09180d900ae015408881390c1a00bc04781230066015406c8057022204e42f4837706e201640258353015624f40d1891112ae02bc0b48108815700cc1a98357015600bc064808f0246015406c8057022204e406780b30bd20dac1bb800b00b2012c02e89b102da21d448b8907015207fc48482bf04ae145c5098593021e07aa0b6c05501b2)) (q (ReplayFast.packedGroup 6 0x215c1ba898c86db0db41b8885e87ab1b6438187bb0f6a1e3c28d877c879300cc10543bb829205b20d3c1a709110ece1f48476875f13b44ef8266846701dc03d8a7a845f08cc11788a6872301dc03d863f05be29f2169c07b00f20b4a1c7c2df14690b4e16b82d286d301ec03c82d905a9067e0118a1f033e10e21b3c21b05b600bc05ec251017a023219cc2e103b6092a197c393096907163ac84a30eb906fe0df81c505290cb6512847881730e241c580b90776286a05cc0bf01720e2a195c3f7035a123a18ec17b00e50c4e1788320806f287c01b8438822f061c08b4311894a0c4a185c441029d0c161958391099e0ce217ec0d508750ab61ea836684f3099c173857e84bb160c242423d9096049446f422791ae049442141e3949603f20e3c4c70e5d068e1e9851483430a34161419f830e05320c5c18b0235064638886c9033a1bea049c11b0232024c008806c80a30f6c19a8326809f013c02882b082e70e6450f416b8882118421d412d825a05a6069811882c3062408d415d88be0c1421c415b94022732024c04903bd055601380ef054504de16c82a682270364041410d84e60822083c49b092a25c2075c17b00f2031450c40e5896a089a05ac311061613da030c0610b150216139856480cb16b42c4404b80b6015c4668423122500c62ff84c70c2d00ae015803100ca195c042804b0d8619bc14486af00b2015c08381bd119a11cc483842106d216e2042c0310d51019601886a900621abc01580570096108c08381bd1199012e01580310d5e016c08381bd122500c6015868100ca1abc018844f0d4500c602580650d5e00c404280b50056015c02a8663051229e406c85e8816b183c227860c810b1abc01884ed0bbe1644015805900aa047c0ce830704e60aec55680d90aca0eca025c0310d5e012c221844509da17742de862d033211bc23b868f07d21a6a025c04b0d5e06740cc85fd0d5e00c402581990c3e0a2453c80d90b95019e02b80550271012e03286af09da177c2c883070bba16f423b84e30d5e13b42ef8591060e17742de8477016e012c181825902f20f1c22685d50a8e019c21d814100160fbc31983af02c1019e51185ea8063019422686af009617bc15e864306d613b42ea85dd0bbe151c2de85910c9a115422784530c9e019c17282e905ce191430e819908ee0ff405b85290a4602d40a08161050e00c407283a307de09e404240e58c920fa432a40b5887613d4168406793d61872032c6af09da17742de806709b6019430e407183ca127a032c6af00ce00ac03284ed0bba16f426d805700aa06f430f81390512143a033c02b0d010196357802b09da17742de8091013206ec032860709b617f2032c2bb002e003407e889e80c3160418e402b80ca194435e86af013a0264282802b08d613f403084ed0bba16f42ea8573012200340338a1f088a0e644df808b00e211cc05a866b098618e205ac0e513d101c631884c30c35019e27685dd0b7a0244006808d08e211cc30a828914f2039431283e90c65018621a85f080571af4357865100ca01c401584ed0bba16f404c8017029a10ec2218473031e13b42ea85a700c21984308861f10e2197a030c289002e0034081805700aa29e409b85b2805713b42ea85b10122003403382df011600ac33086630cb2187c0a18a328057002c27685dd0b7a11cc23880b50132005c0aa85d313b20bf4144845714f200d401582e502d6039431586290812109c4e982ab00c1039602c805702ae0574435402b851213b42e9857b055e29e422b800b0132005c0aa85dd0b7a17542c0857305fa01540728a2b08e202d401584fb1116215447d815b047a0682033c4ed0bba16f42e9857b0baa16042b982fd01d60b9427d847108e602d4072802b0b6216043308659081210bc14585cf0a760e3c258820d097a19aa015c00b13b215ec2d885810ae6012c14482ad055e019c352867b081210bc51985891452173c21281c7065a0f2401a825b0055019e086812502d216c42b980670a2e147429a8551033e27a40ab8a330225043602d805510b6126c43340e585fa015434f86630cee0a242c4831d055e068c08580e5109903ae00c809b01d6088c282850109da17742de85d313b217542b9809d08e6063c19182b909ae043433a86050cb2147c33b410d813a006c2c484f709760e7c22585b281d7141427685dd0b7a03aa030c05900aa20f4479806102ae153a075c17308e501c604c801700e601c40a740e58572183a038c0730a0a019432886af0d7a10ac0758443088a10dc27685d50bba15cc2c085a70b7a03942388071021a1984068862880e311cc313819100e104360068091011a27cc4e680e90c4a0eb41d2889280e311c423980b5001a0244046805900aa01c4313865f0d1e27f44f4815d07ca115c43e85c91029019632886af0d7a097435180650d65039633480eb088618bc34c80d181d227a2032c4ed0baa16042b9841f0846113c1978505089a034403880e50d5617dc32f8673051204342c48a29006a0192072c099002e01cc0a7857301d6110c32f8627051204344f480e500c903ae2828a9280e317e42fa807108862a4c2f940d18b4e27cc06880e90c3e17ac075828900cb002c08f805b00aa012c15c85ed108e078c032853b0a2e124c28440d181a20324207432f89da17542d3832f095e) (ReplayFast.packedGroup 6 0x435e4009851211f2000c00b0d16000430986b70002026404880090366000402b8055002e003407f85788013128c34080010132024402b80550d46002435781bb033a15740228664801300241f9804a8013111c00080990122140c0d9848e800f0654022400180161a2c04280090002015c02a82b7000e128409c805b00aa005c0068103067e0e22003c001056e001c03380d90d7a13ac2ea857313d21942033c0670013000404c8091026206e404180090d2d021635b804b898a1a42004c0090096102c340800100ae015400b800d07fa063c56481388097000415b80070012102c006801702060264048805700aa04e40c781b90096021425084eb0baa15cc2d389e913e61932042c05b00aa0212025c04b0c5e03a4329408587160fcc2b3404b84e61a04025861d0c660a242518277065a28f430d81d105ce188401786290c6210141e6404b84e61a04000805b00aa03a432a84a304ee28f431b82e70c8a19340ad83370712079c0fd802e8013001c00086810c6a0024025818f056e0d7432b404b8002012c15b86568097102c02b8055002e003414981030271002631a840b0002015c02a8017001a1b1432082b70206195c07489e90aee15cc2a5858b02721a0431a818f02be0c0c0a082e505ce156c33e4007800e016c02a86610cde19b4004804b0715002633684a109d60024025c3f3021900262ea85a700b601541c28337139a197c19f810c800f19840de86af0d02187c0cc866f00961342000c3550c26001c02a8057027a0afc00480b9000203e40e98643031e1a0426582aa80030004325865f0a52063c04286810136026417282fb147a0b6425085448173002402a8057027a0afc06c80b8829b27dc1448664817302e4332410d898a197205cc681031e0432004c00100ae015434e82bf027a03e40c786570cde002417285228013036434083b70cdd000600086bc800f06f414a40018a4a0d543408099002e000435780090c02001c172860305ce181416c842502d9001e205809900b2015c02a8017001a18342768a3f0baa177c2c085a70b2203fc2fe85cd0c0a053418089f302ae209425888ef000e231a004c0010d5e102c15f80d906a20afc29d805500ae04f43408099002e002417280b90cc20b9c33a85030a0205b40b7830b06e2043c21c40b985ca1a0404d80910cc20b9c33a81c102d900260c78355010a1a0402d805900ae01542a788d912c224bc4228a3d094202e41c5888102ea00244b2454f8d02063c181858d0bae021404d809905f60b642a284a109d5151602d805509060e2a000c46d0a8a13441aa868100b6016402b8055037a232c4858905105600041fe45458d020d540c78199052a17f2292c05700aa149406c813b0526102c2d9453f815e02c41fe4525877a149229dc057098514961aa82930816015c2618618821b016402a810c86ab015c02a840f0132024408f81b28537015c02a818c810b02141aa429580ae1492042c099012206cc14a829b031e100c00586810cb6002c2768085147e175415e82e70b4e19c42e685450d110a560c7800b0cb60a5415f435580ae015409e840f0a550a5606c84030d02016402a80f9057a043614489f706aa1284086408589da17542b9805900aa0a2414a808507f914a602b852391be0aae4b18059055624d228fc2b9057d14763a084c90f85146e2c284b688e30ae423842bf80aa015c09d407980f20afa28bc3db07ba28ea28ac0dd14390aa617082a88a270bc4287c2d7059d13c602e84ab12fd08be1178868839f08640e7427d897e09f2273ca8909dd054e0a9839489cb03a4387406180c20c0a1a7c3eb09520d3a261c00d002e015426144cf8f1e10c6262879e8053050c07480288343050c20384310341130e081813a896b27e454244b185ce0682257c8a30242233a252c7570de206643a44153897e054a014c5a30051127e37484bf0dcd0e5638c875d0fae11bc40241538e2e079c401846f0fa903de0a9843e81e303c407b80268347110c0d14115818a04520cfc395033d0576220815c84d7027c135449b88920e3224ac44b0ab109ae179826a878311241e0448788d2121a1e4c3c904110db607e8101008e139202fc36d00be262a116c199045912262258a40808b042c022441f888a26fa1afc28d13c509c62248568834713940d1843883cb111c24241c385ce06840ab8a3e822b0f6413840a981be0d4202fc41f132d00a6074815e801302a4014805f0a2e14d42cb806f009a05dc1e781c30846283c004811503ca0d7a23ac0a509a612d201bc399006d0206085808088e7080c0f6c26d03d911c60d5846a8627141416b831288d70a14194445f873200dc20c4153829a054c0c3843888bb141c5494455856a271a229c44701f2105a21bc03f08b910be06a817b029d04a601f808c81030374094853f13d1017602e8081085e10d625387fc885f0204402442b84360b6c1284425861615a2210c2dd149d011627781290a82177201ec045007a04ea137c26f01be038c379426f8e0e03743a8407d80fa01641378474883f0db41bd8858881f08f448743f7888a16fa1f4c33f019d0f961448a8a87b7086c25d43c3873212ea05fc4f1077e0f0c05f808a830705ec0c185cd06e303540a7427184e22982114c2290ab608920c4c503091104760c4811c83470ec40d1436d86da)))) (q (q (q (ReplayFast.packedGroup 6 0x25b20c6c5c301d216b2063c0c713c20ffa0bcc191032a066437240b7909622e4093890e809713b42ef85910bba16f40ce89fd08ee0ff418183c7016e05e412c804a81ef110427b40e581ca12e2079c44301ee035421f402781f6009a078c44b082e105419e80f0804f03cc01340b981720fec3c1418984be1c5a06dc4bf01b5060e263873683031fdc263873a82eb1c643eb846f0eb905be25184c70e7905b60d8846a82b7035407f4159872e02fa0a4c2b90291021615c808482ab111c1c6414b85660aa20a4c50714fd045623281a68103065c04040e785720e3a015c11501cd00a63d88149005200ac0e3844b137d05263c6814b029105362558916829700a40a58503029a1ec20a5c78d029605540a4c1490f6105563bd87b302aa1d2c02e828b0052111c4fb80d9082d0556229802882931c040a487ab09c2137c116414d805612240e3414b8ef61ecc3c687010dae13b40ca85df0b220c0c173876682931ecc3d8878d0e021eac2778199068904e609c8149074e0e94441414992ce0eb44424139910e25d41d48968821b1194081c4d70a0103be113890880930b9c0ce856306bd00a63d284f100920ae401487b2807b0bc4169851302da0ad422a8a5f06260dbc2e6823f007a072c13081a5035603bc2178027044a0e7408140e785e20acc086831306de0eec14281b480f30a1407340298f4e1b5c014874b14021652014c02900920bc40b680d700f1047e0d88074822b0064086c2f102da144c159831306de171413f818280f31e9c3b386d702160acc46f4001800201e2078c00101e1040e000847481d7000408a40e78002149a071c001091502ce000859c814b0004075409d8002055204cc00104d1024600081c8810b000410940758002029202fc00107e1009e0008026809301243d24059856e1712024c04900b200ac22287b30f1a1e9c3d587010f52066402dca430a790166024844900550126015804900521ecc3d8878d0f4e1eac3808199144216ec29e81c7097e1ea43d7805784360f0a02ac46114890126014804905b215a2024c7b30f4e01d41a840318a7210f2014c0290f6200ac2228031137e071a018c7b30f4a00c43a5846f0e0100c63c687b30ef600c43d5876705ce28fc0cc8700806300a401587b10a060fdc0e340298f4a012402a87b309421dec3d487b100621d2c0e3850505be0a041fd86d705720ca40c780290e0100c628281c705660b7414081db00610156024802b0f521dec3d987b1097e071c16f8407074609c438087ab0286144427480e70baa169c2d880b313de10cc228830480931ea43bd878d0ece1ecc14682e709da17542c082c302861c02018c2a9041626e4194402b8f4613143d8401b8002153200cc2d700e6052c0a48424802f11840c4400d867a15f2005c49106210006000800b05020064018800100360acc02b8055081e006400b800d00360004159829b01fe026404881750369006e1c0800d002e006407e800b00020a042ff800100ae01540c683190af1006602486bd00321284005800103fe0a040fb801b0056036427485d50ae60034048808b023e000402c805700aa1a5c07c805f00b60bc44b189351096237c0ac888880bf2874290405b8cb227a4322401b801600640fb80010502012435e84a109d217542d3800100360364015c4210055006e4f9801a8093040c042401b848a1a9a00cc00b0002016c02b80550036003400c82b5030204f4024834902ce1a2a024c00100b601541c583890ace0ee418b40198016000402c8055001a006414082b903be081a005c09d0016038c02f802b00b601541c4801b001a0fcc1a5805b00aa0e2402c82050032111c086804880170274071805900aa08140e8800b0272100a081c2b90001027635e84a101c6027408185b3029a1942081c00100ae0ae4261409d813a0744071810302de016402a815b0405040e00b800d037102760718017001a040c04e81b981fa020c015409d8206038c02f8001013a024402c8055001a00640b7815b040602140ef82df0a0a16641ff416f8a3e0002081c0e3001a005c081800102de0ae40fd85b3115105be00680170206015c02a84c3031a16cc30083bd0c15038e02f80e300020b74159850709060ca2071c05f0d7a1abc0b784a100020acc16e83e3068e11dc0c7809b8a0a0ca202fc05f0136000416e82b30372038c15141b9800205d628384471495017e04d86bd00be000402d80550d5e0e141c5833709420acc0ba833f0302015c02a84e90bba16f435b86130d2208f41d9417580020acc25081750d2e015c02a84e90baa169c20880d9031a184a0bac0010566128402b80550276036434b84110b561774274416f8002016402a82b30411026e32886650d7a026c02f410d937e000204dc10d0baa15cc316886f13d20364309809b0055043602d805509d612841c5405f80be0434041805f021a111c0008507002e003424781af03c5056e0008017001a1552086c10d0806002c000865b057214ac15982bd083a188a086c10d00022924015410d8806017c02c80550016080c0e8810d0273191c22b865a821b0264048805700aa03e40da840f0c11038e0008017001a141c08180ff05ba29fa02fc68b00b6015455d805e8173038c56d409b952e0002042c00100ae01540d7813c80cf110c20c404b8ad613241f740018d66) (ReplayFast.packedGroup 6 0x164426381c90606066439d41858f3e1e4c3c884050a2205f6251879a82e3009415b813d02b3081451f413d804a04e639584c70f3d012637587790f1601243f4412785aa04641b840698daa01a437f41258e7a131c3fe412183421f5c51787f0823b002c14f4119859e061416a40ff8676009a07ac1250242206a06ac70906ae1c52023c169008d031e27a84f3065502f605e824a813b1dfc3c883af0ed5026e0ee8a6a8117049c3654069832e06543cc403d900a13143e240338db21314374402b867a05642cc4025804a02744e4402585660b745478025005627240ec81db02e2141408e846309a61402012c9c903b61374547850505ba05f4159803301ea00f4238801b0b8a2724012832100d225540da4025804a0352034c50508e20c8c19081a504fe25540fb80750336134c25e4033806612844e481dd03b22a3c282817d05ba0acc01582a3011603fc0118069027a09244aa834b09760ed427b40698a0a01a40fa809b01c60c82045c9c903b60b7428282b303ba0a8c045802b006607640be8a8f02320cec2cc84a10a0a04e427d8585097a01441cd80e3018e27fa09cc9c509420c8c19089bb03ea031c1c383350271035627d85850376038a019c9c903b60b7428282b303ba0a8c01581d903a612b40f880ff01aa00cc0b8c4fb0a3500ce0c88321044600cc0fb817083e327240ed82dd0a0a16640cf41ed873a03ca0ddc39b097906e619383848107020c3ec411d823a141c19081f304fe06a403a419184fe06420dac3970975069e3eb8a850fe1068625187d3145e1fb20cfc51d098e1314398419d8e86131c4024171928a253c475890102e226220cdc05106660e6c1ff8382824f131c374411b8956046a04dc9bb013504962578127024a22720c9c3f9068605b6014816d03260de41bd88628327217c1be89a482430484411413d841204f41e481ed0a0e064604a831e8237046c014417d856613c2049c09310c505b64c8898d06fe215a023c0470691024e04988c481a7034c19141239322218c0b3837b055a2692049c123012505a6011801501fd058606c812d0822150c4754095812a027c0da413f847e146209ec20903da0c82095c47306410476283816c8237064408d408b940e11ac045411b909e25ec1ba89708233009c15141138dbe1f8c0cb870a81071c6c3c5877903421fca02fc9731272125c4c0400b827a1374089800b03ce0a2406d879d13ee017c38b80e90fa9017e06d81e7051227dc06c87170106036c27585dd0b7a1fd40cc835308ee138c40040178882005a022c21500bd002e02281b90015044e02c800a816310242404045808a02c40f380db016f13ac2ea8573016d02c626e81e704c6036c27585d50ae627a406c85d30af60a24027822b0a8e03341f48029097e091c058825e81c30b9c2588157147902de08989e88163288c0d340ab8e921be40688790809b0cfc1a64045897e05d2005c00b0fca002c373819f0016036c27487d50baa169c54687168017036c27485db0b6e0134022800b005101c60e68202809b02ac0268263008a137427884ab01b6127c038810b012502ae0cf84bf027d01360cf804501b605a4026817d021602dc04981fb040207fc0f880ab052608ac19c80b10232046c52f81610042027c11440b191a6235c46a882104ae078405885570ade09f206fc777011f131c3924045808a04f2038c2e103b61c2406f8053832a0472022c04505fd013625f87c8808b127c02681bb06d60112026c4bf0ff90116085826309da174c4ec8405084e023c1e780530bb616dc2ea85a701b601c425f83d106b21ae4148828f008a064c0cd819d0abe14c407085b5150a116a022c10b09da17742a080450256038402641bb833e090a026c53f009905a60cf816902fb12fc36e416989da17542b984bf0ea209bc4f4409391d6046c096809302fa23144318127122d02de05b80930ac102de2b0811b02d205f405b407189221334038419f8376067c26e42138dfa0674389419f81b612ac0cf82bb12fd002e3bb87730eea002c3b6419f8956036c0cf820b836e081448b419f85c2161a08ac503022900ae01e802a80c711140cf400580a60012026c04d00c500de2228036840f111422f413d827a1dda102c20508360a743cb42058df21b1c0ce870e83c71b3c06e86f483af0b6c2b441d382d229220a9c0470695026617c82f70131006e15b801a827f054c3ae413d897e1dd206dc0db027902760ed84dc80370274010801a827b04fc09e81b9856e171426e414b821610a209ec13d037606e209ec13d027e0acc16e84dd03b6052c186803f0bb104f609f84dd05c2076c24f879f04f6065408e80df04861f6a08ec4ed07fa1754139854708fe094a069c13d01a6047207ac1dd01ea108209fc13f03cd071e38c84a30e2906ee50280cc827f04fc0dc81bb069a0cfc06641538eee1f5c1f286e8827f054c0e380cd0896137426f89bf027d06ee0dd81c68397010453141c78372071c0a9414985be0a040a441c98e0a27cc38441c78eba1ddc17680cd01b20fa20e0c19708ed06ee25f81ba827f138425f87f50f3a08b438b40d3827e034c09e41bd945211e43b140138026075c2f041bb8faa11bc38b41b9805212a421a41a789da177c2c885dd0b7a27ac0cc82e905d60ff423b83ed07ce15aa01cc039040906461b9884906ee)) (q (ReplayFast.packedGroup 6 0xbd40c7805b008e079a02dc46f00b61f543e684d31561035e02080a905be0a0454181890a0a039c23880e305ea011a069c7570fa2139417640cf8f8e1d4c237870881931dfc07486f68153131c37684c700361c8423787328083006c020874f0d9a1bc4054875280830a4c54c82ed0081013e27084d904ea12fc26284c7051228f4571800b09d600d42ea85db0ba608442b985810b6e15ec160852d055e013c0df80c903aa154c29a8a130a1a07a406785090d2618f40198678819f0d64249849c819707143af40bf81ae062c21d405f926a041c02f40ad8196055c0568144807700ec097801b01f9024e1f58092817b0b1c3b040b7880e03a41e540af847605942a4854b13aa163c0578298811303744378197011101de03b81388107020c39140af84720c1a017c2db005d027615c8a5881370d841568331077d026601080978022077a049c337135902264eb8164810f29cc51940838e6a03a4377407790d208bc11b88ac80e3055c519406387be0f842804047805a0cba019c2db043610ac0438077059e046404c802d072612e2017c2f1146d005615c806b05020b7c038824a8027006c017874d002a00bc009878f0e0600cc3de819907fa13843e14015805e004c3c7870300661ef43b4800b08de1ed40cc832d147a0d4c173877d002a08e43984033803600bc381874d0ed21edc18487b5138a02da017c01b0066004c00584c9098a1304031802f008e13b42ea85df0ae616042c8877700b227a43c482e7078a12c2023c6f10dea1bdc2768adb075e115c2e980350af6011c2f34063898a05d2019c013086100be00a819e802700bc0cf82df002500be0cf8281003613b42ea857300c601640668033098a00bc381859b0ef9004e28284710572004a034c01b00b101061de876a80270a0416f830d0026010409540638dd21c643ae886f0eed01663ae8053898a1d32021c5070722014c192403f898a1efa00ac367008600fc00a806707b6145c1cf40558e3211bc3eb40538352047a025c0e9041e13a2024c507057206bc035811101a613d408a404386ce010c215404784b6084201cc3890052059c1b1816c806f0f641eb8500805b135426980748057015400b40278ff21c6c0cc87a0804b141404f80a105ea043200dc027053e006c01b80250092076c02c842b148e04dc044815a804b00dc00d82d904e2009c01285750072033c015821b00ae049a015c2d90b3203ec01580bf04420e64093401b80960124170803704e2009401b823305c2076c013802d00a6026c00d80630fe61fa4023844f0ff100b6012802c808f1e84023808280a703e41524039867e0cc402e81b7005212ac0a680391335012e012804905c200dc13882b7005b009c0164049804e0672023c78b05ce1de201cc11300d20d5c0bc402d805a1e8201bc027007900b602487f8804f012c17081db05420094025800b05c2009c13882b7036e025c0ed822b052600e427685d50b4e00dc0fe81ef005a05c406c816904920cdc1a0815b02e604840b0402d80520174091892b122e25144318047005a078405780930a16051a01bc04b004a002c01380970072076c0178339041a05c406c8053006e048201cc04b004a002c17080270466076c153803903de073c07a40398096009c15b82e103b6094c19c81cd140a00e204bc04b004a002c01381db094212ac0ff802f0672083450282e1054e014e27585d50b4e002c06c8037013a2a144f987de804f012c17081db0542012c012800b03b605f4013803f86ce00fc215402780a6009c0be82b702d2054c02582e103b6025c0af81fd0492064a04bc4ab03fe08041298129086e025c0dc405380960094170850301ee009c0be80d9056e076c05e815f04e60a0c0948251041a041402940bd804a009c02582e10a0603dc0be80d9056e1284029c4ef0baa169c0d281a6804f009402582e10b0e0adc0be81db004e0b8406c80330416071c029813c804f012c012800b02fa08cc170858703b603ec05e8219004e07b409682b7095607fc10080ff09da17742de81b7006603bc0c881851222066c3fb41a5898a0f52082c9c5020a04f413c81a1898a1dda0c8c033030a1fc43fb81910337065c109419188ee14f41d587b8830b1314271820508ee1ef20bec04b03b605c617082a682bf012c17081db04a6072c19c4139845e229207ac00d004d012e02580f5033d01562f2816a80970094025800b033e015409c815909da17542ef85810b22037c1d782e709620c0411889dd0e71012e012800b0096057a0b7c733098e1f5a0afc15909da17542ef81390b0216440c080df05ce099c2068301033208c437641598e4e131c3c4413d82fa1e7a082c1050f1103d6012800b05b209c4025c04b02b226d40ee80250b9a036416c82e505a2050407a89d1027a04e43fb871909da07ac143413d830a16bc2a385a7098e0724143873a81eb0b6417282d10b9a0b3c110815b033e00ae16c836901f600ac013404b82b20b9409e816f05b20b4415b80d7004a06dc0a082050dd21ad43fb87190d7213b402585d506d6151c0af80d9026e07e40fd805d01e905be16c815905ca0b4409e82b701ae00940db820502e204dc0fc81fb011605bc07a41718282036427683fd0baa09dc2a389f082b300940b8813d02b227442e680d903221fdc1648718832313b42ea85df0b4e) (ReplayFast.packedGroup 6 0x14005801b0e9e1dac3c884ed05da17542c080230efe00640b7402383861c1200ec023000a002c01587d10f2213b42ea85d30bba15cc2d8857b13b216f4017876b0fa61f1c4f48479006a00c400e87cd089e14bc29e8a330162102407680ad0932179a018c02b0fae13143da402f8056006c3a7402b803600ac0178053004600bc01584c509da17542b9876901a2004c22c86f4805f006c1ca402b80360e540278023804600f400e829e804b124440140238fb21fa40ce87f90fe600843bc844f0b421bac011853d031e009c282809c804716e42d3830f0e35008600d875e803b2ac427c8a448033174427d8a3a802f087425b400f8142011a002c005033e007450280050036017c0278054800b003c28282df0b32007400280e7057201ac14082f3079212840104005800a005c24d800e802f067c002801b003a141422483f3078229340d88a0500322a640334005800a006c00b801d06d60054282804100ee13b422585d3137a2764045805f02b206042cd86f50a5e1c22010c5050036008a00bc02500e60bc42828017013e02840c38102802f005c00d82d705e20014012802b057201cc00e8039029e008404c8225002609ac0268040805701cc189836f04fe0c742468512804b005c17882d3000a006c012831306de0a1413f831d00ea144c03980470442053c04b8012804b0ae400b801b05ae141402f819f00da022c2cc877707ca1f5a00bc50505ae0bc451b801d000a00ac00980250a26005c10a813f03f207ec0178063071500be17882d7008601ba012c2f10a0a00dc16b8a3705a601bc2898025008900ae28282d705e228dc002828101ce126c19289bb00dd007600d801d001e141416f859900ba008e03687190eba012c3eb401d803a006c02e802b0eee1c643ae802f0f12017428a80230dd100be00d875d0d760b5c277804b0baa1f5c2b9808510de1ba2015c023000a0174275808f0ba627642ea801b005200ac363870d0e120354204814a805715cc02f886f0115008e15c84f0803b006c02f805d01be12ac00d802909da17742de8023003a131c045841d0dd9008e15c897e803b00743bb8719083a1ba200ec75d0de21b340118756801f006c03b40058036001400e807b001e2a040ef801307861372002c0050062141400d802b05be01f41ad8a988057006c00280d90056294454c402b806200bc0cf807909b90016018802b000a067c03ec50509fa039a03cc2b908ce11a403c839900fa06ac0168ab080fb141452c831f05e613fc072402b806211340178001003600ac53b842c80571d5c3ae89cf03ce00a4027833f040d0016018844d005e000400d84ed0baa17742b985bd000a00ac21689fd0de100c6018801b148a01de00981d100b2115c038c1a10ed100c626e841f019900be01782d70a0a27940cf402f806200bc06d403185e214141408a95031e0b5c00080e7003613a42ea857300621404226835b00e100c601782f10a0a0a0454a80e7000200c44dd84d680e3104c3ab86e30fa20a5c3b84067820222e2030c143010d017e39084c70eb901460798066802b1fc402f87f300a200a400a807100c21e0c50287cd0fbe063438640718a060b6c03085990f9a1f7c184870c802b00543ca84ed0bba177c2de85910fd61c340cc831a80c313143dd401580a2018403880290f061fac03b84e703a21dbc186801500fe1b84044870c80ef128c3f6407180c201440aa87cd017205243704061805e0182037c51304d60bc428284d70a02045c299406d8b32013a030c4bf0fdd017e263873880a3006c3aa403b80021fe201cc2cf02a100c61778095152900ae36685890da10016002875680470fac0e04019862a11ea00bc2df064208fc2874011835a0fd42e340058b121e12001c0710a79000600b80030056000c00d844108c20bf401d8a870a06121c21c816b06da121412e8131014a0bdc2808001005a01f40d181090405000e008800508c2000c281850102d605ec543802d02390016008846102d6297c2818501088210e40878051003600c400180a7035a031406080bb0576046c1b581e5153221a445b88af1162205c44c88bb116a01bc1e3825502ee108c002401188c2140c220825d150e11842818441003205fc172800302d60b3403680a304da0bdc0d9816b14be050422084610872014401880030a0629442f18023002204d424284b700160e843ff83f30956017a008c0230022006c0c78a650276024401c84ab03f60fcc009808d049a020c03b872d0e4601843944083817a131c041409187622842036ca870a06057403a4031950e140c000815d0121006607584848003030c230850308821404132843907ba00040b5400388c2140c22084850152118400b8441003206a40188503150e02cc28081b100ea13540b585e300460e8400885e504ca01f40d780bf07e6090403680028153118400c8441014202a420083d3006102a628180a108c20064220803107ba02d4280405b843e0b8a027c04f00361d143b5876d06121bd2027c01b00b6002c05484ed0baa15cc2c085a70156013c378874f0ea627cc0e180cf05b6086c0648a3f05ca0b3a064c2db04e21292027c4ed0bbe164400580a905da115c0e8803301920b9c0278300819f1d1c064842c80b702a416f8041097e006c0a482811506034c06780d70a0a039c238809d01c6))) (q (q (ReplayFast.packedGroup 4 0x6c00387930df2002c3a482cb0f2200343cb84ed05da17542ee80d90b6216f41f4800300521e54522844d139e1e7a006c0070df21d2416587910d06002c20e86d3001303c42248503022a0044023802d002e01d2003c0190002001c50284aa800f005400c801d0002006c00f86f10ea600241f480d9001a001c366400d80020cfc0068249026625fa004c75308960024014401f8016005400c801d09d617542c0832d15c6074400f87e70e1203843c080330305007e00c8015003a000457180d9092a0fa401483650a6d007600084a7140a00a200cc01303a2006c00c832d00b100660e884570195005600a80010ffa0174502803e802b002c27585d50b0200541968ae303a2004c38a80e10f0e00cc092401580361d62007c21b053d000600080690002005401040018002003c00ac01b009e0e52007c001004a067c00c801303a229dc0de4001807a00043ff8029095601743f4801d0892002604d853680031de40008023003a1fa4012801b007a112400f827100121bac08a80c7001e00aa000c01d00020dac00a87e909661ffc011802f00921baa017c5950b4a1de44ec857b051202c408582b1093210a2012c02f0ffe009400e8001004600c438d8779016e1fca018c021005f0014005402380461f62015c02d00ea12dc10b805a8047) (ReplayFast.packedGroup 3 0x5600380130ff21e2c38d802700c21fa2009c19d05be141401e859900010046375871b01ba00442238013002a1e2c22e87a1032a075c0578742802b001c22380dd0b12050c2d485710aee0654513854b0f420b140b18235137e1d0a009c46d00750046236803b0dd6001c009878b033a004401e40138fb21c6c06e84b480230b6c138400d8ebe1de43fc87e901021c6a005c0050016000c3b2400b800a006c000800b001a1d143338011088e140c27685d50ae6037c52081bd085a07440f180090025004600680290ee21bd40cc834f0eed00360028002800f1fcc00380030edd001e00287f28007000c00384ce8007)) (q (ReplayFast.packedGroup 2 0x32003c03d0002001c35f8009053d001e00987f9000e009c0078a0500521c6c00987a1100a0fac116847704ee16ec3a184bf0b3e200c3f4839900ae1ffc02e809300a1003e38d801b0ebe1f640748805033a12fc40180570fd201943c54007802a001c3f4871b00261fe43d0844f09b617040ce800f049d) (ReplayFast.packedGroup 0 0x380050002000c0384001800228140054007800e1bac00d875f0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15996 : (runProg 6 (evenMask 217) (s15996,get4 s15996 0) p15996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h54 h64 h78 h84 h108 h114 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s15996 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5857 u50 50) u114 114) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1016 84),(R Z2081 u120 120),Z3986⟩,⟨⟨Z268,(R Z6992 u28 28),Z268,Z268⟩,(R u84 Z1219 84),Z2495,(R (R Z4446 u50 50) u114 114)⟩,⟨⟨(R Z489 u78 78),(R (R Z7393 u44 44) u108 108),(R Z489 u78 78),(R Z489 u78 78)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u127 (R Z3261 u125 125) 127),(R (R (R Z4996 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z740 71),(R Z7768 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1839 u44 44),Z3591,(R (R (R Z5553 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6760 u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1067,Z2204,(R Z4066 u78 78)⟩,⟨⟨(R u71 Z331 71),(R (R Z7078 u44 44) u108 108),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1336 u89 89) u122 122),Z2666,(R Z4594 u107 107)⟩,⟨⟨Z547,Z7532,Z547,Z547⟩,Z1654,Z3372,(R (R Z5202 u50 50) u114 114)⟩,⟨⟨Z780,(R (R Z7838 u44 44) u108 108),Z780,Z780⟩,Z1920,Z3665,(R (R (R Z5641 u50 50) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6825 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1104,(R u126 Z2377 126),(R Z4246 u124 124)⟩,⟨⟨(R u71 Z365 71),(R (R Z7163 u44 44) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1469 u30 30) u61 61),(R u62 (R u54 Z2780 54) 62),(R (R Z4698 u115 115) u120 120)⟩,⟨⟨Z599,(R (R Z7623 u44 44) u108 108),Z599,Z599⟩,Z1751,Z3437,(R (R (R Z5300 u50 50) u114 114) u120 120)⟩,⟨(R u1 Z817 1),(R Z1974 u118 118),Z3764,(R (R Z5739 u50 50) u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z6878 u44 44) u108 108),Z163,Z163⟩,(R u71 Z1158 71),(R u127 Z2430 127),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z455,(R (R Z7268 u44 44) u108 108),Z455,Z455⟩,(R u126 Z1544 126),(R u54 Z2891 54),(R (R Z4877 u50 50) u114 114)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7734 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z1813 u107 107),Z3505,(R (R Z5415 u120 120) u124 124)⟩,⟨Z928,(R u71 Z2022 71),Z3866,(R (R Z5794 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6716,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z1021 84),(R u57 Z2095 57),Z4002⟩,⟨⟨Z292,(R (R (R Z6997 u28 28) u44 44) u108 108),Z292,Z292⟩,(R u57 Z1239 57),(R Z2503 u108 108),(R Z4478 u107 107)⟩,⟨⟨Z499,(R (R Z7440 u44 44) u108 108),Z499,Z499⟩,Z1633,Z3317,(R (R (R (R Z5023 u50 50) u78 78) u107 107) u114 114)⟩,⟨⟨(R u71 Z748 71),(R (R Z7792 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1868 u108 108),Z3614,(R (R (R Z5574 u50 50) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6775 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1075,(R (R Z2213 u44 44) u59 59),(R (R Z4086 u78 78) u107 107)⟩,⟨⟨(R u7 Z335 7),(R (R Z7091 u44 44) u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1340 u122 122),Z2683,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z7561 u44 44) u108 108),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1658,Z3384,(R Z5233 u124 124)⟩,⟨⟨Z794,(R (R Z7849 u44 44) u108 108),Z794,Z794⟩,Z1931,Z3710,(R (R Z5681 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6843 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1119,(R u126 Z2388 126),Z4270⟩,⟨⟨(R u1 Z389 1),(R (R Z7184 u44 44) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1476,(R u62 (R u54 Z2792 54) 62),(R (R Z4746 u78 78) u115 115)⟩,⟨⟨Z641,(R Z7645 u28 28),Z641,Z641⟩,(R Z1762 u114 114),Z3454,(R (R Z5346 u50 50) u114 114)⟩,⟨(R u65 Z840 65),(R u7 Z1990 7),Z3825,(R (R Z5758 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z6897 u44 44) u108 108),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1169 71),(R u127 Z2443 127),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨Z459,(R (R Z7287 u44 44) u108 108),Z459,Z459⟩,Z1558,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R Z4891 u50 50) u114 114) u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z7743 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1817 u107 107) u115 115),Z3521,(R (R (R Z5458 u50 50) u91 91) u114 114)⟩,⟨(R Z940 u20 20),Z2044,Z3895,(R (R (R (R Z5805 u50 50) u107 107) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6725,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1046,(R (R (R Z2162 u44 44) u46 46) u58 58),Z4022⟩,⟨⟨(R u71 Z319 71),(R (R Z7023 u44 44) u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),(R u57 Z2518 57),(R (R Z4530 u50 50) u114 114)⟩,⟨⟨Z514,(R (R Z7464 u44 44) u108 108),Z514,Z514⟩,Z1642,Z3337,(R (R Z5037 u78 78) u115 115)⟩,⟨⟨Z762,(R (R Z7813 u44 44) u108 108),Z762,Z762⟩,Z1894,Z3619,(R (R Z5611 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6791,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u54 Z1080 54),(R (R Z2318 u46 46) u61 61),(R Z4106 u78 78)⟩,⟨⟨(R u7 Z340 7),(R Z7118 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1365 u28 28) u59 59),Z2738,(R Z4666 u124 124)⟩,⟨⟨Z584,(R Z7590 u28 28),Z584,Z584⟩,(R u65 Z1689 65),Z3390,(R (R Z5262 u50 50) u114 114)⟩,⟨Z804,Z1951,Z3735,(R (R (R Z5695 u50 50) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1127 u118 118),Z2403,(R (R Z4290 u50 50) u114 114)⟩,⟨⟨(R u1 Z402 1),Z7208,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1496 u89 89) u125 125),(R Z2850 u63 63),(R (R Z4820 u50 50) u114 114)⟩,⟨⟨(R Z649 u78 78),(R Z7690 u28 28),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1768,Z3472,(R Z5379 u120 120)⟩,⟨Z864,(R u7 Z1996 7),Z3854,(R (R Z5768 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6923,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1175 71),(R (R (R Z2475 u44 44) u46 46) u64 64),Z4374⟩,⟨⟨Z470,(R (R Z7328 u44 44) u108 108),Z470,Z470⟩,(R u127 Z1583 127),(R u126 Z3202 126),(R (R (R Z4946 u50 50) u78 78) u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z7752 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1822,Z3563,(R (R (R Z5488 u50 50) u91 91) u114 114)⟩,⟨(R u84 Z1005 84),Z2061,(R Z3915 u91 91),(R (R (R Z5825 u50 50) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6744 u44 44) u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R (R Z2187 u105 105) u122 122),(R Z4042 u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z7043 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2629,(R Z4570 u115 115)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z7497 u44 44) u108 108),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1649,Z3352,(R (R (R (R Z5044 u50 50) u78 78) u114 114) u120 120)⟩,⟨⟨Z774,(R (R Z7827 u44 44) u108 108),Z774,Z774⟩,Z1905,Z3645,(R Z5636 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6811,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u54 Z1089 54),(R (R Z2342 u105 105) u125 125),(R Z4194 u91 91)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1437 84),(R (R Z2769 u118 118) u125 125),(R (R (R Z4683 u50 50) u114 114) u120 120)⟩,⟨⟨(R Z594 u108 108),(R Z7596 u28 28),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1735 u50 50),Z3427,(R (R Z5286 u50 50) u114 114)⟩,⟨(R Z808 u78 78),Z1961,Z3759,(R (R Z5722 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6865 u44 44) u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1137 7),Z2423,(R Z4314 u91 91)⟩,⟨⟨Z440,(R Z7248 u28 28),Z440,Z440⟩,(R u126 Z1533 126),(R u54 Z2882 54),(R (R Z4853 u50 50) u114 114)⟩,⟨⟨Z654,(R (R Z7714 u44 44) u108 108),Z654,Z654⟩,Z1779,Z3498,(R (R (R Z5403 u50 50) u114 114) u115 115)⟩,⟨(R u84 Z892 84),(R u71 Z2013 71),Z3861,(R (R (R Z5777 u50 50) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6959,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1198,Z2482,(R (R Z4399 u50 50) u114 114)⟩,⟨⟨Z482,(R (R (R Z7358 u28 28) u44 44) u108 108),Z482,Z482⟩,(R u127 Z1595 127),(R u127 (R u123 Z3254 123) 127),(R (R (R Z4985 u50 50) u78 78) u114 114)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1830,Z3570,(R (R (R (R Z5497 u50 50) u91 91) u114 114) u124 124)⟩,⟨(R u84 Z1010 84),(R Z2077 u120 120),Z3943,(R (R (R Z5841 u50 50) u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5858 u50 50) u114 114) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z1017 84),(R Z2082 u120 120),(R Z3990 u91 91)⟩,⟨⟨Z269,(R Z6993 u28 28),Z269,Z269⟩,(R u84 Z1220 84),Z2500,(R (R Z4448 u50 50) u114 114)⟩,⟨⟨(R Z491 u78 78),(R (R Z7407 u44 44) u108 108),(R Z491 u78 78),(R Z491 u78 78)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u127 (R u126 Z3293 126) 127),(R (R (R Z5006 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z742 71),(R (R Z7772 u44 44) u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1865 u108 108),Z3595,(R (R Z5560 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6762,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1070,Z2207,(R Z4074 u78 78)⟩,⟨⟨(R u71 Z332 71),Z7080,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1337 u89 89) u122 122),Z2671,(R (R (R Z4598 u50 50) u107 107) u114 114)⟩,⟨⟨Z548,(R (R Z7542 u44 44) u108 108),Z548,Z548⟩,Z1655,Z3373,(R Z5206 u124 124)⟩,⟨⟨Z783,(R (R Z7843 u44 44) u108 108),Z783,Z783⟩,Z1924,Z3689,(R (R Z5657 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6835 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1107,(R u126 Z2380 126),(R Z4254 u91 91)⟩,⟨⟨(R u71 Z368 71),(R (R Z7167 u44 44) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1470 u30 30) u61 61),(R u62 (R u54 Z2781 54) 62),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z609,(R (R Z7627 u44 44) u108 108),Z609,Z609⟩,(R Z1759 u114 114),Z3441,(R (R (R Z5301 u50 50) u114 114) u124 124)⟩,⟨(R u1 Z823 1),(R Z1975 u118 118),Z3789,(R (R (R Z5740 u50 50) u114 114) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6879 u44 44) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1163 71),(R u127 Z2435 127),(R Z4338 u91 91)⟩,⟨⟨Z456,(R (R Z7274 u44 44) u108 108),Z456,Z456⟩,(R Z1547 u78 78),(R u54 Z2894 54),(R (R Z4883 u50 50) u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R Z1814 u115 115),Z3506,(R (R (R Z5425 u50 50) u91 91) u114 114)⟩,⟨Z932,Z2030,Z3868,(R (R Z5800 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6717,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z1022 84),Z2136,Z4010⟩,⟨⟨(R Z294 u78 78),Z7006,(R Z294 u78 78),(R Z294 u78 78)⟩,(R u57 Z1242 57),Z2504,(R (R Z4490 u50 50) u114 114)⟩,⟨⟨Z503,(R Z7446 u28 28),Z503,Z503⟩,Z1635,Z3319,(R (R (R Z5027 u78 78) u107 107) u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z7799 u44 44) u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1869 u108 108),Z3615,(R (R (R Z5575 u50 50) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6783 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2295,(R Z4090 u78 78)⟩,⟨⟨(R u7 Z336 7),(R (R Z7103 u44 44) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1358,(R (R (R (R Z2713 u114 114) u115 115) u120 120) u124 124),(R (R Z4626 u50 50) u114 114)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z7562 u44 44) u108 108),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u1 Z1666 1),Z3385,(R (R Z5241 u50 50) u114 114)⟩,⟨⟨Z801,(R (R Z7851 u44 44) u108 108),Z801,Z801⟩,(R u54 Z1936 54),Z3713,(R (R Z5687 u50 50) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6844 u28 28) u44 44) u108 108),Z88,Z88⟩,(R Z1124 u118 118),(R u126 Z2391 126),Z4274⟩,⟨⟨(R u1 Z392 1),(R Z7192 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1481,Z2826,(R (R Z4778 u50 50) u114 114)⟩,⟨⟨Z644,(R (R (R Z7648 u28 28) u44 44) u108 108),Z644,Z644⟩,(R Z1763 u114 114),Z3456,(R (R Z5357 u50 50) u114 114)⟩,⟨(R u65 Z843 65),(R u7 Z1992 7),Z3830,(R (R Z5759 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6901,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1171 71),(R Z2449 u107 107),(R Z4354 u91 91)⟩,⟨⟨Z460,(R (R Z7288 u44 44) u108 108),Z460,Z460⟩,Z1559,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z4892 u50 50) u114 114) u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1818,Z3545,(R (R (R Z5467 u50 50) u91 91) u114 114)⟩,⟨(R Z942 u20 20),Z2047,(R Z3899 u78 78),(R (R Z5817 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6727 u44 44) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1049,Z2180,(R (R Z4026 u50 50) u114 114)⟩,⟨⟨(R u71 Z320 71),Z7024,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1288,(R u57 Z2521 57),(R (R Z4531 u50 50) u114 114)⟩,⟨⟨Z515,(R (R Z7470 u44 44) u108 108),Z515,Z515⟩,Z1643,Z3339,(R (R Z5039 u78 78) u120 120)⟩,⟨⟨Z764,(R (R Z7814 u44 44) u108 108),Z764,Z764⟩,Z1900,Z3620,(R (R (R Z5619 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6794,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1082,(R (R Z2320 u46 46) u61 61),(R (R Z4110 u78 78) u120 120)⟩,⟨⟨(R u7 Z342 7),(R (R Z7124 u44 44) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1431 84),Z2761,(R (R (R Z4674 u50 50) u114 114) u115 115)⟩,⟨⟨Z586,(R Z7592 u28 28),Z586,Z586⟩,(R u65 Z1692 65),Z3415,(R (R Z5271 u50 50) u114 114)⟩,⟨(R Z805 u78 78),Z1954,Z3739,(R (R (R Z5696 u50 50) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6852 u44 44) u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1128 u118 118),Z2406,(R Z4294 u115 115)⟩,⟨⟨(R u65 Z415 65),(R (R Z7211 u44 44) u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1497 u125 125),(R u127 Z2865 127),(R (R Z4832 u50 50) u114 114)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1770,Z3488,(R (R (R Z5384 u50 50) u107 107) u114 114)⟩,⟨(R Z885 u20 20),(R u71 Z2007 71),Z3858,(R (R (R Z5774 u50 50) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6928 u44 44) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1182,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4382⟩,⟨⟨Z476,Z7329,Z476,Z476⟩,(R u127 Z1588 127),(R u126 Z3203 126),(R (R Z4949 u78 78) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z7753 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1824,Z3564,(R (R (R (R Z5494 u50 50) u91 91) u114 114) u115 115)⟩,⟨(R u84 Z1007 84),Z2067,Z3919,(R (R (R Z5826 u50 50) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6746,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1058,(R (R Z2188 u108 108) u122 122),(R Z4054 u78 78)⟩,⟨⟨(R u71 Z328 71),(R (R Z7049 u44 44) u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1326,Z2632,(R Z4578 u120 120)⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z7505,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,Z1651,Z3353,(R (R (R (R Z5045 u50 50) u78 78) u114 114) u124 124)⟩,⟨⟨Z775,(R (R Z7828 u44 44) u108 108),Z775,Z775⟩,Z1909,Z3649,(R (R (R Z5638 u50 50) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6814 u44 44) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u54 Z1092 54),(R (R Z2344 u105 105) u125 125),(R Z4218 u107 107)⟩,⟨⟨(R u71 Z362 71),(R Z7134 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1443 u91 91) u124 124),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z4684 u50 50) u114 114) u120 120)⟩,⟨⟨(R Z596 u108 108),(R (R Z7601 u44 44) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1740,Z3428,(R (R Z5292 u50 50) u114 114)⟩,⟨Z809,Z1963,Z3760,(R (R Z5726 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),(R Z2425 u63 63),(R Z4322 u91 91)⟩,⟨⟨Z450,(R Z7250 u28 28),Z450,Z450⟩,(R u126 Z1535 126),Z2885,(R (R Z4862 u50 50) u114 114)⟩,⟨⟨Z657,(R (R Z7723 u44 44) u108 108),Z657,Z657⟩,Z1787,Z3500,(R (R Z5404 u50 50) u114 114)⟩,⟨(R u84 Z901 84),(R u71 Z2016 71),Z3862,(R Z5783 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6967 u44 44) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1203 u20 20),Z2484,(R Z4402 u115 115)⟩,⟨⟨Z486,Z7367,Z486,Z486⟩,(R Z1600 u91 91),(R u127 (R u123 Z3255 123) 127),(R (R Z4986 u78 78) u115 115)⟩,⟨⟨(R u71 Z733 71),(R Z7761 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1831,Z3572,(R (R Z5526 u50 50) u114 114)⟩,⟨(R u84 Z1011 84),Z2078,Z3947,(R (R (R Z5853 u50 50) u114 114) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5860 u50 50) u114 114) u120 120) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z1019 84),(R u57 Z2086 57),Z3994⟩,⟨⟨Z270,(R Z6995 u28 28),Z270,Z270⟩,(R u84 Z1225 84),(R Z2501 u108 108),(R Z4462 u124 124)⟩,⟨⟨(R Z492 u78 78),(R Z7413 u28 28),(R Z492 u78 78),(R Z492 u78 78)⟩,(R (R Z1630 u30 30) u64 64),(R u127 (R u126 Z3294 126) 127),(R (R (R Z5015 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z7778 u44 44) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1866 u108 108),Z3608,(R (R Z5566 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6769 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1072,(R (R Z2210 u44 44) u59 59),(R Z4078 u78 78)⟩,⟨⟨(R u71 Z333 71),Z7083,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1338 u89 89) u122 122),Z2672,(R (R Z4602 u107 107) u115 115)⟩,⟨⟨Z551,(R (R Z7548 u44 44) u108 108),Z551,Z551⟩,Z1656,Z3375,(R (R (R Z5216 u50 50) u91 91) u114 114)⟩,⟨⟨Z790,(R (R Z7844 u44 44) u108 108),Z790,Z790⟩,Z1925,Z3707,(R (R Z5666 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6839 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1113,(R u126 Z2382 126),Z4258⟩,⟨⟨(R u71 Z369 71),(R (R Z7168 u44 44) u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1472 u30 30) u61 61),(R u62 (R u54 Z2786 54) 62),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z620,(R (R Z7628 u44 44) u108 108),Z620,Z620⟩,Z1760,Z3445,(R (R (R Z5321 u50 50) u91 91) u114 114)⟩,⟨(R u1 Z825 1),(R u7 Z1984 7),Z3823,(R (R (R Z5741 u50 50) u114 114) u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6880 u44 44) u108 108),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u71 Z1165 71),(R u127 Z2437 127),(R (R (R Z4346 u50 50) u91 91) u114 114)⟩,⟨⟨Z457,(R (R Z7279 u44 44) u108 108),Z457,Z457⟩,Z1553,(R u57 Z2947 57),(R Z4884 u115 115)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z7738 u28 28),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z1815 u107 107) u115 115),Z3517,(R (R (R Z5437 u50 50) u91 91) u114 114)⟩,⟨Z935,Z2032,Z3875,(R (R (R Z5803 u50 50) u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6719,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4014 u107 107)⟩,⟨⟨(R Z295 u78 78),(R (R Z7012 u44 44) u108 108),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u57 Z1248 57),(R Z2505 u108 108),(R Z4506 u124 124)⟩,⟨⟨Z509,(R Z7448 u28 28),Z509,Z509⟩,Z1638,Z3326,(R (R (R Z5030 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z751 71),(R (R Z7808 u44 44) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1870 u108 108),Z3616,(R (R Z5592 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6786,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1077,Z2310,(R (R (R Z4098 u50 50) u78 78) u114 114)⟩,⟨⟨(R u7 Z337 7),Z7107,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1363 u28 28) u59 59),Z2719,(R Z4630 u115 115)⟩,⟨⟨Z575,(R (R Z7584 u44 44) u108 108),Z575,Z575⟩,(R u1 Z1672 1),Z3386,(R Z5245 u124 124)⟩,⟨Z802,Z1937,Z3715,(R (R (R Z5693 u50 50) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6845 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1125 u118 118),Z2401,(R Z4278 u107 107)⟩,⟨⟨(R u1 Z398 1),(R (R Z7198 u44 44) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1487,Z2838,(R (R Z4793 u50 50) u114 114)⟩,⟨⟨(R Z646 u78 78),(R (R Z7663 u44 44) u108 108),(R Z646 u78 78),(R Z646 u78 78)⟩,(R Z1764 u114 114),Z3458,(R (R Z5367 u50 50) u114 114)⟩,⟨(R u65 Z849 65),(R u7 Z1993 7),Z3833,(R (R Z5762 u50 50) u114 114)⟩⟩,⟨⟨⟨Z189,(R (R Z6913 u44 44) u108 108),Z189,Z189⟩,(R u71 Z1172 71),Z2454,(R (R Z4358 u91 91) u120 120)⟩,⟨⟨Z462,Z7313,Z462,Z462⟩,(R Z1579 u63 63),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R Z4931 u50 50) u78 78) u114 114)⟩,⟨⟨(R u7 Z714 7),(R Z7749 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1819,Z3546,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114)⟩,⟨(R (R Z969 u91 91) u115 115),Z2048,Z3907,(R (R (R Z5823 u50 50) u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6728,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R (R (R Z2183 u105 105) u108 108) u122 122),(R Z4030 u115 115)⟩,⟨⟨(R u71 Z321 71),(R (R Z7031 u44 44) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2620,(R Z4554 u107 107)⟩,⟨⟨Z518,(R (R Z7479 u44 44) u108 108),Z518,Z518⟩,Z1644,Z3341,(R (R (R (R Z5042 u50 50) u78 78) u114 114) u115 115)⟩,⟨⟨Z770,(R (R Z7819 u44 44) u108 108),Z770,Z770⟩,Z1902,Z3635,(R (R Z5626 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6802 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u54 Z1086 54),Z2325,(R (R Z4114 u78 78) u124 124)⟩,⟨⟨(R u7 Z343 7),(R Z7130 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1432,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z4681 u50 50) u114 114) u120 120)⟩,⟨⟨Z589,(R (R (R Z7593 u28 28) u44 44) u108 108),Z589,Z589⟩,(R u65 Z1698 65),Z3422,(R Z5275 u124 124)⟩,⟨(R Z806 u78 78),Z1955,Z3756,(R (R Z5711 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6853,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1132 7),Z2408,(R Z4302 u120 120)⟩,⟨⟨(R u65 Z418 65),(R (R Z7223 u44 44) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1498 u89 89) u125 125),(R u127 Z2866 127),(R Z4836 u124 124)⟩,⟨⟨Z651,Z7698,Z651,Z651⟩,Z1771,Z3489,(R (R Z5391 u50 50) u114 114)⟩,⟨(R (R Z887 u20 20) u50 50),(R u71 Z2010 71),Z3859,(R (R Z5775 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6942 u44 44) u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1191,(R (R Z2479 u44 44) u64 64),(R Z4386 u107 107)⟩,⟨⟨Z480,(R (R Z7349 u44 44) u108 108),Z480,Z480⟩,(R u127 Z1589 127),(R u126 Z3209 126),(R (R (R (R Z4960 u50 50) u78 78) u91 91) u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z7754 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1825,Z3566,(R (R (R Z5495 u50 50) u91 91) u114 114)⟩,⟨(R u84 Z1008 84),Z2071,Z3935,(R (R Z5839 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6754 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1062,Z2200,(R Z4058 u78 78)⟩,⟨⟨(R u71 Z329 71),Z7051,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1328,(R Z2634 u59 59),(R Z4582 u124 124)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z7518 u44 44) u108 108),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1652,Z3355,(R (R Z5051 u78 78) u120 120)⟩,⟨⟨Z777,(R (R Z7829 u44 44) u108 108),Z777,Z777⟩,Z1914,Z3653,(R (R Z5639 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6815,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u54 Z1095 54),(R Z2345 u125 125),(R (R Z4231 u50 50) u114 114)⟩,⟨⟨(R u71 Z363 71),(R (R Z7148 u44 44) u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1447,(R (R Z2771 u113 113) u125 125),(R (R (R Z4686 u50 50) u114 114) u124 124)⟩,⟨⟨(R Z597 u108 108),(R (R Z7608 u44 44) u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1743,Z3430,(R (R (R Z5298 u50 50) u114 114) u115 115)⟩,⟨(R Z810 u78 78),Z1965,Z3762,(R (R Z5732 u50 50) u114 114)⟩⟩,⟨⟨⟨Z156,(R (R Z6870 u44 44) u108 108),Z156,Z156⟩,(R u7 Z1146 7),(R Z2426 u63 63),(R Z4326 u91 91)⟩,⟨⟨Z452,(R Z7252 u28 28),Z452,Z452⟩,(R u126 Z1539 126),Z2888,(R Z4865 u120 120)⟩,⟨⟨Z663,(R (R Z7727 u44 44) u108 108),Z663,Z663⟩,Z1788,Z3501,(R (R (R Z5405 u50 50) u114 114) u120 120)⟩,⟨(R u84 Z904 84),(R u71 Z2019 71),Z3863,(R (R Z5786 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6968,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1205 u20 20),Z2488,(R Z4414 u124 124)⟩,⟨⟨(R Z487 u78 78),(R (R Z7373 u44 44) u108 108),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1606,(R u127 (R u123 Z3256 123) 127),(R (R Z4988 u78 78) u120 120)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1834,Z3579,(R (R Z5536 u50 50) u114 114)⟩,⟨(R u84 Z1013 84),(R Z2079 u120 120),(R Z3974 u78 78),(R (R (R (R Z5854 u50 50) u114 114) u115 115) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6714,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1020 84),(R u57 Z2089 57),Z3998⟩,⟨⟨Z289,(R Z6996 u28 28),Z289,Z289⟩,(R Z1232 u120 120),(R Z2502 u108 108),Z4474⟩,⟨⟨Z496,(R (R Z7419 u44 44) u108 108),Z496,Z496⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3306 126),(R (R Z5018 u78 78) u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z7787 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1867,Z3613,(R (R (R Z5572 u50 50) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6772,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1073,(R (R Z2212 u44 44) u59 59),(R Z4082 u78 78)⟩,⟨⟨Z334,Z7084,Z334,Z334⟩,(R (R Z1339 u89 89) u122 122),Z2674,(R (R Z4610 u107 107) u120 120)⟩,⟨⟨Z557,(R (R Z7557 u44 44) u108 108),Z557,Z557⟩,Z1657,Z3382,(R (R Z5229 u50 50) u114 114)⟩,⟨⟨Z791,(R (R Z7845 u44 44) u108 108),Z791,Z791⟩,Z1928,Z3708,(R (R (R Z5674 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6841 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1116,(R u126 Z2386 126),Z4266⟩,⟨⟨(R u71 Z370 71),(R Z7178 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1475,(R u62 (R u54 Z2787 54) 62),(R (R (R Z4745 u50 50) u78 78) u114 114)⟩,⟨⟨Z625,(R (R Z7639 u44 44) u108 108),Z625,Z625⟩,(R Z1761 u114 114),Z3452,(R (R Z5334 u50 50) u114 114)⟩,⟨(R u1 Z827 1),(R u7 Z1986 7),Z3824,(R (R (R Z5755 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6882,(R Z166 u20 20),(R Z166 u20 20)⟩,(R u71 Z1167 71),(R u127 Z2441 127),(R (R (R Z4348 u50 50) u91 91) u114 114)⟩,⟨⟨Z458,(R (R Z7283 u44 44) u108 108),Z458,Z458⟩,Z1554,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z4890 u50 50) u114 114)⟩,⟨⟨(R u7 Z707 7),(R Z7742 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1816 u107 107) u115 115),Z3519,(R (R (R Z5448 u50 50) u91 91) u114 114)⟩,⟨(R Z938 u20 20),Z2035,Z3881,(R (R (R (R Z5804 u50 50) u107 107) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6724,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1044,(R (R (R Z2159 u44 44) u46 46) u58 58),Z4018⟩,⟨⟨(R u7 Z317 7),(R (R Z7018 u44 44) u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u57 Z1250 57),(R Z2506 u108 108),Z4514⟩,⟨⟨Z512,(R (R (R Z7449 u28 28) u44 44) u108 108),Z512,Z512⟩,Z1640,Z3333,(R (R (R Z5036 u50 50) u78 78) u114 114)⟩,⟨⟨Z758,(R (R Z7812 u44 44) u108 108),Z758,Z758⟩,Z1871,Z3618,(R (R Z5602 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6789 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1079,(R (R Z2316 u46 46) u61 61),(R (R Z4102 u78 78) u115 115)⟩,⟨⟨(R u7 Z339 7),(R Z7108 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1364 u28 28) u59 59),Z2735,(R (R Z4650 u50 50) u114 114)⟩,⟨⟨Z583,(R Z7588 u28 28),Z583,Z583⟩,(R u1 Z1675 1),Z3388,(R (R Z5252 u50 50) u114 114)⟩,⟨Z803,(R u54 Z1940 54),Z3716,(R (R Z5694 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6846 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1126 u118 118),Z2402,Z4282⟩,⟨⟨(R u1 Z401 1),Z7200,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1495 u89 89) u125 125),Z2848,(R (R (R Z4807 u50 50) u91 91) u114 114)⟩,⟨⟨(R Z647 u78 78),(R (R Z7683 u44 44) u108 108),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1767,Z3471,(R (R Z5376 u50 50) u114 114)⟩,⟨(R (R Z859 u89 89) u113 113),(R u7 Z1995 7),Z3835,(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6919,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1174 71),Z2463,(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z469,(R Z7322 u28 28),Z469,Z469⟩,Z1581,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4935 u78 78) u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1821,Z3547,(R (R (R Z5482 u50 50) u91 91) u114 114)⟩,⟨(R u84 Z1001 84),Z2053,Z3911,(R (R Z5824 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6738 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R (R (R Z2185 u105 105) u108 108) u122 122),(R Z4038 u120 120)⟩,⟨⟨(R u71 Z322 71),(R (R Z7032 u44 44) u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2623,(R (R Z4566 u50 50) u114 114)⟩,⟨⟨(R Z541 u107 107),(R (R Z7484 u44 44) u108 108),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1646,Z3351,(R (R (R Z5043 u50 50) u78 78) u114 114)⟩,⟨⟨Z771,(R (R Z7823 u44 44) u108 108),Z771,Z771⟩,Z1903,Z3642,(R (R Z5632 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6806,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1088,Z2330,Z4190⟩,⟨⟨(R u7 Z344 7),(R Z7132 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1434 84),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z4682 u50 50) u114 114) u120 120)⟩,⟨⟨Z593,(R Z7594 u28 28),Z593,Z593⟩,Z1712,Z3425,(R (R (R Z5279 u50 50) u107 107) u114 114)⟩,⟨(R Z807 u78 78),Z1957,Z3757,(R (R (R Z5719 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6859 u44 44) u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1135 7),Z2412,(R Z4306 u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z7244 u44 44) u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u126 Z1530 126),(R (R Z2874 u115 115) u120 120),(R (R Z4843 u50 50) u114 114)⟩,⟨⟨Z653,(R (R Z7708 u44 44) u108 108),Z653,Z653⟩,Z1773,Z3491,(R (R Z5397 u50 50) u114 114)⟩,⟨(R u84 Z891 84),(R u71 Z2012 71),Z3860,(R (R (R Z5776 u50 50) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6955 u44 44) u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1197,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4390⟩,⟨⟨Z481,(R Z7355 u28 28),Z481,Z481⟩,(R u127 Z1594 127),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R (R Z4973 u50 50) u78 78) u114 114)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1828,Z3569,(R (R (R (R Z5496 u50 50) u91 91) u114 114) u120 120)⟩,⟨(R u84 Z1009 84),Z2074,(R Z3939 u107 107),(R (R (R Z5840 u50 50) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6757,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,Z2202,(R (R Z4062 u78 78) u91 91)⟩,⟨⟨(R u71 Z330 71),(R Z7072 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1331,(R Z2635 u59 59),(R Z4590 u107 107)⟩,⟨⟨Z546,(R Z7524 u28 28),Z546,Z546⟩,Z1653,Z3357,(R (R (R Z5054 u78 78) u120 120) u124 124)⟩,⟨⟨Z779,(R (R Z7837 u44 44) u108 108),Z779,Z779⟩,Z1919,Z3654,(R (R (R Z5640 u50 50) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6822,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1103,(R (R Z2346 u105 105) u125 125),(R (R Z4232 u50 50) u114 114)⟩,⟨⟨(R u71 Z364 71),(R (R Z7154 u44 44) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1461,(R u62 (R u54 Z2774 54) 62),(R (R (R Z4688 u50 50) u114 114) u124 124)⟩,⟨⟨(R Z598 u108 108),(R (R Z7614 u44 44) u108 108),(R Z598 u108 108),(R Z598 u108 108)⟩,Z1749,Z3433,(R (R Z5299 u50 50) u114 114)⟩,⟨(R u1 Z814 1),(R Z1971 u118 118),Z3763,(R (R (R Z5738 u50 50) u114 114) u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6874 u44 44) u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1148 7),Z2429,(R Z4330 u91 91)⟩,⟨⟨Z453,(R (R (R Z7253 u28 28) u44 44) u108 108),Z453,Z453⟩,(R u126 Z1541 126),(R u54 Z2890 54),(R (R Z4874 u107 107) u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z7728 u44 44) u108 108),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1791,Z3503,(R (R (R Z5406 u50 50) u114 114) u124 124)⟩,⟨(R Z915 u114 114),(R u71 Z2021 71),Z3864,(R (R (R Z5790 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨Z247,(R (R Z6988 u44 44) u108 108),Z247,Z247⟩,(R u84 Z1213 84),Z2489,(R Z4434 u107 107)⟩,⟨⟨(R Z488 u78 78),(R (R Z7379 u44 44) u108 108),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1614,(R u127 Z3257 127),(R (R Z4989 u78 78) u124 124)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1837,Z3589,(R (R Z5545 u50 50) u114 114)⟩,⟨(R u84 Z1014 84),(R Z2080 u120 120),Z3982,(R (R (R (R Z5855 u50 50) u114 114) u115 115) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15996 ok15996)
