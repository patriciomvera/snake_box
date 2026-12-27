import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34750 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83572212629528) (lf 8781541968785162420236) (lf 155653)) (node (lf 12013854883) (lf 9060728952) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 954857684640202796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108012517094375590) (lf 109959619084352) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 1026915282369413164) (lf 828752502127362080) (lf 1138699)) (node (lf 58827831877675) (lf 7896107267041817853976) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 819754094670823476) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805122822326) (lf 981894676372734024) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10403111059) (lf 1026922976333217803) (lf 1071957878195994672) (lf 10403111059)) (node (lf 11879686289) (lf 1026919677798285340) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 98964503003188) (lf 6107619411) (lf 6107619411)) (node (lf 3326251) (lf 116555346870356) (lf 3326251) (lf 3326251))) (node (node (lf 720660063086346376) (lf 116554675683339) (lf 15972810856) (lf 720660063086346376)) (node (lf 1414162721943142426) (lf 981902372551442460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 1035927977907241014) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457383) (lf 76974940848136) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 102258473926663) (lf 87970862596116) (lf 1204363)) (node (lf 99517413499043) (lf 83571339657240) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359235) (lf 900814491527741484) (lf 56629748359235) (lf 56629748359235)) (node (lf 827469) (lf 116556688949312) (lf 827469) (lf 827469))) (node (node (lf 112711552868493) (lf 918833285130780679) (lf 101165808025632) (lf 112711552868493)) (node (lf 3288703019) (lf 8486457120597125791768) (lf 3288703019) (lf 3288703019)) (node (lf 5436448781) (lf 918833285130879028) (lf 5436448781) (lf 5436448781)) (node (lf 3260675) (lf 1035937873511891016) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122309) (lf 125351036977159) (lf 107764488405060) (lf 46732801122309)) (node (lf 12550824099) (lf 100063611633692) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 8486340043499488362550) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359035) (lf 981902374564741206) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 1026938369496236043) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 8456503324) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 8486403096093294919738) (lf 1859683) (lf 1859683)) (node (lf 3391859) (lf 12349145096) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 125351036682251) (lf 8781532965983954173972) (lf 4630814725)) (node (lf 56628540137507) (lf 7896017195049270280216) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 954857686116761644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958065) (lf 1035953265466703936) (lf 1958065) (lf 1958065))) (node (node (lf 927837190414745734) (lf 98965107228724) (lf 765702103586127908) (lf 927837190414745734)) (node (lf 1433647) (lf 83571340214296) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 900818889574252596) (lf 5302214727) (lf 5302214727)) (node (lf 3244303) (lf 963882478497087564) (lf 3244303) (lf 3244303))) (node (node (lf 30238650343447) (lf 963880280480464968) (lf 909831585313407038) (lf 30238650343447)) (node (lf 30239992635415) (lf 119852807749660) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 900819989085880374) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211591) (lf 119854821277786) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 125351037239307) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7896017206044386557996) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806309) (lf 954865384040333370) (lf 6778806309) (lf 6778806309)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 8781505945485701529622) (lf 1122439)) (node (lf 12416508069) (lf 7379535382582227583000) (lf 12416508069) (lf 12416508069)) (node (lf 12101532526851584983048) (lf 94566456492076) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1728691) (lf 918844283200045128) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 100062672109579) (lf 8191246172719034187814) (lf 11879456905)) (node (lf 12819226791) (lf 954857684640038940) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 954862085505450036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3440925) (lf 1035940072535146572) (lf 3440925) (lf 3440925))) (node (node (lf 13745439023113) (lf 109959619084299) (lf 111063962566726) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 109959619084316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 963870382258569270) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359063) (lf 126450951569504) (lf 3359063) (lf 3359063))) (node (node (lf 87046200935750735069642768) (lf 125353386246244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 819749697295401004) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 1026922976736215098) (lf 61029808365607) (lf 61029808365607)) (node (lf 810731504870522904) (lf 765688909446594572) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 286739) (lf 83571944390680) (lf 82473304375316) (lf 286739)) (node (lf 8338730055520019054755) (lf 810731499300290584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1026915279751872556) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 1026932871938015296) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 614411) (lf 94567328989228) (lf 828753601639006240) (lf 614411)) (node (lf 96218878664867) (lf 8486403077401597247512) (lf 96218878664867) (lf 96218878664867)) (node (lf 981897982156300426) (lf 819754096281436212) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924200) (lf 981894677983346760) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161240211) (lf 102263910498362) (lf 891809490222497840) (lf 14161240211)) (node (lf 3959857203) (lf 98964502642716) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1026919679543509044) (lf 14698586323) (lf 14698586323)) (node (lf 3309873) (lf 1026937270387376212) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635262088) (lf 1026937269984591883) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 104466155454634) (lf 117654858416156) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364418591) (lf 100064014827574) (lf 69825364418591) (lf 69825364418591)) (node (lf 3441003) (lf 828744803935240200) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 4295196683) (lf 90169885884436) (lf 1597587)) (node (lf 11611185285) (lf 774702703086764056) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 8043699245025388494892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 117655797940288) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401546) (lf 981883680853491723) (lf 107762877497376) (lf 918828891648401546)) (node (lf 3288703013) (lf 963853889584152600) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 98962489475124) (lf 114912724082829) (lf 114912724082829)) (node (lf 3547567) (lf 109959619477576) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 126452897726528) (lf 936859785516154954) (lf 117110136283283)) (node (lf 169328347856932) (lf 918836583665713180) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295908500) (lf 954863182198341686) (lf 14295908500) (lf 14295908500)) (node (lf 3506491) (lf 117655798022230) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305635348) (lf 117654858416135) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705583) (lf 125352782102556) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913024067) (lf 7896125300132025040954) (lf 6913024067) (lf 6913024067)) (node (lf 3252619) (lf 8191210127429340741640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 7113768967) (lf 122055723565076) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 810731502924365848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 8412679162496524402732) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 126450951569472) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 100064886784054) (lf 7674701308757696561188) (lf 5435957261)) (node (lf 7449485359) (lf 1026904286380720152) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8043699249423435006004) (lf 7449731143) (lf 7449731143)) (node (lf 3195157) (lf 981896876067078220) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 109957605818379) (lf 12751536190) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 7114063900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 8412634131997808754742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3457353) (lf 1026940569861783642) (lf 3457353) (lf 3457353))) (node (node (lf 53328528793629) (lf 9060565088) (lf 53328528793629) (lf 53328528793629)) (node (lf 1441187619047604256) (lf 8486313016404165951532) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778560549) (lf 8486466146488078221370) (lf 6778560549) (lf 6778560549)) (node (lf 3506559) (lf 6272586616372495335436) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 900814488306286599) (lf 122055857782806) (lf 1122313)) (node (lf 12416508041) (lf 837753100688637976) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 1026915281496997932) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147495) (lf 8412670170690432434248) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 100064618856502) (lf 8781650069469870669862) (lf 14027202705)) (node (lf 1450033) (lf 1026915279751708700) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 8486466143189543338036) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178785) (lf 112158642733132) (lf 3178785) (lf 3178785))) (node (node (lf 1261021641035644936) (lf 112159246516300) (lf 13288407110) (lf 1261021641035644936)) (node (lf 9076653869361651826838) (lf 112156629106716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 963870384271835190) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391835) (lf 8456585312) (lf 3391835) (lf 3391835))) (node (node (lf 1319056) (lf 125352782102539) (lf 1319056) (lf 1319056)) (node (lf 46734143692867) (lf 7379535393577343860780) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 102262635315258) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 837753102903230488) (lf 882806691430170636) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1138821) (lf 94560953008139) (lf 84672327663636) (lf 1138821)) (node (lf 55528894341157) (lf 900803493189877784) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 94566456229932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960523) (lf 112158642372672) (lf 7449960523) (lf 7449960523))) (node (node (lf 1663115) (lf 94566456066055) (lf 828755800662294560) (lf 1663115)) (node (lf 6862972516324592599178) (lf 7822338305145354944536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 7527109350565335220276) (lf 44535388921925) (lf 44535388921925)) (node (lf 1720444884563509310) (lf 109958277103688) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46731190509587) (lf 112159246352448) (lf 891817192172601406) (lf 46731190509587)) (node (lf 3691405347) (lf 918834384642424860) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 98964100431924) (lf 14430134467) (lf 14430134467)) (node (lf 3424565) (lf 1035944470581657684) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 116557561544788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1035947767908483100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967062734) (lf 1035930175722225722) (lf 14967062734) (lf 14967062734)) (node (lf 3342701) (lf 8191075019440519381000) (lf 3342701) (lf 3342701)))) (node (node (node (lf 872488965) (lf 116553869918219) (lf 855785094202769428) (lf 872488965)) (node (lf 15369281669) (lf 7895981166252251250712) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 918828889097732140) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324271) (lf 119853881704512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187975) (lf 1026919677798285319) (lf 111061412429856) (lf 1187975)) (node (lf 97318390292621) (lf 963853891597418520) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 98964100087860) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3227913) (lf 954875278302806092) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 9329000512) (lf 114361558171728) (lf 117110136283269)) (node (lf 99517816152213) (lf 1026922976333217820) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1035927976698970166) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 1026938370838528086) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 119855827910746) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 8053932060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 8486421110491804434490) (lf 15369789603) (lf 15369789603)) (node (lf 3449251) (lf 7674737322161552801800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 9060679708) (lf 720658410730946582) (lf 11074183301)) (node (lf 15503515811) (lf 819738699360550936) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874311) (lf 8412697176895033917484) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 8456585280) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 8781587017975575740452) (lf 3288604689)) (node (lf 7449468967) (lf 83571340296216) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 918833287144243252) (lf 14966989007) (lf 14966989007)) (node (lf 3277079) (lf 112157300359244) (lf 3277079) (lf 3277079))) (node (node (lf 118209782145171) (lf 1035937874518523976) (lf 7453376426261984362564) (lf 118209782145171)) (node (lf 101717107957927) (lf 954873077803057180) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 7896161326730020814902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391821) (lf 1035947769519194202) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777241) (lf 9060728928) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570617411) (lf 6863008545114027376684) (lf 5570617411) (lf 5570617411)) (node (lf 15369781412) (lf 981886981401952314) (lf 15369781412) (lf 15369781412)) (node (lf 98965106622475) (lf 6272613637970259607564) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 9740205143287027277830) (lf 918828887084204039) (lf 7010483408616565243930) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 963853888912883736) (lf 12416589961) (lf 12416589961)) (node (lf 936859236700815496) (lf 94566053920812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800663) (lf 954873080621727816) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 900822189115768890) (lf 101166479114282) (lf 1812111379)) (node (lf 1369121227842879504) (lf 94566456066076) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432137) (lf 8412697181293080428596) (lf 14027432137) (lf 14027432137)) (node (lf 3227941) (lf 963886875604074580) (lf 3227941) (lf 3227941))) (node (node (lf 84122774184073) (lf 112159246712908) (lf 122059347443786) (lf 84122774184073)) (node (lf 12416639129) (lf 112158239719452) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 1026920777310273590) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 1035953267077333092) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 126452293746695) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 837764095133827116) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 954873077803057216) (lf 127008828350631) (lf 127008828350631)) (node (lf 900803493189845003) (lf 101164465848332) (lf 900803493189845003) (lf 900803493189845003))))) (node (node (node (node (lf 1138823) (lf 100059182235655) (lf 828750302298767380) (lf 1138823)) (node (lf 10773348927599370608644) (lf 1026904284635299864) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8412670172895966150788) (lf 900814489917128748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164155175485482) (lf 1026937269984591936) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000833945388945089052676) (lf 837768496066019380) (lf 882806692772347936) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 8486421091800106762264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 8486340042399976734772) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195139) (lf 1026930673317609544) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 117653516058635) (lf 104465953521726) (lf 46732801155093)) (node (lf 12148170899) (lf 100062001020956) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 7822257256844736544822) (lf 1744981) (lf 1744981)) (node (lf 3359031) (lf 116556689244244) (lf 3359031) (lf 3359031))) (node (node (lf 119857170497674) (lf 981902375571374166) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356244511) (lf 125351037239324) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818464) (lf 7822320309438543102010) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309935) (lf 96766150443016) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 6442680327) (lf 101165002719252) (lf 1409392645)) (node (lf 125906229436549) (lf 8486276976612030644248) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486173379) (lf 8043735273822407524396) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 126450683084864) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 98965375500340) (lf 130852622024736) (lf 1695883)) (node (lf 792728653582860428) (lf 1026904284635856920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 900818887963639860) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 963882476886474828) (lf 3195149) (lf 3195149))) (node (node (lf 7822230218758660702340) (lf 9329164352) (lf 130854232637544) (lf 7822230218758660702340)) (node (lf 828761849185206420) (lf 109955995140124) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248672278) (lf 7896107283534492270646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3506497) (lf 117656200757334) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 119856096542810) (lf 2080595991) (lf 2080595991)) (node (lf 12819316918) (lf 810742495222071340) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 954865382027067450) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 122054918258696) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 8455946251) (lf 12349259798) (lf 73735)) (node (lf 127005875298467) (lf 819738702179123224) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 1026915279752134700) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 8043699260418551283784) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1026920777309929479) (lf 101166210678822) (lf 10805715085)) (node (lf 12819243183) (lf 837764092583575580) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 8412670159695316156468) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 1026932872340865100) (lf 3195163) (lf 3195163))) (node (node (lf 963870386017198214) (lf 109960491778120) (lf 114362363281476) (lf 963870386017198214)) (node (lf 101717107859607) (lf 1026930672914726940) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 8486457137089800208438) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391829) (lf 1035953265466703968) (lf 3391829) (lf 3391829))) (node (node (lf 35736342700049) (lf 125351439925255) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 7822239236948668891180) (lf 15235326147) (lf 15235326147)) (node (lf 57731273482311) (lf 102261695709242) (lf 57731273482311) (lf 57731273482311)) (node (lf 9060565003) (lf 828752500785184780) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 10268844169) (lf 954857688331354156) (lf 12349292570) (lf 10268844169)) (node (lf 101166211170440) (lf 83570937298968) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 8486466154184659615816) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 981886982677020730) (lf 122057199960106) (lf 10134659219)) (node (lf 11879702701) (lf 954862082686615580) (lf 11879702701) (lf 11879702701)) (node (lf 941365585509941392) (lf 1026919677798645812) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260711) (lf 981901274113589332) (lf 3260711) (lf 3260711))) (node (node (lf 101715631349909) (lf 112158642372619) (lf 999913473465630800) (lf 101715631349909)) (node (lf 34638576050203) (lf 1035944469373550620) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1026920777712959542) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440993) (lf 126451891126374) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 8053932043) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 837764096744439852) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1026930672914726976) (lf 135805189808295) (lf 135805189808295)) (node (lf 963853892201398296) (lf 107761535320076) (lf 963853892201398296) (lf 963853892201398296)))))) (node (node (node (node (node (lf 286725) (lf 1026904286984699928) (lf 909804097522712588) (lf 286725)) (node (lf 15235080355) (lf 8456699915) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 963864884029161516) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 954875276826345536) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 1035922481624170540) (lf 7674584212968361459744) (lf 106507)) (node (lf 58827831894059) (lf 8043681219631762702360) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 8412535051706494795828) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307161192) (lf 8412697192288196706376) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 1026922978950807610) (lf 104465416306736) (lf 12013723795)) (node (lf 1450129) (lf 1035926877187244060) (lf 1450129) (lf 1450129)) (node (lf 5839151171) (lf 8486529193584326639668) (lf 5839151171) (lf 5839151171)) (node (lf 3178801) (lf 116556286394452) (lf 3178801) (lf 3178801))) (node (node (lf 828750302635278484) (lf 116557561462868) (lf 1071978764487688286) (lf 828750302635278484)) (node (lf 105015911276715) (lf 117654187327516) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701855) (lf 1035927978309894198) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178857) (lf 5903624711100845686792) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335435) (lf 102258473926667) (lf 720657311219318804) (lf 1335435)) (node (lf 125905692565667) (lf 6641602569237720039448) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 900814491930394668) (lf 56630687899719) (lf 56630687899719)) (node (lf 827437) (lf 1026938369496236096) (lf 827437) (lf 827437))) (node (node (lf 112711552835717) (lf 918833289090400308) (lf 7674701306558673305632) (lf 112711552835717)) (node (lf 24741897609229) (lf 954846691000483864) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 954862082686713908) (lf 5167947789) (lf 5167947789)) (node (lf 3318163) (lf 1035937873914544200) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 125353386082368) (lf 936857586492899398) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 100064014286876) (lf 12550824083) (lf 12550824083)) (node (lf 186922681532436) (lf 837769593363054646) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391803) (lf 1026938369496318038) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 1026938372113596502) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 1035953265466703900) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 900822187169611834) (lf 6913040483) (lf 6913040483)) (node (lf 3424627) (lf 999900281473581064) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 125353654517788) (lf 108861583835156) (lf 9463472261)) (node (lf 56628540203047) (lf 810731502253277208) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 954857687056285740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040730801) (lf 125351439925312) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 98964502642699) (lf 7674638258362913259556) (lf 1140957193)) (node (lf 3288719403) (lf 8486529178191163850776) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 900818889976905780) (lf 6375989323) (lf 6375989323)) (node (lf 3260687) (lf 963882478899740748) (lf 3260687) (lf 3260687))) (node (node (lf 47832447000599) (lf 963880280748900424) (lf 114361960628286) (lf 47832447000599)) (node (lf 34638307581975) (lf 6442975260) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 900819989488533558) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227975) (lf 119855223930970) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 125353654517856) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 8043591158634331406380) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 8043744288718243676218) (lf 7047258181) (lf 7047258181)) (node (lf 3408255) (lf 7010429357724455305228) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 837764092583575559) (lf 7305793441184017317910) (lf 1237127)) (node (lf 11208532105) (lf 7896044216647034552344) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077006856) (lf 8486529189186280128556) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135255098540210) (lf 918844283602698312) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940553) (lf 100064887128118) (lf 122056931524646) (lf 14026940553)) (node (lf 16040452263) (lf 963864884028997660) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 8043744285419708792884) (lf 1712209) (lf 1712209)) (node (lf 3473693) (lf 1035940072937799756) (lf 3473693) (lf 3473693))) (node (node (lf 18143619768329) (lf 954875280248963148) (lf 909835983359918150) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 954875276826345500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 8412679167994082541622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424599) (lf 126451891093600) (lf 3424599) (lf 3424599))) (node (node (lf 10805772432) (lf 125353654681700) (lf 10805772432) (lf 10805772432)) (node (lf 15235375299) (lf 819749698234925100) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1026922977675739194) (lf 61029808136231) (lf 61029808136231)) (node (lf 810731505138958360) (lf 7305703363693911605260) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 548899) (lf 83571944439832) (lf 6272586620770541846548) (lf 548899)) (node (lf 1351717) (lf 819738698689249304) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1035922479140831276) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 1035940071326974016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 94566053412871) (lf 91270202834976) (lf 1155211)) (node (lf 102816082665643) (lf 900803495471939608) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 819754096684089396) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438225983) (lf 981894678385999944) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 102263037575179) (lf 122057602613296) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 837769590141796380) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 1035926877456089140) (lf 14295916739) (lf 14295916739)) (node (lf 3326257) (lf 1026937271326900308) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1035944469373550599) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 117656200593436) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658223678075989245982) (lf 900822184887844922) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457387) (lf 82472499068936) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 9328656412) (lf 6494019607249497178132) (lf 1597603)) (node (lf 15369347237) (lf 7379472332187444281368) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 918828888426643500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324327) (lf 117656200593472) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828891447050372) (lf 98965106982964) (lf 882793494874718240) (lf 918828891447050372)) (node (lf 3288702989) (lf 8412679151501408124952) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 1026919677798383668) (lf 112713566560397) (lf 112713566560397)) (node (lf 3383707) (lf 954875277631717452) (lf 3383707) (lf 3383707))) (node (node (lf 99516071190661) (lf 126450682822667) (lf 13557497930) (lf 99516071190661)) (node (lf 169328347856916) (lf 963872580610506780) (lf 169328347856916) (lf 169328347856916)) (node (lf 117112082825364) (lf 963870381587300406) (lf 117112082825364) (lf 117112082825364)) (node (lf 3522875) (lf 117656200675414) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635340) (lf 117656804737110) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705567) (lf 126450951569436) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913024035) (lf 8043699252721969889338) (lf 6913024035) (lf 6913024035)) (node (lf 3375481) (lf 7305793433487435923464) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 9060565020) (lf 9932963860) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 810731503863889944) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 8486466138791496826924) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 126451891093568) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 900819990092513334) (lf 104464611000356) (lf 2214731785)) (node (lf 3154468903) (lf 1035911484293300248) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 918833286473154612) (lf 7449862223) (lf 7449862223)) (node (lf 3162391) (lf 981896877409255500) (lf 3162391) (lf 3162391))) (node (node (lf 100615582834835) (lf 1026930675263766600) (lf 130854635290686) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 8053587996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917328870719638) (lf 918834386655871030) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195211) (lf 1026940570264436826) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293663) (lf 7114326027) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926222913568) (lf 810742498040643628) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134550210374361710628) (lf 963872581952913466) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539327) (lf 828747003226963980) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9739988966106397196292) (lf 900814492534374444) (lf 10067181590) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 837753102030815256) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 1035922479409578028) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147479) (lf 8486457146985404858440) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674638256168252833928) (lf 100064887291958) (lf 96768432144426) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 1035922479140667420) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396576851988690042896) (lf 963869283418030132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244321) (lf 8043744303011894837332) (lf 3244321) (lf 3244321))) (node (node (lf 1261025489527685128) (lf 1026932871938015239) (lf 999907975907491910) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 1026932871938015260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 8412697182392592056374) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440987) (lf 8456700000) (lf 3440987) (lf 3440987))) (node (node (lf 10805772432) (lf 126453166194790) (lf 10805772432) (lf 10805772432)) (node (lf 46734412161093) (lf 7527109346167288709164) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 102263037968442) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 83571943931928) (lf 909828289194442764) (lf 83571943931928) (lf 83571943931928))))) (node (node (node (node (lf 1204357) (lf 94567328481308) (lf 6051252713483388846100) (lf 1204357)) (node (lf 10773132750418740527108) (lf 918817891967795224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960491) (lf 963886874261880896) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 819754091852234759) (lf 96767761055776) (lf 1155085)) (node (lf 783720904639398026) (lf 7896125281440327368728) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448843) (lf 8043618184630142189620) (lf 5436448843) (lf 5436448843)) (node (lf 1720444884026638398) (lf 109959216627784) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 46732801122323) (lf 112155286831115) (lf 936853188446388286) (lf 46732801122323)) (node (lf 12282405043) (lf 954863182198259740) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 98964503085108) (lf 14430134419) (lf 14430134419)) (node (lf 3473717) (lf 1035944470984310868) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 116557293224020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 119853881704476) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 102261695447098) (lf 14967029966) (lf 14967029966)) (node (lf 3162479) (lf 720650714149552136) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409359877) (lf 117656804573212) (lf 936849887495585812) (lf 1409359877)) (node (lf 99517413499013) (lf 8043555118842196099096) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393167559) (lf 918828890037256236) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438291535) (lf 119854821228608) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 1026919680147488820) (lf 114359947362336) (lf 1433745)) (node (lf 95119232770189) (lf 8412697165899917639704) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968260748) (lf 98964502741044) (lf 114362968260748) (lf 114362968260748)) (node (lf 3293449) (lf 954875279242330188) (lf 3293449) (lf 3293449))) (node (node (lf 810731505810817156) (lf 9060679744) (lf 14899675230) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1035930175722176540) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 100062672191542) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375425) (lf 1026938371241181270) (lf 3375425) (lf 3375425))) (node (node (lf 2214846487) (lf 1026940568519524363) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 8456585244) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007363) (lf 918836585679126586) (lf 15504007363) (lf 15504007363)) (node (lf 3473785) (lf 108860778528776) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 8053293067) (lf 91269531746326) (lf 13221666949)) (node (lf 12282355879) (lf 7527091320773662916632) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 981879283881033772) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 8456699968) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 11006705700) (lf 5436088337)) (node (lf 7449600047) (lf 83571340410904) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 918833288083767348) (lf 16040730831) (lf 16040730831)) (node (lf 3293463) (lf 112158239883340) (lf 3293463) (lf 3293463))) (node (node (lf 819738705199775878) (lf 109958276907015) (lf 108864805060676) (lf 819738705199775878)) (node (lf 101717107957911) (lf 963880277192015900) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 8043735279319965663286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178833) (lf 119854821359706) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732817) (lf 8456503307) (lf 35736342732817) (lf 35736342732817)) (node (lf 13356277955) (lf 819749694476828716) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 981886981804605498) (lf 125909249589412) (lf 125909249589412)) (node (lf 116557292929035) (lf 828750301761896460) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 9731907717) (lf 918828891043889196) (lf 87971265249306) (lf 9731907717)) (node (lf 828759099600830600) (lf 1026904284635594776) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514207752328) (lf 94566456573996) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523800631) (lf 8043744296414825070664) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 918836583665713163) (lf 1071957877793341482) (lf 1812127763)) (node (lf 1369129474381430800) (lf 819754091852234780) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724066449) (lf 981883681927544884) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162407) (lf 963886876946251860) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462613) (lf 112158239719435) (lf 13556842570) (lf 101715094462613)) (node (lf 12416622745) (lf 112158642372636) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 100062672453686) (lf 1826911) (lf 1826911)) (node (lf 3342687) (lf 125352379498596) (lf 3342687) (lf 3342687))) (node (node (lf 2886000675) (lf 126452897923174) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 8412553061706957799468) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 963880277192015936) (lf 135805726941383) (lf 135805726941383)) (node (lf 918817895927611416) (lf 1071957875780075532) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1204359) (lf 100064618266652) (lf 7010483405318030360596) (lf 1204359)) (node (lf 11611185315) (lf 1035911484024258584) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172896167501956) (lf 8412616112101741101100) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 876645) (lf 1035944469373550656) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 98965106720820) (lf 891813892027105312) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 918817894920978456) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 837768493851426868) (lf 5167996941) (lf 5167996941)) (node (lf 3219847) (lf 1026930674257133640) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465157) (lf 119852807749643) (lf 909834889216999492) (lf 29139004465157)) (node (lf 12550856883) (lf 1026920777309929500) (lf 12550856883) (lf 12550856883)) (node (lf 186922681647172) (lf 8043618185729653817398) (lf 186922681647172) (lf 186922681647172)) (node (lf 3408183) (lf 981902372954128470) (lf 3408183) (lf 3408183))) (node (node (lf 119859250946186) (lf 117656804655190) (lf 119859250946186) (lf 119859250946186)) (node (lf 69823350956091) (lf 126450683084828) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 7896107285733515526202) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342703) (lf 855785093397463048) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 9060483100) (lf 7231979442191768993812) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 774702705905336344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 954857685445673004) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911023) (lf 7114326080) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 98965107179572) (lf 999887085186564128) (lf 1433735)) (node (lf 96768634470540) (lf 1035911484024815640) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465223) (lf 8412616116499787612212) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 8412679180088710447180) (lf 3244301) (lf 3244301))) (node (node (lf 954862087049461892) (lf 954873077803057159) (lf 107764890763326) (lf 954862087049461892)) (node (lf 99517749035156) (lf 112155286831132) (lf 99517749035156) (lf 99517749035156)) (node (lf 12618104419007622332438) (lf 900819987475267638) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522881) (lf 117656200872022) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 119855828156506) (lf 4228112411) (lf 4228112411)) (node (lf 12819316910) (lf 7379508371979579588652) (lf 12819316910) (lf 12819316910)) (node (lf 7047258211) (lf 8412670162993851039802) (lf 7047258211) (lf 7047258211)) (node (lf 3219847) (lf 9127657480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 9329164316) (lf 999900282413105174) (lf 188423)) (node (lf 127005875364007) (lf 819738703118647320) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 1035922479141093420) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 918844281589432392) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1026920777309929483) (lf 104464745218086) (lf 11879456909)) (node (lf 11745452199) (lf 94562295316508) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 8486457135990288580660) (lf 14966972615) (lf 14966972615)) (node (lf 3244315) (lf 1026932873280389196) (lf 3244315) (lf 3244315))) (node (node (lf 963870385950048390) (lf 109960223457352) (lf 122058944790596) (lf 963870385950048390)) (node (lf 135802102669463) (lf 1035937872303685660) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224209946) (lf 954863183674900534) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424597) (lf 125351439925344) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 125353386131556) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 7896026213243641315372) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 102262635233338) (lf 61029942616135) (lf 61029942616135)) (node (lf 9060679691) (lf 90169349013516) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 13490069641) (lf 94567060471852) (lf 104463939911706) (lf 13490069641)) (node (lf 101166882275464) (lf 83571339952152) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 7527091336166825705524) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781975) (lf 963880278534307912) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 102261024309259) (lf 11409358890) (lf 10403094675)) (node (lf 1450159) (lf 963869282075574300) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 1035926877187604532) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 981901275455766612) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 963886877550231636) (lf 1071971067906293840) (lf 101715094446217)) (node (lf 1414164371814629418) (lf 116555346771996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690001999) (lf 1026920778652483638) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490145) (lf 126452293779558) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 9329115242) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 837764097147093036) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1035937872303685696) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 981868290710913048) (lf 7453376395475658784780) (lf 981868290710913048) (lf 981868290710913048)))))) (node (node (node (node (node (lf 548869) (lf 1026904284635267083) (lf 9396092940) (lf 548869)) (node (lf 12013887651) (lf 9329164408) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 981879282807078956) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 963882476215304256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 94565113888775) (lf 90170691190816) (lf 221195)) (node (lf 90067113590792198824411146) (lf 900803494800850968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 8486322028001467220020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 8486484168583169130568) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161207443) (lf 102263910383674) (lf 8781505959779352690736) (lf 14161207443)) (node (lf 1466419) (lf 98963160465436) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1026919678201331764) (lf 5839151123) (lf 5839151123)) (node (lf 3211569) (lf 116556689047636) (lf 3211569) (lf 3211569))) (node (node (lf 828746454143238280) (lf 1026937269984591879) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911211163) (lf 1026938369496236060) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 100063612059702) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342697) (lf 828743704423596040) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597579) (lf 102263909990428) (lf 6272631656766815633428) (lf 1597579)) (node (lf 125906229436579) (lf 6715389545532692463640) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 7822338316140471222316) (lf 56630687883331) (lf 56630687883331)) (node (lf 630829) (lf 1035945568885194816) (lf 630829) (lf 630829))) (node (node (lf 774698310208405636) (lf 954862086109429812) (lf 104464342564896) (lf 774698310208405636)) (node (lf 3020251149) (lf 954846691940007960) (lf 3020251149) (lf 3020251149)) (node (lf 12248998395249496195084) (lf 963869282075672628) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3449251) (lf 109959216709704) (lf 3449251) (lf 3449251))) (node (node (lf 99516071190675) (lf 125351036977163) (lf 13289062470) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 102258876825628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112149942421) (lf 837769594302578742) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440955) (lf 1035945568885276758) (lf 3440955) (lf 3440955))) (node (node (lf 18143888187405) (lf 1035945568885194759) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956063) (lf 125351439925276) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181475939) (lf 900822188109135930) (lf 7181475939) (lf 7181475939)) (node (lf 3506547) (lf 101164197412872) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 126450682527755) (lf 111060607123476) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 8412526029114077249560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466157489772093574) (lf 954857687458938924) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1712305) (lf 125352379449408) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 837769595577647158) (lf 96768029491236) (lf 2214731789)) (node (lf 3288719399) (lf 1026904285038542872) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7822338320538517733428) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 981896875395989580) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 109957605818375) (lf 8781587032269226901566) (lf 84022336846697872777953286)) (node (lf 11437260579116744491030) (lf 125351036977180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068439) (lf 7896125297933001785398) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260743) (lf 8486529214475047567450) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 126452897726560) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 810742497369554988) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258149) (lf 963872581281824826) (lf 7047258149) (lf 7047258149)) (node (lf 3441023) (lf 81373255860236) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 94567060209708) (lf 108861718052886) (lf 1368199)) (node (lf 12416589991) (lf 837753100017549336) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614661) (lf 1026915280154820652) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023543) (lf 7896161336625625464904) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 100064618807350) (lf 11140923430) (lf 11879587985)) (node (lf 16040583343) (lf 981879282806915100) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 963869282746941492) (lf 53331750412361) (lf 53331750412361)) (node (lf 3490077) (lf 112158239965260) (lf 3490077) (lf 3490077))) (node (node (lf 18143619751945) (lf 963882479503720524) (lf 114362497499206) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 963882476215304220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 8486466144289054965814) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490135) (lf 126452293746784) (lf 3490135) (lf 3490135))) (node (node (lf 10805772432) (lf 125352782102535) (lf 10805772432) (lf 10805772432)) (node (lf 8338874188302428700867) (lf 819749698637578284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 1026922978078392378) (lf 65427854647335) (lf 65427854647335)) (node (lf 819738704125280280) (lf 96766418878476) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212875288) (lf 828747003763834900) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 837753097467166744) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 94565114052652) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621353597059760200) (lf 112157300195392) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1269899) (lf 94567060668460) (lf 8191102054232423186464) (lf 1269899)) (node (lf 102815948431523) (lf 900803496411463704) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 837768491032854580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1720444884563640414) (lf 1026930672914923592) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1220629) (lf 102263910547514) (lf 11812012080) (lf 1220629)) (node (lf 3557187603) (lf 100059853537308) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1035926878395613236) (lf 14295916691) (lf 14295916691)) (node (lf 3375413) (lf 1026937271729553492) (lf 3375413) (lf 3375413))) (node (node (lf 32437539397651) (lf 1035944471588290644) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 119853210615836) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245099727) (lf 954865381221597242) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506539) (lf 828750301493461000) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064092) (lf 93468420816916) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 7527046284777389129752) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 8412634126500250615852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 1026940568519524416) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 98962489376779) (lf 108862389141536) (lf 81605370723245044590002182)) (node (lf 3020201997) (lf 8486466127796380549144) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 1035926877187342388) (lf 114912724033677) (lf 114912724033677)) (node (lf 3178761) (lf 8412670172889455689804) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235077) (lf 9060565056) (lf 111063023288394) (lf 117108257235077)) (node (lf 1387137825643986964) (lf 981886979388424220) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112082825364) (lf 100062001102902) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244351) (lf 8486529212276024311894) (lf 3244351) (lf 3244351))) (node (node (lf 1279038238836817932) (lf 117656804851798) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216672815) (lf 126451891093532) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504023779) (lf 918836585008037946) (lf 15504023779) (lf 15504023779)) (node (lf 3408249) (lf 7674728314962298044424) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 7113768971) (lf 828750302432985110) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 810731504266543128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 963864885371519020) (lf 57729259987013) (lf 57729259987013)) (node (lf 974899) (lf 126452293746752) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 954863182198259719) (lf 108862657576996) (lf 3288473609)) (node (lf 7449468971) (lf 1035911485635477528) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 8412634130898297126964) (lf 14027448523) (lf 14027448523)) (node (lf 3211543) (lf 1026932871938179148) (lf 3211543) (lf 3211543))) (node (node (lf 118207768879251) (lf 1026930672914726923) (lf 8781650082664010203198) (lf 118207768879251)) (node (lf 11437512784544503480342) (lf 8456241180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951382) (lf 918834387595395126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244363) (lf 1035947768177016922) (lf 3244363) (lf 3244363))) (node (node (lf 18143888220177) (lf 9060679776) (lf 18143888220177) (lf 18143888220177)) (node (lf 4765294659) (lf 810742498980167724) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 8412697184591615311930) (lf 125909316706469) (lf 125909316706469)) (node (lf 83571943604235) (lf 7010456379322219577356) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 9740205138888510980100) (lf 900814488306286603) (lf 6272613645666841002010) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 900803493190172696) (lf 11879620745) (lf 11879620745)) (node (lf 114362699792580) (lf 1035922480349102124) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121147447) (lf 954873079279550536) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 102258876825611) (lf 792726999885283370) (lf 1204243)) (node (lf 35737416605713) (lf 94565113888796) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448525) (lf 963869284760207412) (lf 14027448525) (lf 14027448525)) (node (lf 3178789) (lf 963886874932985940) (lf 3178789) (lf 3178789))) (node (node (lf 1261025489527668744) (lf 1026932871938015243) (lf 8781650087062056714310) (lf 1261025489527668744)) (node (lf 12416639157) (lf 1035940071326973980) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 981884781439172662) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490139) (lf 1035953265735155812) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 126452897874022) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 7822257251347178405932) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 102263038083130) (lf 131407143526599) (lf 131407143526599)) (node (lf 900803493189844999) (lf 936849886958714892) (lf 900803493189844999) (lf 900803493189844999))))) (node (node (node (node (lf 1335429) (lf 98965106622492) (lf 6272613642368306118676) (lf 1335429)) (node (lf 10773348927599370608674) (lf 963853888912588824) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181459499) (lf 981901273039798336) (lf 7181459499) (lf 7181459499))) (node (node (lf 42334217805837) (lf 819754091852234763) (lf 792721502327144480) (lf 42334217805837)) (node (lf 837765199746654346) (lf 8043699234030272217112) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921869) (lf 837768493180338228) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162371) (lf 109959619280968) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 116553870213131) (lf 12752191550) (lf 29139004497941)) (node (lf 12550840499) (lf 963870381587218460) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 837769590544482358) (lf 14698569923) (lf 14698569923)) (node (lf 3506485) (lf 116556286476372) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 116556688949255) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 119854821228572) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 102262634971194) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244399) (lf 828753600028393480) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483101701) (lf 119852807454727) (lf 12349243412) (lf 2483101701)) (node (lf 125906229502117) (lf 774702705234247704) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 918828890439909420) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438291503) (lf 119855223881792) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 1026919677798285323) (lf 122056528871456) (lf 1695889)) (node (lf 97318390243469) (lf 981868288764755992) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 7822320306140008218676) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326217) (lf 954875279644983372) (lf 3326217) (lf 3326217))) (node (node (lf 954846693886673028) (lf 8053587979) (lf 1507432) (lf 954846693886673028)) (node (lf 101167217918116) (lf 102261695397916) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232641372183) (lf 100063611715638) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408193) (lf 1035945570495938646) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 119855828107354) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 6715425585324827770924) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 918836587021303866) (lf 15504007331) (lf 15504007331)) (node (lf 3506553) (lf 111059801817096) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 9329115164) (lf 855785094336987158) (lf 13221798021)) (node (lf 15503581351) (lf 7822239225953552613400) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 981879284820557868) (lf 57729259986953) (lf 57729259986953)) (node (lf 1666396739890462770) (lf 7822338331533634011208) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 12349390886) (lf 5436219409)) (node (lf 11879702699) (lf 810742494416699420) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 918833288486420532) (lf 13893198023) (lf 13893198023)) (node (lf 3408153) (lf 112158642536524) (lf 3408153) (lf 3408153))) (node (node (lf 963853893275631750) (lf 109960223342664) (lf 8781541999571487998020) (lf 963853893275631750)) (node (lf 105015777091735) (lf 981894675969933340) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 954863183003811894) (lf 1794139) (lf 1794139)) (node (lf 3342673) (lf 119855224012890) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777233) (lf 1035953265466703879) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 7379517379178834346028) (lf 13624713411) (lf 13624713411)) (node (lf 15369535652) (lf 1026922976333529146) (lf 15369535652) (lf 15369535652)) (node (lf 117656804573195) (lf 7010483400919983849484) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 10268778629) (lf 918828891312324652) (lf 765696606027989018) (lf 10268778629)) (node (lf 101166882275492) (lf 1035911484024553496) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699792520) (lf 94566456688684) (lf 114362699792520) (lf 114362699792520)) (node (lf 7986798679) (lf 963880277863219272) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 954865381221548043) (lf 855777394668585002) (lf 5570224147)) (node (lf 1369129474381414416) (lf 900818886352863260) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432081) (lf 981883682867068980) (lf 14027432081) (lf 14027432081)) (node (lf 3211559) (lf 981901273442500692) (lf 3211559) (lf 3211559))) (node (node (lf 101715631349911) (lf 112159515148364) (lf 122059750096976) (lf 101715631349911)) (node (lf 101717040857240) (lf 116554675683356) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332690034775) (lf 100063611977782) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375457) (lf 125352782151780) (lf 3375457) (lf 3375457))) (node (node (lf 3422871587) (lf 126452293746699) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 8486340038001930223660) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 981894675969933376) (lf 135805726941351) (lf 135805726941351)) (node (lf 918817896196046872) (lf 104463000387596) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 1335431) (lf 100059182235659) (lf 7231844334202947633172) (lf 1335431)) (node (lf 12148056227) (lf 83569997479960) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 8486403088396713525292) (lf 1630279) (lf 1630279)) (node (lf 876621) (lf 116555346772032) (lf 876621) (lf 876621))) (node (node (lf 95117487743109) (lf 98960341893131) (lf 12349341728) (lf 95117487743109)) (node (lf 26941055131685) (lf 954846690329395224) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 837768495193604148) (lf 5436448837) (lf 5436448837)) (node (lf 3227907) (lf 1026930674659786824) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509573) (lf 9060483136) (lf 936856486981271620) (lf 46731190509573)) (node (lf 12282388643) (lf 1035927976698888220) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647124) (lf 837769592691966006) (lf 186922681647124) (lf 186922681647124)) (node (lf 3424567) (lf 8412697199984778100822) (lf 3424567) (lf 3424567))) (node (node (lf 981886983751221386) (lf 1026938369496236039) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356211759) (lf 7114326044) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457250336) (lf 900822186498523194) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3482023) (lf 891813890416492552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 6442680331) (lf 104463537258516) (lf 2483200005)) (node (lf 1368103) (lf 774702706844860440) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8412670155297269645356) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407076245678) (lf 8053850176) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 98964099989515) (lf 8781650066171335786528) (lf 1695879)) (node (lf 95119165653132) (lf 83569998037016) (lf 95119165653132) (lf 95119165653132)) (node (lf 6376005711) (lf 8486403092794760036404) (lf 6376005711) (lf 6376005711)) (node (lf 3162383) (lf 8486466156383682871372) (lf 3162383) (lf 3162383))) (node (node (lf 954862087250813060) (lf 954873081225707592) (lf 108864402407486) (lf 954862087250813060)) (node (lf 101167217803412) (lf 116553870213148) (lf 101167217803412) (lf 101167217803412)) (node (lf 12618104422856248573974) (lf 8412616117599299239990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3547567) (lf 1026940568519573594) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 125351037239303) (lf 6375596059) (lf 6375596059)) (node (lf 12819284142) (lf 7527082324569524437036) (lf 12819284142) (lf 12819284142)) (node (lf 57731139264581) (lf 8486457139288823463994) (lf 57731139264581) (lf 57731139264581)) (node (lf 3416479) (lf 130851011411976) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 810742499986800684) (lf 101165136936982) (lf 319495)) (node (lf 8486322024707295297670) (lf 819738703521300504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 94565114314796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859795) (lf 8412634141893413404744) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1026920779927552054) (lf 8191210143922015158310) (lf 14026940557)) (node (lf 12819226795) (lf 900814488306286620) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 954862084163272756) (lf 16040714439) (lf 16040714439)) (node (lf 3375389) (lf 1026932873683042380) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 109959619084295) (lf 13154189380) (lf 1253401)) (node (lf 100617327796375) (lf 109958276907036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 954863184614424630) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490133) (lf 125352379449440) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293649) (lf 125351439925259) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 8412535047308448284716) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 102263037886522) (lf 61029942616103) (lf 61029942616103)) (node (lf 83571943637016) (lf 738667311682322444) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 13490135177) (lf 1026915279751708679) (lf 122056126218266) (lf 13490135177)) (node (lf 101166882259080) (lf 7527172385566955733016) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 7822239241346715402292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 963880279473832008) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 102263910301754) (lf 12349472816) (lf 12013707411)) (node (lf 11879686289) (lf 981883680853491740) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 98963160825908) (lf 5839167571) (lf 5839167571)) (node (lf 3195179) (lf 1026937269984690260) (lf 3195179) (lf 3195179))) (node (node (lf 101715631349897) (lf 116554675683335) (lf 14899019870) (lf 101715631349897)) (node (lf 1414164371814629402) (lf 116556286296092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 1026920779055136822) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 126452293894246) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 9060728938) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 900814488306450476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 109958276907072) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 981868290979348504) (lf 108861046964236) (lf 981868290979348504) (lf 981868290979348504)))))) (node (node (node (node (node (lf 286731) (lf 1035911486239457304) (lf 828744804740546580) (lf 286731)) (node (lf 15235113123) (lf 774702701744455704) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 94564442964012) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 981896874993221696) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 94565113888779) (lf 738678306798600224) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8412616101106624823320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 819754095341912116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924214) (lf 981894677043822664) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 102262634921995) (lf 108863462883376) (lf 12013756563)) (node (lf 3691421747) (lf 98964099989532) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1026919679140855860) (lf 14430150867) (lf 14430150867)) (node (lf 3244337) (lf 8486529211176512684116) (lf 3244337) (lf 3244337))) (node (node (lf 828750302635278472) (lf 1026937272333533268) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816351084699) (lf 1035945568885194780) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 100064014712886) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391851) (lf 81372987424776) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 9060220956) (lf 6493992585651732906004) (lf 1335443)) (node (lf 12148121765) (lf 6862963498122637312024) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 7896125292435443646508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639368545190641708) (lf 117654858416192) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 918813498284261508) (lf 963869285364187188) (lf 8781505950983259668512) (lf 918813498284261508)) (node (lf 26941055082509) (lf 954846692342661144) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 981883680853590068) (lf 114912724082885) (lf 114912724082885)) (node (lf 3514795) (lf 109959619362888) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 126450682822663) (lf 108864000032838) (lf 117108257235091)) (node (lf 1482805) (lf 900822184887795740) (lf 1482805) (lf 1482805)) (node (lf 14295908548) (lf 900819985864589366) (lf 14295908548) (lf 14295908548)) (node (lf 3473723) (lf 117654858498134) (lf 3473723) (lf 3473723))) (node (node (lf 10477894764999764770828) (lf 1035945571099918422) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705591) (lf 125352379449372) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 900822188511789114) (lf 7181492323) (lf 7181492323)) (node (lf 3539315) (lf 104462731952136) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074084997) (lf 126453166161948) (lf 114359142055956) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8486313005409049673752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 963864884700430380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15973613744) (lf 125352782102592) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 100064618348598) (lf 792723701350400036) (lf 3288473613)) (node (lf 4228259887) (lf 1026904285978066968) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7896125296833490157620) (lf 6375989319) (lf 6375989319)) (node (lf 3326223) (lf 8412697194487219961932) (lf 3326223) (lf 3326223))) (node (node (lf 84023517438318590189256710) (lf 109960223260744) (lf 122058542137406) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 126450682822684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 918834385984782390) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293511) (lf 1026940568922259546) (lf 3293511) (lf 3293511))) (node (node (lf 35736342749213) (lf 126450683084811) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 8412526040109193527340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 8412679170193105797178) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473791) (lf 7305586270103599759372) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1630343) (lf 94562295316491) (lf 891795196571336726) (lf 1630343)) (node (lf 11879637129) (lf 8412553050711841521688) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 1026915281094344748) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523817079) (lf 954873078608461896) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 100064887242806) (lf 999890383721447462) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 94564442800156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 8412679166894570913844) (lf 53331750395977) (lf 53331750395977)) (node (lf 3522845) (lf 112158642618444) (lf 3522845) (lf 3522845))) (node (node (lf 1261025489527685140) (lf 963882476215304203) (lf 122059079008326) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 981896874993221660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 963870382929657910) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359067) (lf 8053932128) (lf 3359067) (lf 3359067))) (node (node (lf 1319064) (lf 125353386295396) (lf 1319064) (lf 1319064)) (node (lf 1613893) (lf 837764092986343468) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1035930175990972474) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 819738704393715736) (lf 792710507210866700) (lf 819738704393715736) (lf 819738704393715736))))) (node (node (node (node (lf 1106053) (lf 94560953008135) (lf 7010456383720266088468) (lf 1106053)) (node (lf 55528894275619) (lf 83567178907672) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 94566053576748) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960547) (lf 112158239719488) (lf 7449960547) (lf 7449960547))) (node (node (lf 1400971) (lf 94567329103916) (lf 747685506053357600) (lf 1400971)) (node (lf 102816082649251) (lf 900803496814116888) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 7379535397975390371892) (lf 1679437) (lf 1679437)) (node (lf 1720444884563640382) (lf 1035937872303882312) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 29139004465171) (lf 109960223064128) (lf 130853695766576) (lf 29139004465171)) (node (lf 3959873587) (lf 900819985864507420) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1035926878798266420) (lf 14698602707) (lf 14698602707)) (node (lf 3391797) (lf 1035944469642133588) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 116557293109332) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 1026940568519524380) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967062742) (lf 1026922976333267002) (lf 14967062742) (lf 14967062742)) (node (lf 3539307) (lf 87970057289736) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1089541) (lf 116557292929052) (lf 828759098391920660) (lf 1089541)) (node (lf 15369412773) (lf 7822194189957278826520) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497987) (lf 8486421102795223040044) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324303) (lf 1035947767908483136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 98965375418420) (lf 8191246169420499304480) (lf 1187979)) (node (lf 97318390292645) (lf 963853890255241240) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260804) (lf 98963160563764) (lf 114362968260804) (lf 114362968260804)) (node (lf 3211529) (lf 8486457149184428113996) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 7114063883) (lf 13960151120) (lf 117110136316053)) (node (lf 169328347742228) (lf 102261024309276) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295793812) (lf 1026920777310011446) (lf 14295793812) (lf 14295793812)) (node (lf 3277119) (lf 1026938369899003990) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305586188) (lf 117656804900950) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823216672799) (lf 126452293746716) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789635) (lf 8412634134196832010298) (lf 15369789635) (lf 15369789635)) (node (lf 3424633) (lf 107761266884616) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 9329000476) (lf 87970996813846) (lf 13221601413)) (node (lf 12282290339) (lf 6863008534118911098904) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 963864886311043116) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 8053932096) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 954863182198259723) (lf 8191291207615796346916) (lf 5435957257)) (node (lf 4228243495) (lf 83570937643032) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 8486421107193269551156) (lf 14027448519) (lf 14027448519)) (node (lf 3227927) (lf 1035940071327137868) (lf 3227927) (lf 3227927))) (node (node (lf 118209782161559) (lf 1035937872303685639) (lf 1071961172301643838) (lf 118209782161559)) (node (lf 105015777091763) (lf 918844280247222300) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108003719927611542) (lf 918834387998048310) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293515) (lf 1035947769116541018) (lf 3293515) (lf 3293515))) (node (node (lf 35736342732825) (lf 8053850123) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 810742499382820908) (lf 5033746499) (lf 5033746499)) (node (lf 15369781444) (lf 981886980462428218) (lf 15369781444) (lf 15369781444)) (node (lf 9059926027) (lf 84671790792716) (lf 9059926027) (lf 9059926027)))) (node (node (node (lf 9740205143286557491204) (lf 900814492802809900) (lf 828750302701420570) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 954846689523925016) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 1035922480751755308) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800679) (lf 954873080219074632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 102263910039610) (lf 12349423658) (lf 1543675923)) (node (lf 1369129474381430828) (lf 94566053412892) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027448521) (lf 981883681256456244) (lf 14027448521) (lf 14027448521)) (node (lf 3195173) (lf 8412679184486756958292) (lf 3195173) (lf 3195173))) (node (node (lf 88520954929301) (lf 112159515033676) (lf 1071965570348154950) (lf 88520954929301)) (node (lf 101717107974297) (lf 112157300195356) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410617757850) (lf 981884782781349942) (lf 120410617757850) (lf 120410617757850)) (node (lf 3539291) (lf 1035953266674679908) (lf 3539291) (lf 3539291))) (node (node (lf 2617548835) (lf 126451891093515) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8043618180232095678508) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 918844280247222336) (lf 131407143526567) (lf 131407143526567)) (node (lf 900803497418096664) (lf 12349177868) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1597573) (lf 98959536390155) (lf 6493974571253223391252) (lf 1597573)) (node (lf 10773348923200854310916) (lf 981868287690506264) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 7896107278036934131756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 116554675683392) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 837768490630152203) (lf 855785095008075808) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 8412634115505134338072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996997) (lf 8412553066105004310580) (lf 5167996997) (lf 5167996997)) (node (lf 3187075) (lf 8486529204579442917448) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 117656804573248) (lf 999903583229689918) (lf 46731190542357)) (node (lf 12148170915) (lf 981884780365135900) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7379535399074901999670) (lf 14698569875) (lf 14698569875)) (node (lf 3522869) (lf 116556689129556) (lf 3522869) (lf 3522869))) (node (node (lf 102264984453258) (lf 116557293273172) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738356244527) (lf 119855223881756) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818512) (lf 7527172404258653405242) (lf 193520556818512) (lf 193520556818512)) (node (lf 3285391) (lf 91268592222216) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 119856096296988) (lf 999900282278887444) (lf 4630585349)) (node (lf 125905692565637) (lf 8412490000317058220056) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503516619794991923246) (lf 125351037239360) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 98965107064884) (lf 10738270240) (lf 1433739)) (node (lf 96768634470564) (lf 981868290106933272) (lf 96768634470564) (lf 96768634470564)) (node (lf 114362968211596) (lf 7896107282434980642868) (lf 114362968211596) (lf 114362968211596)) (node (lf 3178765) (lf 8043744298613848326220) (lf 3178765) (lf 3178765))) (node (node (lf 954862087250813074) (lf 9060728896) (lf 15973417070) (lf 954862087250813074)) (node (lf 101167217918100) (lf 102263037575196) (lf 101167217918100) (lf 101167217918100)) (node (lf 12618104422856248672326) (lf 7822320307239519846454) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440961) (lf 117655798104150) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 119854821228555) (lf 6375612447) (lf 6375612447)) (node (lf 105015844192430) (lf 6862999537914772619308) (lf 105015844192430) (lf 105015844192430)) (node (lf 1035953273856082082) (lf 8043735281518988918842) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539321) (lf 114358336749576) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1105927) (lf 9060728860) (lf 882806692101259286) (lf 1105927)) (node (lf 15503646887) (lf 8412535036313332006936) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 981879285223211052) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023651) (lf 7896125307828606435400) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 100064618610742) (lf 999900283486847014) (lf 9731940489)) (node (lf 11879702695) (lf 819749693805658140) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 954862083492184116) (lf 14966972619) (lf 14966972619)) (node (lf 3490073) (lf 8486529206778466173004) (lf 3490073) (lf 3490073))) (node (node (lf 7896026202252887867526) (lf 109958276907019) (lf 111063828348996) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 109957605818396) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275530) (lf 8412670160794827784246) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375445) (lf 119855224127578) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 1035953267681312868) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 7527091331768779194412) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1035930175722487866) (lf 1892455) (lf 1892455)) (node (lf 125353386082315) (lf 87970325725196) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 13490004101) (lf 954857684640038919) (lf 855785094605422618) (lf 13490004101)) (node (lf 96768164659336) (lf 83569997774872) (lf 96768164659336) (lf 96768164659336)) (node (lf 114362699776136) (lf 819754092523339828) (lf 114362699776136) (lf 114362699776136)) (node (lf 7986798647) (lf 8412679177889687191624) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 963872583899070522) (lf 909820590197129258) (lf 5570256915)) (node (lf 11879702701) (lf 918833285130780700) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 981883683269722164) (lf 14027399313) (lf 14027399313)) (node (lf 3227943) (lf 8412697198885266473044) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462601) (lf 112158642372615) (lf 13959495760) (lf 101715094462601)) (node (lf 1531963) (lf 1026937269984591900) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 8486529194683838267446) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408225) (lf 125352782266468) (lf 3408225) (lf 3408225))) (node (node (lf 6644097059) (lf 9060679786) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 837764095804915756) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 109957605818432) (lf 131407143297191) (lf 131407143297191)) (node (lf 954846692946640920) (lf 7305793435686459179020) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1597575) (lf 100064886702108) (lf 7305631310497920057364) (lf 1597575)) (node (lf 15369281699) (lf 83570937004056) (lf 15369281699) (lf 15369281699)) (node (lf 47833655337027) (lf 900814490588217388) (lf 47833655337027) (lf 47833655337027)) (node (lf 876589) (lf 116556286296128) (lf 876589) (lf 876589))) (node (node (lf 112709673787525) (lf 900818890580885556) (lf 999900283084193824) (lf 112709673787525)) (node (lf 26941055131661) (lf 8412670144302153367576) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 900818886352961588) (lf 44535388872717) (lf 44535388872717)) (node (lf 3252619) (lf 1035937872572366920) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 6442975243) (lf 13154844740) (lf 46732801187861)) (node (lf 12282388627) (lf 100062672109596) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 8412553067204515938358) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522871) (lf 981902373625217110) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 1026938371845161046) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 8053850140) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556703776) (lf 8412616119798322495546) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359091) (lf 936849886690279432) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 125353386082332) (lf 8191237155624174780436) (lf 4630683653)) (node (lf 30239724199971) (lf 7379508360984463310872) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 8486457131592242069548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958097) (lf 8456503360) (lf 1958097) (lf 1958097))) (node (node (lf 1695919) (lf 98964502642695) (lf 93469494558756) (lf 1695919)) (node (lf 96768634421388) (lf 83570937561112) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449747535) (lf 900818888634728500) (lf 7449747535) (lf 7449747535)) (node (lf 3211535) (lf 963882477557563468) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 954873077803057163) (lf 8191246185913173721150) (lf 1237015)) (node (lf 1499191) (lf 117653516058652) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 900819988146356278) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162439) (lf 119853881753690) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 125353386082400) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192430) (lf 7822230229749414133804) (lf 105015844192430) (lf 105015844192430)) (node (lf 6778806341) (lf 954865382698156090) (lf 6778806341) (lf 6778806341)) (node (lf 3359103) (lf 6272559594774731063308) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 810742500255236140) (lf 8191210135125922136086) (lf 581639)) (node (lf 11879637157) (lf 837753097870065688) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077023300) (lf 94566053838892) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1859763) (lf 918844282260521032) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 100062672109575) (lf 108862791794726) (lf 10805715081)) (node (lf 16040452267) (lf 918828887084204060) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 954862085102796852) (lf 16040845519) (lf 16040845519)) (node (lf 3391773) (lf 1035940071595622476) (lf 3391773) (lf 3391773))) (node (node (lf 18143619768341) (lf 109960223506504) (lf 130855037943876) (lf 18143619768341)) (node (lf 105015642742935) (lf 109959216431132) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 954863185017077814) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3539285) (lf 125352782102624) (lf 3539285) (lf 3539285))) (node (node (lf 87045020344130017658339344) (lf 125353654567012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 8486322023603420708908) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 8486529196882861523002) (lf 57731273252903) (lf 57731273252903)) (node (lf 83572212072472) (lf 93467883945996) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 7379382255801213173892) (lf 1026915279751708683) (lf 10335617050) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 7896026217641687826484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577650871) (lf 963880279876485192) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 1026922976333217799) (lf 999900284157935664) (lf 14161191059)) (node (lf 1450157) (lf 98962489376796) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 98964100350004) (lf 6107603027) (lf 6107603027)) (node (lf 3244331) (lf 1035944469373648980) (lf 3244331) (lf 3244331))) (node (node (lf 6789122479188201341064) (lf 116557293027412) (lf 130856782774366) (lf 6789122479188201341064)) (node (lf 1414164371814563866) (lf 116556688949276) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690001951) (lf 1035927976967716918) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391845) (lf 8456700010) (lf 3391845) (lf 3391845))) (node (node (lf 11476983971) (lf 8456585227) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 918828887084367916) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 109959216431168) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 83571944194072) (lf 891789699013197836) (lf 83571944194072) (lf 83571944194072)))))))
set_option maxRecDepth 524288 in
private def p34750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54a0c8c1df00d505be031816f0df103c604280f1033e0642966c0f92597018c0a95287819a4a1a95bc1bb00ba0d0c95b444780ce111a396c6cf0e594b262c88593258f143c2b752c589e212ba961c0ef02be0512960c02908314afe0a5810aa57b10dc2a751a58092469295dc2df0c7949b606a9272848f017412346c395b6187c5a440ad8d8602b2917c4d101811bce379809a964b2c2c1d08b248dd31ba435646bd815a48bc35e4f1f85f60302358c37106c50bd635887a90e0e0bd23cbcf551e7e15f478f474b8f2e02b23a0c7410f761d2a244c09109111d0e07280c08d830c040604427815a49b40a34005815a1af436087b90f521ab43a18005084d1236048848c800b001403652718062026a363c6c7015949ae05686bd0f721ab4036525b8d7a02b23d0c37917cd1b1636282468df71ef43d0865480e30164038400982c6032c162800885e70f04179400980b249ac3b886fb048a0024001925aa4d7016435986d324e11e5e935824a8e5f1e5c39752b98d9e1b6a36cc00d015a1b6434c473f811e1cfa379c6f301591afe35f80ac8dd74ac41e541df8dd6077a948d2910d754ade0798144a56b14042ba8558850b021c14252b387360f0a92ec7c30e471ef439142b58116036c15a925ca5631ebc39b52afa55a292466e811716094ab6956811502322dea956caa3023e2872955c4ff249d1a9e353875ca553475c2cc52a78cce1a12952c7c30ed31ef43b447338d9e1bfa390c7330e411ebe3d887aea5471d943be87c88eb31ef43ac52a186120caa94fd23506514a76338857d0d214a6e1848328a533188c7215297861e0e9c1be525381b2494a3dfc7c10f7e48e294ac4df0b214a4e26392728d47035c351528f86124a3a37ec287015a1b6437e46f78f521bda375c6eb25231ea4358528780ba4a1a947c32904060df2946c7c10e411e561ea84b68d3f1bdc34f87950c6d4a2e1949289a46a1a12382c6fd0e0a0bc2943c03300d548de91b8684a50b034493946b98f761ae2941c2c924e549ae93586f6a4ef017493b52678116037405246f38d7a1ee435b46a38116010c05246978de61bec34b86a30d5a1d1c93352818d8202b2933d26700d949fe05684290d8249f63d48742a4f71bec3b88746a4f31c24178527783e6091a93ac3cf0a6a10b2939c0ad0d7a1a5c38182f0a4e301ac00081448e0b1eec382526f812213340605269a4d202b2367c7a90d9d49b6367926b8f521b02934c6c3237e0512384c6a30e11499e0028428a4cb18ac5e452538116494a365c7b90d95078602d81e0a4af495c379526383720512930c2e106cd497e3dc86f28e7f07e414c46e98f721cfa36cc7bb0d7d1a6e16c83ba83c303cc05686bd0d7e1b0434b869b0d3e1ba436c86cf03c2064c2ba8146a4bb013405246f981f2054a368c6d10f2e1be292dc14500d6496636592578f721ab2364c7bb0d910a560478294a36b02448da52558d461bea3c3c7bd0f0d1b1637d80ad0d461b1214ac2dd0529066e046819aa4a7012c0525251a3361a0a0cec08d0339467e333919ea4030b941dd471f87fa149a354c6a90e3d080e9008720840308041018662a49f1474926c75d0d0e1a9e35387b4a4971aac90752498cce491e91c86ab8d561efa922c1d10b31490e1be86530ab149060a78366a47f19a43048682a47b1d7418486a70e2a0caa91dc10d030148e63338690a3db47b43905237865648d63d6870f8f7a1c3a919c7ad0d0d1a963d786a50e6e0f0a3b0c7610d571aac3d58686a4630ba41e1522f8d2e1d4c275522d81ce07a2915c4fd0a3948a633a84230a6d489e1898336a44b0eec911c0bf0b254886086832aa43f194c195521d8cce1a1a90dd1b9005948660eb81a9242f043429452158b3213f43bc92138eb61472908c7390789483e3398690a41b076c1e247338d561ccc1e2520b878a0d2439987198f821c62904c7590f7a1dda903c1d70789481628085588e231c441e286a50e6d480e3df92018f821c328ffc37323f147f6183832aa3f701f423a51f9862a04bc19b51f782860d223d1c7a30ca947d6370875b8f621d6a3b3c7670f821b7236bc6a70dad47ce3b6877d0e5147c63ab91ef8f821d9a8f6c7c10f5547ae29b875723d31f043b051e7a3c6198a8f2c7b10e21478e01380290b6d478610382df0525477e33c81430a71477616e8290a3b70b6c14951d98b2e475e3d787b10ef1475633983a1068d474e27e851aa3a3004c014841283f707ec0fc838ea39f0e2c1c7808f03f20b7414951cd812213541ed848ca39703e409951c9a15a114485951c79f6e11447d951c585e21bcc3dc8702a387019c220867b087d47063a291bf8f2e1b428dec315066946ee05c80bd005946e60fd81fd0cc5152e33d854b00ce135422051b780ce135421f51b589ae12328d9c333026546c626f80c0a35f195c32e854c8b3715e42cd51ad81f204d28d5c0b103d108860928221005915462a886590a9546a611785d4890b02441ea8484a34f133c033846507a611028d2c06101c611ac03f4485894e133424251a38472089401651a183fe0a423bfc7bd0efd467e342919d8d1e466e3d591998f821efa8cbc66b0d0d46560848198a32719b434351918a161434016518f8d0e1934194518d861e0e541bd518b83fe0b6c12e51898aea461e2808556a30b139c22fc42308bd) (ReplayFast.packedGroup 6 0xcac1e2819f1f994efe01083732595403e8078fcd834a3f327e1c19f03423f0a7ebc1a31fad4ef647788c50742243247cc57911f14eee81a907903463fba156c70f055a0cba102c205040e198a9dcc663040e0e3a9dbd1890aea4ed63b487770b314ece02e81ef0d294ec604484c30ef94ebe095833ca153456c2ca90a8a75b0e140cb53ab8cde1a3a9d4c2d5055e07e414850399fe200e481c53a7878a463e39a87370e1e1ebc8c753a5808e01fa3dfc7bf0f554e8e304918121ca178c8b453a18a2215041ef86628977018c25d52a5a73a0304046838e8f334ca48c946e9a54a156225dc0670aa10d3625d84530dd210aa1a2c3450c9a0d32380c7990e014e7e2fb825c812f4a4404b539d811e0b7406046998d321aba213c05b084d4e6e02a802ca73316cc9cbc67d0cc510a626485db08514e56080815a8837135420d53938b2e1ddc3bc87590f5e148c28e844d0c961a0a9c8d1e50e6d4e3e18d8388a4970e9c925538da3321a329c1c4fd27054e2e2be9389a53a4e1e2cc93858ef61f229c1d29d0a3a4e063ad87c4a6ff089c19a537d8cce4aaa09ec50f0ad504de09e8013026d4dee36f8776a6f319742e753778a121c7a4f7c2dd0779211642289ee88370f6c22044118822005c20d5375809e12ac9b9c3d508254dc632b85d0a6df15e42cc536d8a1214a29b5c315071d157e2c2855ea6d313f44e3c7590a35211642289c6a6cf142429649f587360dfa495c235067521164fa87ad0dbe211498c892aa6cb053c9b1c67f0aa54d8633f8364a6bf141c295535d8afa16629adc30707420d221ebc65d0ba2173c02a83d708254d662838528a6af0c4c19c53558812174a392c72523ca4a829a9c67f029e0d929a8c5730ad54d3e1c9838aa69b16bc2e7534b8eee165a9a4c67f029e15329a3d1d70d0d4d1620185cea68716c401653418af2156a99fc07d08ed484e27f92130ed527d690e89f4a67b0ffc25b533b85ba0eea99cc7770ef21d643d7851d0c961a1a99bc1db0b3d4cd6998832aa66716c42d7802ca6631934343532f8a1215a2360c2f90d814cb6946837ea65719ac3439329a5620f12993c11f03594c961c09323a51a1b72990c30907014c7e0fc8292a63b1ebc3c4531ba61e1b8298cc08501064c5e0eb81aaa62b4ad4989d30f0ed54c46392930f8f5e1a1a93ec4ff0ab91d1e16e8385077d001e02e874724fa49549408007048d4c3604484c50ef94c2e04580d901814c2602780a6a60f10a4374c6e900d948be073922ea60b00dc066845b00d94c0e02180a68b1b1634980c50f0ad14bfe0808196a5fb158c8c552fb82e64b2a97cc663237200b42d7823a83230f040da8190a5ef06fc1a18144a5eb03ec0cb52f3832e066c0848568a5e300d403645ed8bda17cc33152ef8b6e198a976c3df07ba198a92bc4550bbe01bc92b8246a5d7133c22052e98a0e149a364c6c904914b9e1898334a5cb014407c833325c705cc099469f8d3e49da970c4bf0d794b7e03180c0a5bb030c018806aa5b70ef418d838e8f4f07c414387a7042d4b6609a813d01fa0cd296bc5070e3d4b5607c815aa5a70154209402f805e01ba93dc7b1082d46c617291b08d9349ec21541238d92048a968c30906f54b3e267843e849b1b4412652c3a37e003295cc4cf09f149e63569286a4eb0f4c209527180561052931c2c50bba471412346558e5619520c9c1472572064a92dc3d3088d47868dc823a8f830f4c22047bd899e111a081c02702060cdc11d47bb8eca1e423dcd2790d651ec61ec83d70cc51ea617283bc8e0b0b0c14e81f10e0a0a1a3d3c6f10dfd1e963bd85968f47055433f836286d31bdc122436186c2196c1b4479f849649ec21441e1837a0782379c0830de51b1602e86c48e9701743a5469780be1a5a2a5c54b0a990886095822085e70b1c179479d898649d23cdc1b3258500260d980088f27020c938406d80b201b2035c05900d501be02c806e848b0174122409b8106026a143c087050d064e04281928853017c21440978106025a23fc08908fd10b602f842c8857017c215424980ba0922126c05d0499092e02e824a8293016c0a4414780b6051a0a2c05b028911f6044847c8133020c04c478b8f621e8a3b1c7b10ec51c763d8871c8ea31ef43a846df8f7a1b7a34ec7a90d391bc63d486f08efb1ee492d46958f721a5239ec7b90f251cee39e873a8e571cf439547178e7a1c5a373c73d0dcd1dee3be877a8edb1df43b647658efa1d923aec77d0eb91b963be86e48f031e743c547498f3a1e02398c79d0e911a863e086a08c4f1cc431347998e621e6a3c2c7310f091dce39887728eab1cc43aa47718ee21e6234cc7bb0d311bbe3dd86ee8cab1e9c32a47918f4a1952350c79f0ca9189e3c88626801b1a84006469d8d3a003234cc69900191a5634a800c8323032c02c8190a3bb03cc02d926281e306c407851db811e47828dbc08f23b5468604791dc8157022c05544878122121a245c09109150976032825c8533023c14c4291811e0a42149c08f0525465604791a0852f023c14b444180ce11020acc06302b1056e031815a80ff018403f40a78116029a052c08b014902a604580a882af018c0ab415580c605528c5c08d232906660468198832f02340cb444380ce110a222c067088910fe033843e8df30f6c8db41df80ca462a0a9c06302ea)) (q (ReplayFast.packedGroup 6 0x3ee4446844900ce007c00783e7082610b48e39436885b123c03084a71f6a01940308f971f7610b42ef89c4a887180c4e6888d089e11544bf9437a86e1a22a20c455089e4572a1fd15308b645a2446c603139a019c8b4888d0c122712a1ec7ad28771c3c8fe5439a2ca11748b454378f5a1d64291541d895a029a0fbc1f703ea1a82a0dc6a10f554e4e0308063038a06027d6c6a70d0526364df861b1391180e301806700c226347d949d7889a3eb24c6c603283a112405e80b100ca01847db8fb91f2e506c27c844d0bbe123c7d784a71f6a10b44f6939313ae10244c6541b8c06506aa1ac5ad0ba1275e304860b13ad50ce32e86570a9d50c60308276a85f006c0078134a85b21440eb8932a84b4c343564603a83a180ca129429111950ae33d9182a853112405e80b1089e45748bb917d09f2123c253842d22e5509622a888d817a019c8b385930cf645aa301c603213250740339429284a2234a1590ac911b032c22d8449017a02c4033806320ca454c8b2816309f2123c2568ffd006201ac35786b901321e4c0eb888d10121824403488d8036003c44683730275223614d8067001e0074204812f047643344468609125150ae0bc81e4a8531154a0e917700ca4394a1485e30c7e4602a14d42913d9180e301845520951d06387832e885b0f3c26080bd0bae164c2c885310aaa1d04216460380ce410a2ffc6030cae17fa84cc0672855415e82b8163213150ae8928455226950a68ec8688a84f20fc30d884aa013058c80454238cce1a32a0ed42308ba5074a12c06722d1508ea0e942180c2019c7d9541f83de482aa0ec45308a2506e0308fbaa8334aa434447418e8211f2a0bc39b2471223644688bb04222782a0ac70f0651504e058815d03d643a2983c00b00064c1aa08c1c502fd43a6031806121d1503e08c8522a2d702f403380630b2645ac2c8540d87260daaa05c06500c601847cb905302c6422a8c1c06700c6141c2a7516d80c23ee28b5c50f0a9d43a680390e91f0a018c0308f8982be3e22874c063200e01847c65007a1d2058c0b29006a1d340640b0904ca1cf058c84f41e581620792870d16b21ce43842ed90e8a2d7460c8b585dd22d9460e2ef85e32305502634887a58f4a1f22a03c31b077550161d0920f28070f0ca00c73b0f954ffe387832aa7fb082c1748276914b251c3f781db121d20be41788a4a7f70194031831306cd4fe6033806527ef16b430047bb8cea1eec91453f5823248aa003c2c5000d482e16286c48d2f1a5c12341bb837206ec90553f38cba198410453f185324fbe18d838aa7db07bc1688246a7d7010c06b807ea7d3005c00f802500564f9e8c8852a8ee31374220474f8592031c94045638ac6067223fc47f0c6e1dc43a753e581b202929f1c3e30cc51636240858c8d3f178c30b869ea7c3103c02885d2a7bf076c9eed3290d114f669ec87288b7b1c3438b86a10f6e16f434153dba7b64f7450c811916ed4f7608a811f153d4f6e5228b01022e3362452c7dd0fee047c3f0482f914a205408c882e914b045c08a88a4a7b31db42ac53d78cd21a0a9eac50727a719fc33147bd88e61ef423b53d18cfe1532475c64b0c9a23aa9e7c50f0ad2106c2a953cd8b5a173a9b9c5d10b9e01549b953cb8cfe15229e4c31902520cea9e3c5790aad4f161fa840700594f0e1b9807d03094f060d791f50a414b0600992c0a77b0e841e252bd809e02aa8fbc08b011e08d415e507b844e0ae283bc227067941c68f48538a0db045c915503d8c3e223a816c88f0c3e27ea3c8c7910eba146a80ac47b231125be312896ea01b08bc2e84fc1a03240340d08fc0a01f3f2443a500b82323fd61958fd58e2e1edc3434fd1a67216627e4c61d11113f0e11582b89f7f19ec95e4a05874e467a4f5c7ad0e1e4a6a46ac281011e23544f581a1034640524f5c8d50116023c7df819f1fa125be30f896e937313fc28e416f812202340b746798cf247da49cc7150eba48aa475c51d11cf0cac2b8c7170ebd05d6045808f057505be284856e82b7022c04782bc82a723ac0a9816f00424b2c0ad80b7076e239c2b8817510a915c642a830f012202342b8872b06fa063c96389b88ae302343e585711372063c83b4571812202342878571140a15cc907417582ea05cc38d48eb919205ba393c7810e4d2356045808f011a3f2483681a52015232646a88eb0736232246ac395074e24e244cc2ff0575220e2d6866290bf187c427483790be187c45c482b93d6187c441481f844e0af238dc08b011a0efe415900e82a700840ad882502de04fc1df815311aa20dc187871b07264efa38dc81f1f86226438d4fc38116023c1bc8fdf034640b240fc08b103e40f40d18ff490573f0c80d81a31fa9207e046907a82a70efc0b78153015e07a440f41538cda0c3c09f815310560e549de41538042063c0a9871aa01f403c83848998042054e0a9889891df23bc1a4481f903e063c38dc08b011a1c6c80853bf8cda4ef61a48fcd8d0e23be35487b68e3741cc0d28fce877f02dc1df871a918b15e42ac482581220234963471b80424b2c0b9816f011e023483c90ef06f244520b7c8250e3605bc045808d20f23fbc0d0909c9133022c04693ba82df1c6c045808d02de4eea38dc909277e22644628307027e02dc045808d0cda0edc47793bd06921c6c38e870f0e6e) (ReplayFast.packedGroup 6 0xacc04985f32036175486150c9a4ba1a3a861c18b04fe4074864861b16ee36ec8618e18a19336fc5bd8e1d21870c249929316a03f0b749d6801b0181407666c861b19b9406e0488195051a00b44c7861b0baa261a2f9c2b30baa17ca4edd021208e165482445f385620acc2f990c313b5405e90f851c93b704ec9d6809113b6065a809c2c724d93e0e08f8309264a06b24edc29b051603040f48f830c36276a7c1c06700c2015c491883f13ce278408f81d72672406c7c1901f0b32405c0e183a3019a4a4a4edc92d13b6212c08f81d72026172480e494b800e255430d894a8be70ac42b385f32187009c0ca90a9853222ce16f86468be70ac445985f30c8d428e64d89f51a25420e657861b195517ce16f85f32616019c030800708de227a2f9d3ad012217cc85448b385620acc8ac88b303d24eb404884c5005a0a3485190c3219e4324841944721a151263d792a6a147172464b8d09160232ac1cd81d72145511e1e0868b196522ce0489159275a17ce16f88b3005a0814146863d0be619ec33e846d288e0fb430d8cbea88f325c6848c8319ce0e9c2be91469167018403388b308de0fb444f44c59166186c45b447f898a11fa34fc2c30d3d492e339924a820703e408154458a1e4d223a7c0830e9d0d36067834ca883197c1c54fd78cd63f5a821c03b2085275e22a89d6a87f5104a1f455f8a02157a179c0d105e54e7e171939ea8730e84907479b81ba029a3c9c05b0f35030e0618792a86f0c541c44fc98c4a3f228cac2db23295076053804f283950c6026823aa8571224243850907aa14b2a14c2710c8d50962b58661071d508604280872641507600b804b26ce122aa0dc4df05be03029d8c65b07111a9e3539196a7470c6c1b1531da63a1a1a9c6c65f0c014c3616884c90d2f033434b53078cc20d9a0c8c16500660642981c31507154b560ac92d503114bee06e80a88d2f4c1c34b50f180a204ea839d12d2272185c8784fd789fa14ea04cc0991fae41ca7bec6750cd619c47be52878cfe19f422151c78cfa16b42fd51b7a36e471a93cd1b71f75494665d8e69023e2d628dbd38d287101ae08f9382806300c403545638212158a8d9c1ef059e09128b7c0d72605458e02280f902e204d28b0c5090ad5455633187b122a316d401651098cce494434650df87a64b3a04bc1ff236d01ae061809700d5419e1028298a0c7135c2b28590a00303e41a992fa9fff1bbc37a4fcf809e0292357d41b0d09001e03186af000e3f3c22a906a9f9f018c0308f8a8d771aec37882169f0313fc28d488d8eb21ddc2cf46cd8d9a1ed2355c6ab0d1912163528688836706cc0688426813306940cf8fce800f1abc00380990ae614d488340998d5e001c7c0943108aa114c03290e5285218fc4f685e32301001e357800701323e04446845508a6019c0329429138a18fc9d140998ae614d425d899a800f112405e80b1111a13e424786af1f02001c0b0845508a6043403280570d121ed43bd944121ca12147f19173200a13041e780990b3d3fee03180670aa202f47fd46cd8ef6167a091c1230d993fee9b685909f033fec0308007021a018c8d581811f1e1abca158fbb089a3ebc7f18f81034a1f727fdc061000e057c7c7823f82ba0792062c06320b1026601c808301de06cc04c80c50d761adc367869d0efa08fc0a24ff78d9e051a242c01f001e129c242936d08253f8e058800f28391abe8d586ae9f8f454c22c91648d5f1abc03390ac8d5f1abc44647618cd61d8429b46af9fc606cca10800700c6019c0b280cb0066112405e80b109f2123c833845b20c601ac25686af1f8e1ae404c4fe3a842001c22480bd016213e486f9151091e0594065803300ce015c322863f1ffe116c03586ad0d5e1ae404c8fe320023fdc16284a7261a3fea7ffc16500663ffc884809925224a1a8a8c0bd0162112427c84ad09520594065803300ce015c322863f22aa0b448b0845b22a25094035516185a20594065806700ae458c884930d24f1437e033806521bd45568aa845b22dd02660d280c50131441e25d89aca19b173c84cc65d0a59275e22889d6a0870a9c04d4ffd8eb2147a7dac28123193e6635386888f3b019c031865d0cae154a261c75f0e2e0cba216c1d70b3d001e446842d286e001c261879c9f2f131c02b81c10a6a1f54000c0cd058a1df421386ad000201aa261c449017a02c427c806500c6018402b801b001e130c22a944120964434872906b094e12b406682c5038245cc80293b1006209dc356833300d6057409944c3889202f405884f900ce019403180570036003c821910720ca437ca1f80cd03820b1425384ad22c23ff404484c3276200c493986ad054e01ac866815d23651e7684c8007a86e10b422480bd016213e4033806500c6018402b8f991f663e2c7cb84c703823eec22685df1f5e129c2568fb51f021e740638006a88719742e954378c8a2232a18d38d28552236a15938d111950ae0338061238e3eea9c6c45308aa45da93bc1f30d893f561659276911b019ca1c47bf8f7e4a9a301c065286117967ea92a0885b2234301842d08a611542f294291389179603285e521c910b62168603139a01849c689c50c123eea9c6c0bd2856164c8b645e5939a17942f186830f564e344e8442d911a0184a21842d1f5e11347dd442d8c0627344bf80612886))) (q (q (ReplayFast.packedGroup 6 0x1cac3e5929d1e01511e048901d2156512c44fc1f90ba1183e21185e680d717cc416856b0a2e197432c84fb027a01ac307889ea49f169c31586188c1f120c048860f0cab42aca23944a8c1f120430d860f249e19545cc943d1eb91956927944f03fe09fc2be945728b2047c2fe8654a8b324f49c1839b1bc5515e338862925761a3430087c5083a1d8c29b544f9eee50f45d4524f9e662e14798811f0cce493a307ce451c462d1471b8e471b1e19ac08f857d061248ac3ab91990d42183c346465597522cc41cd8654a71307e42e9489f89064e24855889f288f07e42e984a7095651629c4c61b1a12430c64b8cab251f2c04673857d0736075c9c44675823e48aa32acb3117460c2496885a70cea19524fec3ed23a501ae2f9882d03fe15ac330865909f604f413f928f00d627f4a238b891b963c9ca27839b0e461cd49035447a8ae0e6c968872b0f964a74a235457966a50f46f449fd9766047c4fe544f9b963ce41cd92d0a8970a6405d802c80d7364c71d8b491c4e3944035857d023e19c41c983a70a3a34cc3ab836b23d204fc29c5447973a3d9ca1ec11f1279509e2e48520a51f326c5828cfd251e32ba952c3ff0ba54a3e6898ceb0afa0e6c0eb9387267920b62b585170cc2197432c84fb027a0e2c416928e93fb3ce47bf893d8cd6493a416c28d051620b2279c4f3080212da035cb491c4e01ac728482d89020244241882d127a4a924d5d43d232524f61c9806100ce001c4d5861b13fa509c49e84f128ae11c2a13c61b000e019c0309427288e407c4a3544780ce0194a2386670c021a1c3d687ab0eb2466428e868f253a047c3158b86a88f26b40358850a84f26344cf806b284d27f6033806112be407c4f349ab939227f44c7884b00d626aa99ecd13253a33aa98ec7c70d1d4a4e0eb8798a51f15ac146828b0a2e0244241882d0902227c00780c0a1571034853c2370ba5227e048802d00c2019c262889f203f13c41ff8470930f4794195482d816202844c347258f161e222f9c18b090209fc04884790be620b47c192ff214e07fc80f90ab263a4a4c3928b2f17424a3c5a152939b723c1470b928fa6420e6c391928f0e6a082c1e182e9057d1c9608f8725023e376c6ee921d0f5a1c3c3c3832b23fa19441828d1d0c320dac33e9292a15709fc8558ca919fa325413f8d0119fe0e6c333837f0e561f2c347862b19f616b42e784a728b142ae861931d0c36375477e90ab17314c767808b9d1bb242ae08f87249f07120424180911f0642ac003894709e24cf2855c28d032a42ac016840d096d3e0e14681950902120c048898d1f054976105832ea28b199c98850cf8c123d62416c5f3105940de2ef9108905b40dca25882ca083199c81fc62b0b4e4c7430c503b8e46463281bc727219e41840488481214e407c41684a709c6062c13f84f10c7e19140f482bf041640dc80e9447207e186c6dd8b771e1a40ec785503f9b7e2dec78a8f172077075c1cd93a6a06f40dc81d861b20824974598903f1751410608f91451b1e0c241c08203065940eea2d9041228a40ec1f68e42a083497459a8bb3207f0e6c947503b823e451481d9041207e1a2c7285037a10640dc30d8c97160234240eb839b0b3e0dfc9468774a06f341465f90370c163442392c3090e4a0e02393c82d0e4e512e322944e913f001c44f50ab851a065480d802d01d208dc15f497d84561752393c28d032a20b42408483012242ac393897ca15720b4a2590aaa8b72d748a28dfca897138c0c58481012213d480d9427228a512a855c28d032a20b42408483012213144bed01b12fa00b281bcb05195e341465f81d707da42aa416c82d206d5166a2c864727521742a2cc64105be1cfc15f545384561742a28c32f2536047c59a544f84560afa854c1d114e540de17f82bf03f242a2819d0332032165481b482d896e12042418091032a0a34416945728b2514a416c28d032a12dc1f3818b09060244a2883ff081a00b4003889f105a513c4875451896e1204241809128a20a340ca84b707ce062c2418091080200b4a2584c5289e509a261c4c30a455166206802d000e24f2a2bc09107fe100401687278e4e263aa2ac06300c2060441789daa8a70244a28c417001e015417e901aa89f047ca2691f50a4551360eb81a8a897248c30d892ca88f38649d6c61b1c394dee0eb90bca28b047c8a253259cee4c2e30d8e7aa4bb2d1430d8b489413076c504514583ae167c9bd81a885b701f40c041ff83fe0b6c14c5105823e075c81050cf8026065a853c0b30532009c0cb506181f604ea7c1d01b130f00b441cc83912fb03a411482be907312dc02a82fd85fa0afa393c61b130d17ce2b3818b0902120c13f809108f20a6c04982b3056212ac25480a30142407c2f9925d20364bfc86785d30b42197c32b85ad20ce0b0416f82db06d61c9c7c18839261625f46dc8eff1e0a355470b81e90c560e9c8539145220a45340e380d3097a49ca41ccb2f10722e845cd8b190c560e9c8a29061220a453425e81c124d94c2e99386e30dba1e04946861926424a4e6eb862b1bb93e0e7c18f008e4f325467e8cfb1a02320431592970e4e1862867d0c321a23e0c86793270dba186c94693211ba949764e4861b0baa26fa868cefd0c363c02867c61b17313e0e5ce8f831bb1430e67c861b19f9406e14580c08be7) (ReplayFast.packedGroup 6 0x86c016406b80d61c9c13f87d30fa224544c088f51062508499193188fa3021404187d5107a1f4447d47d58faa214c42c88230cce4c44a1047d5810a020c993811f0dba4a34a10890b11da241c333948e8fa702144618897113a1f4c1cd932d0db91f4e40b88ad263222723e8d327264650823ced44f24f91e561f185ce8e4f1c9c3ca84cd0952518a3cac72728e61e7424680a10f291e76393871305160244a3980c08e4f0a34035808501060244241882d032a1f5c39382b30956028c2e9802d0f3a1f443e987cf0faa047c0d691f524551c9e393882c8faf20b40ca848109060a3403580910fae00b480d80a310711c9e3938f828faf1f5c30d87d8a96b129c26685270a16142424654b3a322149aa50c94b00d5512e950832b060e347a841c1d7039e2ae24a5c94b0a96420ca25850b091a13b4a5084b70562191aa50c94b289642cc0488713232207e42558728a897252c2a594a12166024429383d50956512c0fc8728956b51f4343454b92962ad42a55235a46a1a2255ac28d01221c4c85991912951152e146809112961c4c859919112960a2c14694b321662ad42a5545f824e4afa55ac713012211e4293852907aa123401680b5024e2ad40f4861b28be3d7c5cc8f231e7a38dc55c8585039e42d2a2fd4b528be52f40ed81d7143152f685a85792971517ea2f90a9a1522d12a5acb8f1e3a3d2c71681d70afa42d2a36c1d72169152e4a590b329660a3438980910a4e14a42a583d503ce4f7e093802ca167005c20580a31d0f123427684b6956b4734191946f077a0e2a2a5c713239a024423c871f0a4e14a4253840b07aa123401680b5064603e4093807f0716152c1c994b5156a3a1c8598f5b1d223da4793860b28d942ce85981db276f075c50e50b3a76e3e3c85990ad08a639ea743cb491c7629dc71381d1276d2ad67438e311e7e2ad47a3860b27bd52d65d88e4f1ea63dfc7b381d70af242d28ebc59923ae1a0aa59c28d12961c4c04894b3232252d2a57c091295e149aa5ac94b051a52d2a5dc57d1e3952e679993b71e9552de0e794a4a96b149ca598713012252be1ea94af005952ce0098198a963199c987494b8a1215ac4a594af81f614a24a5c5090ad6252c0cb54ad83ae52ae1ca879892971204241809101d2142438f894b29531024293495b800e256a487c007121d529e0eb94a587421e624aac00712a91956086944c81d306541468509203600b4050840b096e14b40748654a947063c99054a1804e00a414c80bf09194d2e3b4934a9b9b373478a542787260d1a389c01f0e254b561c98690a557144401646eb8dd61a1a8f9c11925553d3630d8f0c9b9b186c785476f8c363dda3b6c61b1e911ca617f82be8e4b19cc1d0868e8e2702f4246420787c61232035c06b25aa081c3b746af8b4e19a4357420384064b42103c27f08f2081c7a6861b0e261c946dd8f0d16ee063c99087290eda4d0477e4725840e3d3423c827f0c361c4c84181ff239a13fc6e68ba916620c2439285ff17451c962d3866f0e49373623c827f0c36047c8f984791bca52146ea4713a10607fc8e6827f08f23bdc5c78dcd1e96047c95087130f0217fc9278f449e9b081c13f84791e9a509c6df8f1716f6063c99087290eda4d047805427840e3d3484181ff239a09fca138ba517622ecc59a94a10c0e17fc5d554a1969251461cd92a723da4b42a13c479023e47cc27f91cd1bd637a46f094270f5a4a9c30385ff1bcd509e3878759284e51428f9c18f24fa47cc9904f4da10607fc8e68dcf17263be47a38f55023e3d4c85186070bfe3d32851d2a1246a4a9a841c4d905be52823b7d2d500d61dbc103c207053202fc80ec48d113f0f8c1ea85ce840f081c44f476f84fe11e480e90830c36325c6788b011a12063c93e876f0e560dfc1cd8caaa107326c6798b052946063c3b7872b2146420aa51cc9b19e62c140c7927ca9430a64015848ca93f199c989d31328f55226289802ca63b197432b85488f1b0e8c379478b8cde18ac927878b0f020e4c98e478b89fe169c337924f0f121e343c5876d060a522493e549d87fe4f32a4dc3e70b9d52660808198a92f0e8464354958d0e405e3d6870f0eb2405aa49c3e70ba547c68c491f12455524627186cca91f4c6ca2647118e2247f2a46c393240d522e0c5944ca913062c1c5548783ae06baa42d21328f5520e30d8d089dd715e42be8eeaa903047c08c8a20a8ff442c887868b22054b56a3992d4a8fb1d043d6547b89fe4f1aa3cc51b0a6e112c2cb537b8af218ac9bd5477805a0c8ca3ac5130cc551ce26c84ed24f30bfc32351b7a36e49e2a38c75f0e760f0aa37c51302a24d8aa36c5850f7d51ae08f8119141d51a62bc87bea5ab0bfc96a5465a8ca3d9a96ac06b25aa0acca31c48d07aa007c145809128c60302a33c61b168951962bc8f52a8c713d425b52d580d6123400f828b01224b5415f54618c3634baa2fc61b1c5a4edc711545d81aa1af2a2dc3cb25621a12a1ec4fd2879516630d8e18a8af186c71b544f8ece4c9aa23c61b19f14b5605080c0927b13f449e5247a5aa061a32ac051057d17ce9908203253501ae2f9856b027a197428b882d00d61952392c725249d19562418091288e513c32a861b28ae3c2c7868efd1b763864335857d0736491aa2bc61b1ddd513e13f8dbf1e2e3bc470e839b25a2)) (q (ReplayFast.packedGroup 6 0x5462a87d50f1749548608c8a10aa3f1c941a4832b07864a740ed95138c6218bc07781b2aa07540c15795132a3b54645d2551b84221f5e3eb9192aa33188c5765517860e4a7c34355158c3e3022a89d503055e544630d950f8c3e2ba2a86c0db0c8d540e1578d052a065254a85cf730c4631c2a84c093035d540e15795032a0f186ca82c61f18cd540e1579501a92a3412a7fc61f18b13416a7e8bcb9796188c682488d911a513c6574f1f86063c7a99ed33d1965290e0eb81cf148549969328bcea9fb186c30f8bc699bb2efc30f8cdca9f72dec30f8ae0a9cf539c15794fb1882189475854fba9ce0abc30f861d184953e602680aaa9ef0ba432354e7855e539ca6d82af29ce187ca7ac61d15bd53ce1838328a9cf0abca738af7292a535a9f1c3e127c5539e15794e7292a53c630e861f186553bea1a94ed8bfe53ae12f8646a9d3082ca1a54e7855e539630f861d17791bc63788212a9c7186c30f8c3c96e318745b854e189b20302a6fd4d51db1537633e93a29db33b64311862118613b6663286251db1536e57694d98c4a2dbaa6bcc710c4a3b92a6ac61d0c36187c61654d39eb6188c62e4af7979618946684751809a029a251c30709450abe3a882af15ee337478b8f1516f6387433386870f6e0f1c7804af780d61d441578af69c0718747014af79216533a1e3c7170e76075c1e383cb060a0ba457b8328a99f1874a6754d1899649caa67c61b1d59533617482b6911b223468854c18c3a2cea9ebc60727ad525608f9472a7634f2c9d8547391d652529d8c549077a4ec23a8c2af0ea2242e17f890aa67b18ac656471187421c4290fc62b0e490f1e373873b03ae0e3c1c4818b07264c5c1e3809305d20aea3a8c06b0ea245ee4c791799eb61884768498f8c3a186c7664751855e01ac4c787512037525c7b947518ea23acea398ba48ea31d4472ad4c11c851d463a8932c931f01ac4c78cc58c3a186c76d498f855e01ac96d8c87131e1d463a882e915ee12924c7c1d7198a062c4c74cc5871a0e3c1c9831b0f32186c6414c878c3a186c7044af784160ada4fbc61d15ed07f61f18963090e00540fe80b5014e0af24c7c9f70cce263a4fbc61d19a9263e3e3901a92c70f8c2db488d99fa2c146579293190d212e01483e30f1f49749b942af80d60a3490f82af04fe532475e878f1c3a3c547588b7b1e02263c78781d724ba39b427386cd247d1e3e3c7861d1d651e3e30e84791d6a3abc4b1924f24ba1e2472a87af247d1d6e30e8cc4855f487c146806b0eb61e3c1578ee51762047c7b389f72992393c92e81d71d4a0fac273888d0a451d4608f88eb19a5129608f88eb15690abe035921f0eb61e3c146847929923af41578b4910962ecc5b78b9d1756199c34387ad0f6e1c3c3a887590e7649745ae84a50c12139c17486450c8245ec8bc868b0785497604893c50b9e17541f18237005912965ce8b5d07d6139c252851b0126194c15f84a384160ca2157c28d29923af492e933d055e174432e84a30ad54cf692e94c91d7a4cf4251c18b023e533472886670945533608f94cd0cce047c251c6870f5a1b7c3ac81ad0946148aa66cf691ef619a4a47533d8ad60f8424384cd26231364323525d823e3b9c7068ed10cce075c99c948f0b32062c2be813d1d7d1e3e6888d130cce33f46688b05195e075c3c7818b0f8d3b0613e88a3a2de0afa3e3c1d70d0e1eb43da86df0ef64c5c250859e8f1f344c988813d072633ac99e857d270d1d6e90f806b1146187414694c91d7a09fc23c875b05fe1f1a3adce0f16e23ba47698ee1023e493c3c4878f0eb61b9c915944d1d8241060c5813c9d7b16b42e885cf046e0f548dd84868f8f1f1c5b9904116d91f1e08f87c71d9e382c77181d70cce4ce42cc948f0afa062c09e8ebc8f8f047c33494cd0c56493c3c4878f0f02479437387c70d1e0e4c988818b264e024c92e82bea99b047c76a8e11291e1a1c0c587ad027a1d649158ec2a997227c2434cd383ae1baa451d21f00d60a3413f94c90c3a024423c8cd51146334c8208ccf0b5a173c9e29372a993145c0ca856aa98f0c1c7fa54c5899a121aa61c093057d5096666861d1a09487e03594c3284a01aca5e94c48a43487c29054c5a84a01ac1f7d4c50c3a3dcc1f78ba4a98b3b6c5b583ef823e0fbaa61d4c30c36188475854c39d5a187478454c18c423832a5fc1d7242b15f490a54bd8c3651cc08f83ef292f188477243ef91d61a1c3d6870f243e0fbaa39c62116dd518e33d85faa8ab0c6c9cc542580d65092a27d4971a2550968fa932d9a0a1884668532387b6135424353118ad619841c548c3899a230a1f7c7590a3a146c08f92db174a0fbc5b752db8c3618745b551f58c3a406e30d8ccc9f07136431e4981817e0ef2485c22b056d23d615a85d48fb3066496d406b80d61f641c6838f063620b43d483bd05f2191a3ecc7d911ea066247dc61b1eb923d601494730919230e26c9278902f06641c747d980d602442418481284a06543ec883900c2019c80f8817115b001c4a34817905a02442418481284a065441c800f20c2205a41cc6c10fa6088c15b47d980d650943ec800f20c222642548817131920b625486450575205e8d594548fb302440358481284a065424187268faf0c1c94f47d581264c5a3e9c6c1005a1f4605182ba8e4f1b0415b82bb0146) (q (ReplayFast.packedGroup 6 0x1c9a4f3c31b076a0e22393c09112461c9a41fc48109065324048921913ce186c048883f0e4d486630d8091137e1c9a4f3d4c9078e1edc30d921d13ce1c9a262c4810a12024426286c1057612ac29341fd998a47d403581fd190e01aca98861b25b648644c753b1821a4db290cc1d7242e352630e8d48a42f142490b871083fb07f4643514d821a06a20fed53103fa263a89fd41d057907f630d81fca07f19f48aa41fd8a1215ac0c594c925b60c6c284809103ae07f433e94550cc6121c2da80bd016a00b4a0e878b057e0ba41e587350dbe48620fec31b207e0e241e381fd07261f2c9ea929d0c3a3aea81fc47904fe1874333903f1dad3d360eb93bc8f17142402a82af80a214b2035c78b1e9a3c543c58f4d055e547c035901d27623c3c334889f091a136405f8ef9239a11e470e8f011e2e15e4aa08d5b077a0e843df913f0bb64532aa0c31b261e54fe2bc876b0f8a4d049a7d23903164d3a035c78b1e9a3c240358623188101ae035951f855e1e2c7a68eb109160f541f186210b9e3c229c4d38905251a9635286849e9b0abca8f8f4d203b133480e4f4d855e547ca9d93b11e9954f630f8c42a76347342d694ef0b9e13641fc848c9e9b3d343c582af239a11e4035889f091a02fc30f8c3b187e30e42bc8d0b0f861da43c39189278e493c61b84fb04fe4ec27a6c78b00d63d32a9dc89f091554e61de8388aa3f186ca8f552ba3b24a9aa8fc78b299e187c0358c3ca5334a64606549fa92a2e92425c1190a391e2e425878b055e11e4a4f8bb2a71316c49c4549f973a2e4ca4f8bb0a90b186c5d3484b8f160abc23c884b290a547c572949f0c3e2b9a572c61f15c953761c9938ea90b187c57853a7838a4e9a685c62b0cde1a32425cd0b055e1c4c035848b0056212a989c3070df648ca85dc25729b9342e68582af08f254e485d9507293e186ca7f50bd8c3e315285dc61b0c3e3142685c2af1a1601ac23c8cc5131e199c989861b0c3a3b1a685c06b2a611e3e08c94728f170abc3c5878f113e122c24684ed09b24734a7780b508f207a4a958d0b023e52547a994851ecd342e6798caf19fa342c0eb8579215e42ec2ed90bcaa57344ca4a8f7e8f1f1e2c157878f2a562f2aa97c1d70e2154ae08f8479297a54bc3118c53290a3172a5ecf75265b188c639478f855e1c4c035848b005600a41f1878f08f20abc3c5806b2a564cb408f94bd2a5f3d1ca428f5aaa573dd43108ee6a6f70a4c1c4478baa5e01ac15791cd0f1654ec44f848d016a13b426c94ef03d254ac30f8c6d18be31549bd8c0eaa771e2ca97806b2a0d54e630d95378c3e31a2a9ad46f2a651e2ea4a878aaa670c6c40b552f855e1e2c24583d507c654baa98c61b0c3a3b72a97c5cf07df186c1f75265822e29323ecc1990fb11e2e157878b00d6473430f94fd179e2ee45e1889f091a02d427684d929de49945e281e903ae15e485e478ba39a11e4244848b017e133426c8029033218748fa8cd5199253bc667878b04fe1f663ec838caa2b138c32348e791ce148aa73c57d0d19538e211860929c61a1a261c20b07ce130aa71c7b30e92179a42ec61b2a291b0e18386770d410abe15786c310ba53ea307c5a70c56183a42ec6c3055e21744edce1d1107187c600485da9ce21743618091055e53244ed947929c6220c30f8f1491070abca7380912992276ca7186670c3e3c040eb94a50d0e356c3da831b0ef6220c2cc857d1de14d0e2ea85d1081a4d0aa71cc431876199c0eb8687294a1ed45ec877b063616642be8883186d51e678b8f4d8c3e311242ec2af0d86204640894e30c463c22408cc3d0c3631023b2cf4d1e2d1b0e157885d10221b0a3aec77b0eca1d743389478aa072b7430f8b5c902354bc15794e72a060244a6489db10ba54c44088bb12a3f187c57748118cce1a1c3db873b0f6a1dec3d591e90f5a1d6438794730232204430f8b9d16ba2874a3c8b89288a2c7c1d094f305520f0a408c6670d0e1edc39d87b50ef61eac8f4871923321eb43ac870f28e60464576881115ce2b74503947915c6511456b83070742547ca52547989fa15f4a3c553195e2187c5d9552f90ba0abca96cad50c3e2c12a95c61f18e954a630f8bccaa4f0c6c97cc67d06cd217642e92f92a4e187c7275527855e303a97cd2f9055e2174a8195232a4e317c30f8f66aa4f047c15794e7012253244ed81d70e22549c0eb861f242a361479b831b1105549e0eb811f17c60c6c4419215189d548e63a861f1efd4be6157885d179a187c688485da92a0abc42e88b693b70ffc27884b70b9e1a8c32f901f00ce4be245bcbb90c3e32ba42ed49510b92236351847690bb540ca7394c9055e024442e861f19fa344c44688b703ae0c6c4ed952309e24be2a91d52319f9276e18d89daaa4732fc685841b247e1ed43bd85990afa33aca24c50f2795220e28793cb0cfe220c20d49db8b5a50d433e91cf0ace198a42ed50329ce5324157809110ba2f3c5e281d7294a2ed418d952325f2276c1059449286a143ca92c41b2795548e27184a709e2167c5dd85cf0ef216b43d7923f1791276e18d82af178a2174a7394c901224be44ed81e7288a51265dd86f9178215f42cc916722ea1de4228944893b70c6c84290b521e2473c2be89db0ace2f0408b934914454be61ff84b70b9e175432e8657009a4be2a8cd50f0c36) (ReplayFast.packedGroup 6 0x23c1c6521986420c8c01652178cda19ac6954e879d0e12d2908c2d5052545e6204915587aa121a859c3210b62198a80ed01d0c3a187c61a501d98e618947734f61a9e2535a3d2c57d0f4a508a794c67d04ae16b42fe4ee998a6189476448c389f6194c4614ed9a8061a3a769c5852845383e30f861d1855335630085fd19a3137421f4bcb821a3fd24c3c403279923d613185fe9187488429648998e6a0f2a41cc6a308e1205e016832122a91f1e08a832e891315f492241ed87aa122a074d235065d01ae03581ed01d2230c244454b9af218846a541ed81d201ac24580c9113e3b62035c06b01d2152c0f680c901d252f4a8594d30cce4a6434387b50ef61f1c3118c530f1a2bb23e3cf47174a1e362bc878183ae1662389cf2f0c4631320f6c0e900d610243c090b30a4e1c4c0488817051a4642074c0e9019207b46888cfd019201ac5828caf19a214242b5818b1a26199c3e341ed819201ac07485090ad6062ca6481ed203614242b58eb322f239540c593b1289a523c4c386e083db02440f683d50806103c2438955005a02d4a0e8cd503da100c4aa83d50122103c01685b10a120c84331866529ae12ac3c68e0d0c4a30323c6d4db0f8e1e3477344ab9da2189462e41ed8122227c24380bd11ea1e2c2ea41c78812173a074c899019201ac284856b0e3e25542408483091e53240488839038e07b425580e9179614242b5818b1c1e542c94c951d0f1b199c0eb86870f5a1edc36f873b262e0f2c15588850f1903a636080e90575383e7288f7f1eea2ecc753860b0d121eb436f93b1289907b66a3806a838f142438f89551c763da47b38cfd1eb62e74748860b0a4e199c34287ab0e3246643d6877f13961204241850901220f9c20584ab005a07b41908e0f1ec221c46b98307242e1c94a1c91d5038e074c26582d10d89383e2d185cb0c46082c7078c5c9073142438f8955081220e49e6852d096e012c05280b301b618f43234ebd8c463032707c0e9057923d601685b10b9d0f1e2bc94ba835b0e8494e40c981920f1c0d6848b113e33121e3c0c900d60f1c2a5c54b102e23d21e3c1ad078e54a244cd4b500d521c633e85b50cc50f1e30d80c9035a01ac1e3854b102e2264296810d10e2242c7bb8f5d1c8a2e9ca978d7a96e316142bc8f28878f01ac0d680c90f0254120d6c0c9078e06b4a9d91f48fb3076c45043c781922dc4013802b091a02fc1e3828d0fb1353630f8bce96e301ac06483c70a96024438990b3232223d644c852690e30c6ca9980fb071d20b61c7838b05ba0a4a1e3c06b035a03243c094fc835b032441681ad078d20f62738596878f530424580290056122426c84cd0e2647341e384790c3a4b6c5b994ef24ba2db45a78871247d20b630d882c902f19842868816905b06b4064882d00d62d144148b70905b03240d6806b0e26024423c883d1a9a42cc2a5882d1c1e23d45c78579243a1eac3d791992a7e50e418d8b1a91eb102425b88f5056e088ca594e0f92162ea26a6c06b0f02544241ec06b173220f45b8c7812942242a4a5c31b27a906b630d80c900d606b424583d507c2149a2abc1d728b50f1e245802b091202fc14980290fb106b68e6806b08f2252c2a5882d12162dc444c8557243a1eb43db8769035a0f1c27d93c71c59155e3338f3d24661da40d684fb0a0e155c2c28f22913312ac44c41ad8e1e1b7c25b852d0126043419581ad060a062c1c74b719ebe391c0eb83c729721edc8c995351af9252e03587812a6e199c30f885d18a231640eb857911434aa434347818812407444f84b7091a02fc05a9389014a004c3ec46e3a9e62c820fec10d23f9032603585090ad6062ca6481fd01923af4a788b711da61b8c30e8e0e8dc7252c23c88a10dc61b743c091990c3a3ba4770862b249e1c949d5827f29ba3532769c61d1da53af60358ebd03f944fe2d8821f0ba120e60748838930f19344c340c983fa01ac0648ebd8812351e284852698f71a1c105947c819307f406494c908f2187430f8b3b15be252c5b68c7b16e61a1c438c62b0f5a1eac3c39199249e4eac392827f07264e3c58840c983fa21c40644cd584460a3415e487180d614242b5861d0c3e21c44888bff0a4e103c1ea94af090e088c14680b5227d21c630f861d00d614242b5818b19aa21c4615878d1869335630e806b2992142423c894b18f6335476a8ecf1a8e1a1430485270806396a6a3c62b0c3a1eb43d587872332493c39293ab04fe53746a34cd5929631ec284856b03164c6c4504c7b8cce19a477140c980d614242b5932303fa062c064494ba86a088c75e48a1a89a0434296942b081e0f548dd84c58b62088c2e840c98c3a187c6508ccb19aa199c0eb88a1294a31ec26286870cce075c3d687ab0f6a1b7c8cc877b262e5134a11868f0b3e00e406444c58c5218ac8e38cce83fb186c0fe84c52a0920fe2d394e28fa719ec331472786e242ea262c1fd00d61314393951110ba123c284856b0316186c30f887d18d231643c6c1d70cce1a1c3d687b50f6e1b7c3bd873b289a4c5c2cc859f240e046c064c4bd0b0603243c6472783fa5352262d4fd03fb13140fe8481090601ac284856b031653244a587270c363912393c8fb290a024430d81d713c21b043e982bb0642024c1c4931707261b9490844c583fa1204241806b2992252c262883f0c36))))) (q (q (q (ReplayFast.packedGroup 6 0x58b60a8854f2b9a1532b15c15106cd58a68be916708aa3ee2b13c36504c20daaad9d19d2b6558961ab8662ac2309acb08562382960d9ab10c14f269219849b0561f84c60d9ab0ec2fb0c76191ab0dc40d28f9586633e825719a9585e2d783fb0b9d58562ea85d10b5e104ab09c40f28f95806aed9600ac230d8412f85d12c1f197c32b8364abeb57dcafa560d86ce0d94b05c253077558262fa8662949f0e6c52756078cfe053c2a75605a86a16b412b9603046249d2b01c67d0c0157260ff85fd1e4318ec14c4b7196e23c847a0558fab92394a9d4d3a9053202cc05f82df09f2191a1f2c51107c9547633f951c9efb3df4ac742f9857a0afc17c8298a00f0c4c9cc4f89850227d27c2d0071f1a3e247c25601981a57fe30e8bfeabfb343c3048cc2abf70a741e155f987f64fa2afbc6250c3e36caafacbf70c3a2faaaf9c29d25a1576e312861f1c1951d633d9474a6230234047838ea2b7456c89d50eba1de43f414f8feea18b56bc32350bf8122576a7f2c4ed26213f6e7ed90eb1fca0a8c8624fdf9b7a18ac6df4fdb9fb60a741538fde9fb73f6c14f90beabe30e841cd8bd0abdf0e6c1be55eda33a4f4aaf5cf81194d57a6963856d22bf13442c9515ba2b61a2c8af4c8b872a322aaf3c5ff2b121be29e9c50f27a54d2eac4934aa5934b242b655e585aa0a42af1c0550b9d57860fc8296abbf0c5419b55dd82024b2aaedc3d500594d1e3339346a013575c81090091f0d57660778146abaf575c7c58165209d575e0af81611f1d575616e8298aba705541b355d180c600b26c0c691241e3602ae7c2e50c79573626d8440ab9742dc7dd910d20d6002487255b5ab6a31d29adc67326b557266f683951b11571e1cd83c4ab8b0c4c9e955c3890612ba3d1c7a306c14bae85a91470782442a7d9c44d1f651dc697587710c8d5706a6d856eab7f196c9fc921891df199c477921c84070a0410155ad8cfa46743314d259a4a56b29c0d3810a4556f61cd8d16ab770e6c69155b986ce041433155b781660eeaadacf7f050237b27cec45108ba3e72ad9c67f28e956c618b83190059467618e919c8f4341e4ace90ef0f424452ad7c0b3016a18f28cec31f005943fe333919ca1af43ec8a4837920fd1aae33386aa80030174000464b8c96146a84fd0d71f4643fc82d8009213d56b66ca83a71a69565e273859e9e4315f47904eeb9dd6565aad5d3c906760c5c016533da67a32baad4c54503013c6e28d8f8109fa3c6a4ddc9d1137615d44d755a787ea019c22393c52b4b19fc289831f0cc53d3e28085852451346e347868d0e4a0e6c68e85791a351a4e34993ab1e9e15e47b152418cfe4902ad1cdc125363382ad0c14f06c100c67d080311fdd567e33083629b0319bc6c0559da22a566e87e83c1213956661cd837a94d70e5453555979dda161477a4d8d9b1a0e9c6944d2587420e6c692471d8e3a1f1207ec0fd01fe198aacac31f06c5080e94d839b0405564e18483071a3956464f592a6ab1f19a479a54038d0a4a9ca01558d8c3a2a42ac5c00f003e0184033841908e5562633d85fcab0f10bc23a5585a596153aac1cd3314ee050c713558181660ef2abfc20b04e555f61e98442aaf709ec9d28274a81b19c4a0655798cfa17f2abbd561066955d61d083c2868b1b141a246e98ce2161428086e90d1955ce3058c9eaae319742858cd4aadf19ec33191518b664542962c3fd258916f633685bca9ab16d4a6a556d90e200b2a06d1e9233214042c285390d2204fca06556b8b0a4d3aab4c3f70a59559e9518538aacb13fc9a7c7ad0f561da48cc934f0ab1558e06986bca9634a74a5887c4a0e341c43d55561843a08b4016555f8cfa095c2d984310c014cb630d932caabb0ef417282e10bfd534e33f94d2aab714449cc55598c3e390aaabcc3d0c3e3c22aaac09704ed554e633861f1ee5554603e8472aa9f188c30d8c70a507035494145bd860e1a843c885bd0f560ca42e38682a62719b4989554d8c46186c629554b860613dc3235549a3d21eaaa7fd4ff1eb5551e183811906555516a9b8f74aa8715cc9c3d3870d215506191882ca40750e490194f2a7734ee4416553d87da3e02461c8c30df54e469c8832aaa771c3c36a55358aea1662a99d2ed088d455e2a6854f09b616427fcc3eb22b2455c24a8ff8869b14d41a65531816a164a8ced19d0d0d4c563359314aa53108c8b4551f845e174aa8ec5110cc5542e30f8f00aa0b062c981476b8af2199c987876b0f8a231491c818b07264c0a65fcbbb0c3e32faa7ec1db0b31477e280857523bd53c69e285ce93df0e3c4f7838aa9cb19bc73c54dd87ce1752a6dc4d7090d535e21b8474a9ab094430054d386e24902a60c67d086e1802a5ec1db079552d633694b4a97752ec312861d17c152ee6a594b98c3e2f5aa5ad24d1f0147668ec8686a96752cc312861d188152ce758861f18492bdea728af6a94304645465485802a00ac2095397809209da707c5ad272d231627f88c48957383c255547d84621752a2dc3f90ba550ae33686691ab15076183866d068d500e3348d0ea78f54f478a47ef800e1fba9c7c06100c6061a2cad177216e16548be5389a4320e229a5c43f0bfd4c6e333866d0cd2360a94cd2b50aea4d2a92ed25d19ee15d4676525d8afa15e4671523f886217fa91ac38b071a023c90c5221811a) (ReplayFast.packedGroup 6 0x241ab80bd0a62164c50080191266019c032806322ce438c834887b0f921dec3c088508d43002449983571176019403089ad0cfe2394500940527fa480a1abc0090ae6441c00480190a621a82004c357001215cc00c84bb122e15f449b4357801215cc00c86650cae19641ab86870f5a1c3c3ac87cf0fb227143fd8575125a53cc4a0820b12f63e041f385c90ba6267a3fdc7cf001200641ab89a70ff61f64332806300c226fc46948aba3a622ac2cf49c58ae612ea3fdc7fb0af2202a4d3c0090f9e1f64332801906ae1a1c3db873b00ca01840ae81db07960ba41ba9413021a55fc55a47d98cfe1ffa3e7c7cf0032076c0eb87dd003200241ab86650f9e075c3ec83071fea04349c947d9803215cc3ec857d10ad1f663ec892d80ce018c2a888d08f9f1f3c00447d98cfe20ca3e7c66500321a1c3db873b07961ed43bd859f01aa015c1e282c7038612f432c85730f5a1b7c3e78569000e1f623e7d3190f9d0d5e004835711811f663ec848f0d791f6605e801f090d0d5e2b9801900ce018c2be8551114d00263ec8665017a1a1c3d59199134e14c44e2867d0b2624b419f86650d0e1edc39d806500c601845e583c507860714174909f06ae43747d4800920bd2f2e032806307260dc41b049d18f6e1cec3da877b03ba16744e6c0d50795272607785050a71271600c86650d0e1ed43bd89c50f02272440a4243848617a24e4c0190cca27143ec86870f6a1dec3c0806300c246ac40d8181060e2f2a4e2c7d90cca018c030889b118e26fe18391ab24763fd24d3c66500321a1c3d59199137e19ec4d3892d925224dc685892c934f269c00c86650d0e1ed43bd87ab23321e0440d943910ad26fe33286870f6a1dec48b87811065269e05e867f1392164c4d347d98032199405e80b100ce019403081eb0fb2271400389d1137e19fc48b85931399278682d90e71f4527463ec89c5016207ac33280190d0e1ed43bd9245000e02f4298859300ce01940308827139b492435582d303b642348578f910dd6132446b8696938b006433287eb0d0e1ed43bd89c48fb319943ec8018939319fc4d749bf8cca006434387b50ef602c40f589bf0fd627163c087dc937f0dd400d800f026643a23ecc9370fb2202a4d3c06700ca438c8b388d7134e19f446892491377019403190e3068641a24d8c3932491266e391898c92d3047c8fe496581ea03bc28e4941800e250438f896512d207f42954969800e2504201896893330c1cb1b498d86120df24bfc40312ca25a6310899e928f20cc08f810d26da25ea48ec4fd0a6d235e2f19036915b49241a19071232d22ae1f3846f89c611ba43dc6650d221a341a185e311ca19f44f647ff803226ec2be857913311c764a0857d12bd1a86500857d1359084631089e082bf071445040c5823e148a00ec5792ac9006610888d7018a266c33f89cd02be2714334806700ca018c0078019003a50cc2a791830cc2143c4bf95d113620dc41b687ff23e622aa108c0c51336019c0328061000e251c3508475042213c413b891d0e3a22ac11783331ff6562a38ec20b018a266c25d857324062742350c06500c209ec108c2ff10f6001c4a3806700c211d4278862512d1057e062899b0cf64fe44c640c580ca0184062815f138a084445586a111ae050c7c587fe8d4319f41b693fa842326340af89c5018a273403380650b5a17fcb01862911ae27441838211068643fa108c91d0e4a1c748ea415f939a057c46b86a120a622ac1838007128e08444df88ad0d5e2722108c9cd0cd61a840af88d720a622ac183806500c24a2c105821104ee0bfc43d5053818a057c46b81430ffe01940308f8b86e609e41178227137e188c43d46a1818a057c46b81430ffe273403280610c0e26fc35088ab045e0dcc13c46a182be235c4e68609128e181c4df88ad0a6219ac18386870f5a1eac3ac964d0b421a82456c4fd0a0225fcb2489b082bf03144e6866b0a6201940318061115a0dc41b680070ffe24744558947232e1eb43db87590e763e2c30389bf2c9a197c32b836b07260f0c1e282e902be31ec13b4f8b915a27341b887ff232e1edc39d87ad0eb21c3c48e836d1156001c4a380b103d60314335853100ca018c0308f8b20a60e4c074832b04160c1413b836b05fe195c43d964d042226fa829c16102be3e4a7c5c06500c21a941e282e902be09dc10580e8915b20ec032806306c20e4c030827b05d214c417f887b115a188c4df48ad923a22b4a38964c90770194031865f0cae0d9a0f2c3090d410316033806320ca03140f2837311560dc446b8307123a057482989cd0cd6018c0308f8b2a2e4efc0f78035073a495c83541e580c61ffc0f2904f123a073c41d565380c2018c0f29009001e006c099505380c6019482946998d3201b2b28c30f072a0d1ab27c0a7057d59364cd85cf07ce100c8e9897ea6d34da43d6564b80ce01942ff56498806351ab23c31306de0cda821c0c7208549a602d9268837706c40dd41e1810a0782ae8c67f2b720d9ca8e95d0ac8b011c90d489985560ab444c564385fe089c13e5641808a01fab1fc5cf227e4f12b1ec11f254158ee0298412a6534ca43425639861258de08a8ff4a7234e44ae3500d8b5a4032b1ac07d029e0612b19c579241d58c60458091096950fe04680910add3ecea1f8faf1f663eeab17c1512865)) (q (ReplayFast.packedGroup 6 0x5342456c57d115722ac0ed81d7142922ae53881d1167d226e44d8e3f14f607445a6489b91362e840e78ac09137076c0eb8a2090f7132c25f85968697016c02e834a902b4fac13947db8d9e1a7428195d88eab03e40ab4745829e061a25cc12f0679057e619815f184e19ac3a28bbd0972304c3058609185a30bc9e685ad286a082ca8b8bd72c32585cb0244b9985612e43aa87db1866057c6138a2d17fe465c3db873b0f6a1b5c3d687590e8a2ef422481db27ea48341e58c25058e2054296810d02da00d4419c0cd0f7201b240ac75509721f6c32e85cf0b8a30b23edcc3302be309c5168745177a19ac40a8ab48eab2ffc0af8c27186630ac8cb875517ae1eac8cc81ad18691d563a28bbd02be309c61984b900fa465c3db873b0f5a1c3c335887310ea0dc43aa8c2d0c0e30bc33e825704f209ec10582e925360f0c5f5839327451d561b8807d0b9e51f489f85d50cbe195c2d7802d0416052c55a8365021a0e4c9d3817e897330cc25c8c2f0c0e30b42018c2507ce057c613871d8d4e474a25cc745177a12e4619871d17ae100c61685c50fad1c7625c83f3080a21cc43a867d04ae467438e8c29186a057c6138c33281a1eac8cb471d87e6101443a8873233a19f4284903f0cc60f8c07d936c89730f9c612815f184e30cc2f18c3483034a6c5f5415f9866057c33d8c2f0c0e30b432b85d1041619fc5eb86650e8a545c5de415f82be1d145de8c331826182c6168609185e2b7c61a8667286a082c9e685ad2a2e2ad45eb810d022a095cb02936d145a580c2839349087a16420afcc3310e621d44198c2f0c0e19a4616913f0fb610bc25c807d18561c740c093c50a26057a0c0c07d0b9e51f432e802d02bf05342a681810ae6057a38ec4b90fb610bc6198833185e181c616913f10e621d438e8c252c264f7a38ecc33106630bc3038c2d0e8a2ef438e85d50416129456f471d897230cc4198c2f0c0e30b4086913f10e621d41f393c50a2605342a685731862148c3ab91990e3a30d225cc7db086630cc4198c2f0cd2181c6168745177a21d4516887b184a046444d813708ce469c89f90351f0e411c25c90290b9a569c1ba44b9819e112401a806d29961ad48228755097213aa44dc745177a28b443d8c25023230cc63d85d490f71d145de8c330a0e100c2ea852b0416043455a47db986620cc6178607185a44fc3a2887310ea1f6c516887b184a141c20196130a9e472c29547db80fa11cc9e285130fb521ee3a28bbd023251cc6194833886e20cca6f485789ee01ec23a485180aa08ea419cc330e8a2ef42d694350c02082c12b87d717ad205608a8ade8e8b1d1461947d98cbe17423a2c74517ae1f6461786070c1230b4609822f235217441f384030cbe2054612472d86e61cb240ad1930f5a1d6456f8523021a045c40a8338903756c40168125066d20561b98a2c8fff045c29147fb80fa535a3edc14d0a9d1d16619831306da1f643a28c2e8fb34034a6f47cf8b6610ec30047458c0e30b411783348e5b08bc89f91a90ba20ce41ec8053024a00b238ec6690c561a321f1c65d0ad615bc1f194da8e17198432d854c8da7188c57346a18a26153a34bcb990c362e722f1d369243914ce0319235020200b2215c5e30bba449a1e7c2c50d2d0ec6662901a849b0164935421181aa0bc427587550e1507de4cd873482c343541a1911481df24e49504057842202f42c9801900ce019403183b100ae199c90e87ab23320f3c2be929d22da459c8719069209226ec167853311ae03bc0df8161028a07dc12643cf80ae0ec410880bd0b26229c1e787ff26da25ec4a39472879f001c033806500c601848b390e320d23ee482486ab2492235c264842b01de06fc0b08745237e051a02bc3b1042202f42c989ad0032019c032806300c2015c2be867122da459c871906920921f6c019853302c203bc4048181038a1a844c9936d136a16643bb87750ed246640fb9189256a4a741e792c3256d1a8629986710afa16643bb87750eb246640fb91d3253a0f3496192f6876308440318061076206040e28a01000e257c4d7801900ce01848cb87ad0f6a1d643bd85990ffe4db44558996876302c4031806110160d5e0f590088423002410888c1135e043400c806500c6215c500866b1fea465c18283070f6e23a439d836b291a24da108c01b001e04ec05e8593001208443ff8357114e26b41d888d10d42043491c943b0f851a861d889bb11a10ec6333810d00ca018c924839306d60c6c2f288f686af08443ff80bd0b260d5c05e859322da02c403183b1101241a40b181eb21690ec605e8593226602f42c9801902f250b485a435786ae19c4086806700ca018c00d800f22ce438c8348533115a04cc0cc815d20fa47743699255249246cc55a4357902a0ec400c4211803202f42c986a106ae084440a83b1a35651b444d42118a12351c00480190762256c38f8403042225c21d8c6710a1215ac0c5810d00ce0194031801b001e459c87190690a6622b438e948f0266065c0ae83771fea492418682cf037e4bdc39683b08e3b0194284856b00c6006c0cb881b06361c464d8836a86af006400489ad1066199c28488a70ad6062c086806500c6245c0eb944d0e220d5c36e88d1060a466496a836a8d4300642be85091a8e001c38e871f12fd0d5e19588330e2a1b94a2640098d42) (q (ReplayFast.packedGroup 6 0x478c00a8132aa5713942c0952aabe30ffc2ea55d1a472490e3e187230ed2490a7f0c4d71fc156f6976843ea90b00540138134a4f7009c01594852686105a816c05324f5336e8168cdb022e047c5234cdb9542045466d55b381b202a2325c64b0d0d56ae1ca83a71c0149061279240a55703fc955556da576573c1c450078626401cab655a78c4218747ba559fa5ea4b1aac7d333046a174aac5c2352b551e6e025879aaaff012c053553b822a059ca9d91fcaad74bb422151a38a2e14548d153b59136079c84e45598af24ed42ac556796e23daaab2c5db0a6d545e310861b1d9153de1148728a9cb0e540e79036a9c3141c2859618a9af58fc89f9333278a51f2a68d5b106755336205852ca91f0c4c1b7812b06715236189836f26a552061b895a0a8e3073c9ee546d886e517e12b85fea8773d2c30d8f54a85b1a240b386d70f6917ee2d9843b0bf55056189836f24813f9e11389ae9fc30f542464fdd8052005c09942e3822e046457f42a38122019417194e0853b0a8c7f38fdd053a3f827decfb91f7a1a2c7d35277859649da4b8c9712139504e28394a8a80b047c91e8522a8030ff429753fd880643329fcc3732c854f7e280956aa74f18846d653a38c4237529cdd0e5068641aa9c9c61b1bb14e4614086baa71b48741d087b721fe1cec31494f707854dae1198131067543b625792670969431e32f865706c54306115943494bf12f40e1877c94bb03ec0cc4a4f949e29741d083a714bd0a8e86090ed0546431a860c2a7053e4302036c315067500de01b845900d94da616f85fe8213041c08486c88f3f0e2c14c46c98be217e43314101863e04041af838a8a6b17bcb04400b8686177c22a85350f3e002c3645349836a0b1c3be52f78f624e6a036c0cf00d91c0616682870e0218da1f0c4d707c149de0439276a5cf029425b505b866a489c02881348d271a3c33386929f830bfc82d41a383463f02971ce19073636ea96acbfb25874b0c31192c99afa391c1ca8de4a587188c690cd211a5e0e9c6c74d2187420e6c68f4997932e0e841cd8d2097f729ac5e98be7074e3042535d5f117ca0e545fd4a5d949e29ac53d4a4f949e297295bc971212d4a46692958ea517464c6be4cb19c3e2d2c08f8cb0986718846195271897a1bca935d19d26c14996932926b15c2046456a526b822a045c5df5265945e281c08f8a22a05f0efc81781a3203140be1e081a3205d1e867ed87a09323034438248b9909e264408f88b888530f3421451dd80a604ea8b2d1b3057940f60a68552a05b286c5bc81191605293e5278a509f9352049328b089f87164486f80c092b3041c0cb488181c6590243cc3a12b79217e6af8dc1072a388241bc67129c920ae31186211825204e22b916489632204901902d09623f248f5886f0c1220aca1a820b045e20dc42f8813094a21e242fc85f0c3e12944c8486f90de187c4ac49df8a0e1f4a258c8810962277c7e18fc893bf220425891dc9103220481e861b0c462222440d03d1102187c4ef525784ae09ea92ac36f26ad48ee05781e8a4070bfc7e151ed89fe045c28e497ba32647b48c6481f8116023c40f44b189e212c204cc09912f547ce0108011026547ae2049630a367004401191b2a3bb0bfc7e4c96f1f92057a4bfc97f2871472e0b78021002204d28d9c2ff04754626048808b096512c6048808b07fe12c28b6c1db2429409e151829f204d455632d865f0bf540f617f8174a05b40b481e510786124e427e3c4551f8d40b617f902ca14f1c3ca79503da14e27ec81e8fc38116023c7e150e98cb64e32873c31b2621437e05c8091011a4b2286ec2570c02197c1b150af811e02349b550a793f6186c4f1509f84ae0bfc13a827706e242669f582bea11b049c0a68184a0fb102484c9354a0eb00a428a81970add41c6837828d271141be0168195246941a620790a6a0cb0af406d80a6a0bf16c41119354a0b7089c15b5053861a043c19541f7873607dcae340c3a522030a824c08d0181411e3bf94150ca2172a0fac1ef03ea0ca2822c66d251253ca06bc47308ea035c81fc4ad261140ee1d090378cda4ca2814cf03023e2e7a65aca7f196a04545a8501b96fa046458350118c423b3a7fdc3712c693f2e17d825304f5035e06e80d708e93ea633e836a9f4740ec39a4561872a46341e1827f29990f861f0856109193e4607e802c9f170a341c74e3f802a49c2698c235286930d60869358985756cc0164bff84ea09dc03e837497af0c2c1954bcb8a120c6c0ca945e96ab141cb034ac18af2508a510c6712ace1a42500c4fd0ce24a742be9566937f141c9a449b580a6149a4d6d1d309fa47aa35dc3a7061e0dea0d1c9ad03461aea4d8c0fb01fe15aa4d7c36d25cd26b60d286ba84970b3c12549a78cb2567a3cfc5df059e1e7a4cfc087010a41d24cdc67b29aa1f3c01649979c9a36441d38d3093270b7c14c4445899e11124bfd401277925ee7e290110342408235dcfd3033e3f2a0d1c1a320dd00ee01d82a70d76410a4b8cfa102c641624a3c027026525060128414927303cc0a344cd894e1332148c205052124b623290de91ef03e497144cd899a4552474c01311d10df6187837c91d300a420a48e59736286c0ed8b4691af2d845ab857916a9234e15a82b104112306080815489ab01148e5444789aa0f6c22348bb8586) (ReplayFast.packedGroup 6 0x2d48e18441087e17c41288f912e0b4d64b81d435082d204e2268812865b45748b4844b22ed0316062811f065945d68b3917508a245f2b3fc08d2dfe2972a8ed0af077549fe33f854f2866198461544c98cd659fa1e6c3cd099130aea8e8c2a8993017c264927eae03591429556ff8cc65bf628b96fca9133efc2889488adfb145401641098862042401656b18cba5ac2b7dc0ff21e10a1e0f982cb050d5be61598bfea63b197498e93230ad146568ca829506c55bde26c8486a837065428b810aa60b46bcac452ad811e506a3dcc0cd0f724c12592cb25255a2cdab7acd010b0a3392b79c5790aea39fa8cdd19323361c92b5cc06b265d44e6b5c91ae9f2301840228f90a1b3143c2a6442ba27210ac86c545d897e5172813d0271f895bc61dc921913dd58968ce9624addf0fc4ae156b7ad6e13149e245638ac64bd42944fcf8cb6197c2fe4c6789663f3c2574c3398663b6c3128c669867188c619554faa9e554ab76c6230c42057ab75c40912f95ba6a54865d26a91eee28085750f755b9e09392bf863e4afab72c11f13715b8e722861b1c9d5b861ca87212d5d5b56283852716aa5b544df56df80fa1d12b6ecdef0c3a37f2b6dc14f06e24d82b6cd3931ba95b5e6d6861d1bb15b561e995cca7ff141c9ac8b552c8a0f4c293464d87961bac39a864d27fd369e43c8da6ada736bc30e8de0ada31874666494180222502b67c39b25615b3634a82178dda085a532cb2f022a2992b65c5a10ba55b268608e18ad8f15e4ae856c5831e07dab61c395206d4ac61e292b1254d1c6e38d8854ad6f5adc2e7413b8052005c09d56c19bc6186c6f456bf82a2042ab06c0f92c194eee007801b00c24eeab5ec61b1bf95aee6fa860b1c595ae6ae69432ad6f4ccc11b85d4a7b3063c27f93d906f9345668a896919195ad60338475121d57460c795d0a4c302dc8ce9260964b4ab459253bb82760612018d3bb00615ace10d822900594ab695696b3169949ae8e891dca4c319fc930926aad670e9c586533596c2182c5d4523d878a1cd439b870f0f5e4cd280dd23d1371337eb59901b022e045466f56b3954a287c08f8a4a9917322c64e56b182164542b57c39506f94ab61cd83951645479e0eb95c699d725648f381968d2f184c14342e383ce04dc1718ceb0c361a5c5228a73220a2862675c1370b3a33ac95690208d2f04dc9ed902103b607445a242e383ce515cb5682e32042073c34b56ad9572186c55e56ab953e186c55156a98c363b9ab53ce1b0c563872b52cf631ece342c7b54eb596e6525475a5145a28a5a1ab51ccf91602075c6555457a8ae38eab50c3e712f95a7e38a969d8dae1dec0b6845d0b3d5a6e2ce8b35023e36fab4ccd2f0c3634cab4bce470c363942b4ac61b0b39460e0049182ad2733ac71d8b9d039e2af2b48c00711495a3e5088b3903b62d5a3d3c2c30f4d15c60cf95c6865b15c4196568d87364922b45cf0d259352545d44d219a424b22b34c13d2cd215a2b44c18b26a15a1e1cd898cad0b325c6dd8b31292a378aae4c65b0cc2419a102c65f0cb6198410295c8ad0714042c28536ad030e9c94e55498cd614042ba86832a9214da3b6c76d1ea559fe33686671ad159f630d8e909d6f186c79e44e79d6e3b2c2738f429d6f15f42738eb6acf72dc47ab5645824e04b401645e98cde17a2adcc1db2cf1539e33894e6a0eb120c83a45fb8cf617ea26ac17109a91f3e33d87cea07f037481f556b80c259129d4c1f92751360691c8d80a9c70c7cadc5283897e4a0a7bec66b29c51a7e264869e8207004c08148718cce3df2279c31d10e1027e04f84f2a76f39cc745857d1d01119623292b8a68f141c2b48198a437014490d4939837224e2983c469110305ec4404d138aca46d2214c44d0851344632c930699fb195c32f956a99e70ffc2574ceb99d607440ed8b4899d74edc53b4caf958a28ee3118a3a993704bc9ac4b058c0e3a7a2ceccfd195e34442ce8d13268e15f4675857919e62c14287856900d6326cb3cd5c7256248729a3cd13160a33f42cc93471a212c166578cfd03ae2c1233cc3950cf159d61cd938aacd715f4a27542d828650b23e8c3870fa24862954d2a9232d16762b98d130cce167292dc47724b611d22cec59d160a344467e91970f6a1dec3c08cae8b3b1674688544f83ae25fa524c12d080a14aa2ceccaf0b3a29246758d132cea513c1b8966aaceb33f468992390f921decb3a567787fe4cfab35c39307364d4c18d8c9a8b3b33f46898caf1a22076cb3581db243a1aac3da86290ef6191c271859caceb1e045824679861e19e2b39c3f30a4d59c62d69354acdf0ffc4be566d872a0df40cf8798acd70ba43755605ac0a4f32b34d2ff26461542b33c117127959960e791972562571ab31d2f50add440620493cca1e70f9c9e642e185c2077c1c44ff3823e06a214fd0f31fe60a7c88056618cf6153a75ec61b1d79597e1b7881b0256489a2f4c5a70c5617a2b2ec1b7036a1efab2dce21023e2d32b2cc5b505311bf604386fcacaf0dc41b68136acab153c07c9584aa77050ca9d42e185c20972965c61b183d40060cf89b882e7141c9ac852700a6105401483d907a6153c0b992cb20024f52b26c3a717f1592618786faac83016c02c816a93d727ac90e563fa18e17f2b1ac39b253953c632f831f063a53c2b04cfdd0b6e)))) (q (q (ReplayFast.packedGroup 6 0x5bf280fc0012d6130ae0008c2aa00f0004b804fe3800252227e8c00120e53f0e00093fe9f2f000490d4f8d80025aca78fc0012c89308e00096b698370004b1249f3800249824f6c0012de12716000965e8fa300043e849bb80023c7a4cdc0012b15257e00094f092b70004a6849558002468a4a8c0012b1d24de000927a92670004955492980024542491c0012add245e000900692230004937490f80024bda478c00120e1234600095ac9197000483748a780024cca452c0011f8521ce000947690d700044cd486580024e22396c0010e59206e000881a90770004a6b482f800242fa413c0012bd9205e00095b0901700048ce480980025582403c0012431200e00092348ff3000440b47f780024d0a3f9c001295d1fbe00093c48e8700043a147e580024e72360c0010d811f86000922e8fbb00048d8422180020882060c001018100b6000802c8f9b00048c847a5977650f460b4791823e045c51f42bd81460af23bfc31506e64dfa393d5350ef219d6335930e8ccb189460d442b8c4210aa301cadd177619d460b460186aa05622dfc66b09fa0c3c2df85bb8b76170c3c845bf8cd613f434187ad0eb259242df91d28bbf187c75245cba4ba130631192ca897716745ae94951d4911beb2485bf1f010ede1db8e5d0857186c72f43cf8c363a921dbc6210c3a3a621abcd432a36308a11fc323029a506a0f5c37323790506086806c817b075c54240bb824a02c6000957680cf04bc9b64065950a3a3c69d87271b39018e1fb852680c30964abc405782321792005c00b0675007e0a081c3277d00661e284bd01aa0b1c0e1800fa4e6189435e400b8cc214b2004c1cf0f31001e0ed92a880030004004800700ce0184005895f13e6202c23984752c96190c26680568017000400480070162019c032806300c207ac007895b0fde5a444a885ff281642dc8278f8f215a18a435590ff098e002a007c0190002002405e806700ca018c030801f08ea138c278800f0bfe121c314864300ae202405d96610f4a1fe202bc009016207ac00c8001000e10ac0ed806700c2502c7c790ad2162424c26083ce801f10ac004880713da076c366921c8003000400480b103d60064215806700ca20240ed8056800319a49198759000208fc1ab400180020f9c334800900ce018400787ef100611d420184e300321fdc8e991d9138a1fe2007c009085602c4033801903d6076c007940a86af002400380b100ce019445281eb00af422c007d0ad0bbe42da000c00f076e015c0004139872a57ec8c6400180020db49eb87ad0b4619a411f8139001202c40318061285e0d5a1dbc0092ca508fe033806108e504e600388cb1a8e149c29784fb0cc2592452e89ef11e1015e30385a327ae1eb43bf83e70b961884311861b0416001c033806100ae11d44aa405780ae21ac7f1872880af015c2788872801f002403380610fde11d4278800e801300041b9800881970f9c6a340bb8cba196403380650c01015e17f860280130024033806300ae45ac2a8400f8c421fca000c23f0002003c3fb842b00ce018c00c80bb0a0e460c25d94332b8a202c2b987e5289e1f7205dc23f001e202400c87f9232e1ed43bd866b08561f740eb83b70f010006000823f1012003e8d5938e80030064007823f000202ec0e2938f00c601941b08393107634443f095c50ff252c440540bb816202ec0f5909c8177018c032800106c20e4c007842b0176032c9fd8665076e2282065d32b114d00060658001017623441db813887930e541e243b7847e10ac033806500c601848d5904d213642247c68f970dd502ee03380630aa257242b9810d1fa1000606580bb085608fc058806700ca018c03087cd03d61f94826909b21123e343369193068622843db84c703821cec00083c8819710ac11f81c503ae4e3c3ee40bb801e08fc05d806300c2465c27e87ad0eb2147408680cb038a05fc3f087e52bbe41641db88268197465c3d6875923a60f9c3da877b10ca019c030846f0b3d003e0318061001e04340c280ca8273234445040cb864e1464417401b81960334375400f864e146400d800f121e04e481a490f80c64eea0b0c16120b108fe0318061047e25c2432d1ab10c9231e330833690cb018c030818712e21fba413d11500ca0d0c86a448983ae4e2a215c90f085624a403280670bfe1224413442b92221224032806104f60bfc432806700ca10aa432c865121e24cc03380610c0e248c80f88c692231224032890f00ce209e0308826918f1894488482784f6190c23a4489926e122448b89330cce0064b5a84e3097615cc8ec47eba3f60dd2244c489118e14c405e80190b2615f449989bb29611226b7a87b50ef6209cb81836f0fd6122400c57038a62015ab5ac0612d695bd690e8932a31714248c548d18cd619b446855c980c2018c0c2525d9d32187c60d51c385ba57228a7cdad0c4a2fc28a0c1d90dd603340b650f588124332859d14f2282185c87a5073a16651da7c8c31f2db533be15f809691132e345c18585174117e60ff82b68be34974b7a8cee88cf3d242bc8f5c888302547e2420184d2119c1e982670ee21104233826700920f4c13180612e06080405c825123225914294420187a65c0c2fc85f7087e141cb828127040200b485f808f011612c415c829d20e62222220c46700920f4c131807f015e) (ReplayFast.packedGroup 6 0x3f5c6e3451fa73a1e3c56442e394f6147c715402f805e0de4171836d2d2a095c33e84b114c6483c1c983b5273a43fc314954b1a76517a9cec78f26562ac2907d27b14c50b8e1bc925f05c646ac863c69b0776495c31d961d08d2517a171c3790a320b8a1bcd20f222e29241b8825706f2182c9c793891bee37cc8638e00a71f32e466190c7196d29261b882570cfa12c435890dd1f9e137431d80c1137601e492b4379a41e445c1b8851904ae29241bc824aa22f0dc412b867d0c6a12c488b437986e219f412b832727121ac41b090bb222a081497f968521de0de483c538986e2095c33e863509620e4c8c7807512525864b0185fd25da18eca034a638f1e4cac558938914c5463e12b925704f20ba4105918ea4bf095c33e959502aa0d82907c5192abe095c33e84b106e201f431a925704f20c0c40490f1211b07a40c4464b87861cd439b87590f5e170c3254d3b886a0302017c2570cfa00bc69d831306da0d9c0aa8f9581f2489a69dc1e70a3204dc9ed9021237e5a8a017d55f04ae19f4258815d06e201f431a8d3b005d1a9e3538e22805f175c224802f15722aac4028a73232e19ac27e87ad0f561d648f491d31592483c2be8d2707460e9429b89d1079900be2eb84490c1a1e1435a878324be095c258837100fa495c13c82e904162924017824b9a1233e48638ce6805f01f41b8955f0892095c33e85d7067e463c1c9824b0d623e54017880a949338dc71190c71c8d1d0e28384b106e201f45aa908d14921d14219842f005a12543a1824f04f54e262e289eaa22f0c4c6c58929222d4a8e280867d1442161432f92a29ffb04643438ab51fea1eb42e386531ff9147e27e81190cd6465c3d687590a3e2ad2995d1970f5a1d6499553438b86178a999c1150b8a2ad2863c4fd0afa19f4863532b8b86474a863d2a30cbe431c1b38393027e2802951c6670cfa580c2fe841d0c5214dc95194228b770c2427e85baa5ef15f4003451f8b8e147a809c4bd20254ab62c2866b233247a4a1185db2d0540061b8807d1bea362c2589001255a00b2965c3f1095d4ab609293c2a55704a4016527f9a123c3456480571bc949ee18d836b11820e2a93bc67d04ae0dc431a8d8b122d28862c2850106c60d9c1c9813f144149be32e85fca4c30fcc78f52518cfa13ec32e86612c060dac20e813f0a7546fe28c832727b651ca31ac31f2c4517662c28501269e465a2d5c6690d5649248ec88a10bc618d431983ab093a558a2d4c3932961003627e86690bb216ac2d48fd70a6e00340e091bf0289492e33e94b11a4e18a41c9963ea4871e2c8f05235a32e1ed436b866b2abe095c25881db0dd60ba413b806900ee05ac405922f827e3ea290dcaab0f1e3bba8c7d18f07854866aac8c08a41f2b24a5890ff155618a4a3651b19c8e52c4711401b83ae1bac3438fa10f6a1edc00d80710ef61cec356859f0f02481c1638a5ea35746f41168fe7063612c433e825706ce040c058892925da580a8d1c1152d3e0caa800c4b100fa362c800519daabe095c33e84b106263f9c1b183672b6e4bfc0f4869b24ae09d4351880901f2026288bd60325da5862800cdf5029600b27f6d4e32ba53a0612b94c09beb093c10e82789b1708b4a474d3b901209e2693c57d0d55345e2be92a886df345c78342218626591c1b782210669345e6818c21a92a2e8a49cc1d716b11f4e49987d290f308b434bd1cf2bbe11be07d813486fb0e9cb198579031e490a0f9c1f31d490b2e00483ce83e7187c61041d3918a40049b741b989fe11ba004c879001244a48ce921d249234ec3d687ab0f6e1c8c88b873b06fa235c0c78df523ce3a02004c8791a2e19b434387ad0f561edc39187590e321cec004815d1a4e492487f84cb1a760c3c94b86bb11de0d2c1a38085037203cc0f982cb03a61a5ca5281e10786479c0cf81b32456399a34bcdf10c4616fc34b8733127134ee6c58b27294e3672693cb611c024a4c74a40099a2e19b434387ad0e4621e41dc8009222a349c69d83750d7609fc7e086231fda28aa0e9d21d0f6e1cec92490ff09962d646fc94a50786184c15081d30df934ee6c58b27296e2982693cb591bf252dc543400996c238040048a8e9a2f350c68b8b0f1a4e59e40eb8d3aa33b447474e5129a23634f2161d3b70af2161473a41e1861e464c925919b2cf24efc3d687b709961c8c39d86bb2bde4acc16181e0a23b186c753511b8c3634fa88bc3a723324a34907857306fa062c8b041e181a20782889c11f246d369e1d3830f0cce466c8c994ab0f5a1eac3db924b036e1c8c38c873b09961aec1a392b301a249da43cc8791a4e21e4ad58d8a90f3369c1ca88791a854446a4c836aa0ab063c98a43cf879e3a6a818c36d21393fb6818862317fa308460c8fed17d140c66fc8e9b1d1a367c7f6c1db29553fae0e8953a9fd3141c4914f9b8f9a14a224fd4cd0059126603f8276869b41547cd9117222640c488880330699125605981e88923126424f849509223fa224fd11b093e3faa24ccfed2252126488e5191838649ca8c1c4e3096545ae12893f2a2a309e413a804901c201fa85fc65d29c142c63c89520a137521419d509399764944a39508b96ae4aa45a946a78d4e4fd2000c00127cd422600092aca09300048245073800249fa838c0012cfd41be00096fe82130004084504d8002)) (q (ReplayFast.packedGroup 6 0x2702402d21d0f6a1b5c595816702d6046422d8b5080cb48743db873b0f6a1dec3d6870f00ca436c881924921fe0f1416881f501a2132c0db92630e96188c402406587362cac2cf80650c162ae2595c1c507824bac345910e956300bc12b870b0bfe10f47e78a6300ba0c9c33e86cb08ca1e3c0ed851f09aa150c1b58393247a4ec42c844d584ae17fc21e95890cba1f3c33e84b10a9a05444dd892910ae4d7c7cb84d504ed1e2e32391a504ed1c2e01782570c521c2c87f86ab07261e2c7d4853f0ae629ea29fc65d0a7e580a54ec50f0bda51223c5c02f0c521aac2b982570f9e12c4330880b00e60d4c9e8470b8c7201740178a6304ae12c4232878f0a3e141c3858a9d0bda4a545588fa902a21e2c4354ab18d9611940ed8393247a045499a4a9d8c72095c3e784b110164a543c5c4b10f16351c4dd93968e1700bc02e8a6308ca1e3c28f870b0a0e29ee33e85ed0a911c2e0178a630e160d4c9da485780aa4e5a039c63b0c7212c406089bb00e6495a02ec02f04ae12c421b946d00ba18ec42b80c094c7095c0a7837129a65684a938fcf0c760eea524d57319552886647860b192d092e12b867d04951e16ac68aa28e6f182c88e443595923c34b338ba880bb18e421a85fe805f095c33e805d005e1e1450a873704970c4c1b6824a8e6f183439b8782942b292414a4785805e017412b8371222e0a54306924b0f0732e43058cf88c1b32dc3058ce6852b330c3058d08805f017401787830c1a0a54654460d84ae19f4189836d2356431c1b1429584ae1cdc652402f80ba19f412b87850c1a00bc6728aa91e4e0c4c1b68fe72356079c5c18363052a311c6e281cf05024242017c05d0f061e14306802f0cfa095c861831306da46ac510836706c648948ce8b8d118245845ba460d80ba1e0c3c2860d14c60db48d5919d165656e450a4a638b3a186c673460d8c1a1e0a3c2d55f00ba19f412b84b106e218d403e925704f20bfc4048d048f0701743c187852d2a29261b693b48f0b34241b691ab233a2ea23c1d55f0cfa095c25883710c6a01f413c8809290616721a7ce370c1637da02ec05d069e1d96711874f8c36389a1a7c34f00ba515c306c2570e6d0d3eb4b805d80ba00bc1a7860d0e9e1d94791860b1ce91d9633387650c162a049998b528ecb48743db873b0f6a1dec19382571cee3bbc55581db2b7248349b795971b8e0e4c78e8ebb063642ec7d4936d1a8e102c47b474fa43a1ed436b866704ae1cdc3a7860b2cf91d3e12b8ab917320454b1b81cf247a059c1828393245d1cde90e87ab23d2466433394b129ce15f41c987368c1b0d3c365860d1e66182c73f46cb9ebe182c74a460d80ba0d3c8cb87b50cd611940ed860d0c164ccc5b0460d9d3a2ea429dc1152d39147e738860b1e191196564860b151d0d3e1a7805d005e19f412b851f0cce48743db873b0a760e4c1aa90ff078a0f0c31481c505d2552ca2f85fd0c8e1974278846508d209dc1058ab5021a575c29596aa8a7748743da86d70cce112412b81e70a7618345c18aa90d6b0454b1b81cf02ce0c14917460da43a1edc39d87b50dae1eb438786670cfa095c2eb833f115659e41e283a50c1a1ad4999927b16551ad630d8aae8c1b18345c28aab0f06045482986cb0292059a29dd21d0f6a1b5c3d591e92332199c224802f0cfa095c2eb92510e9e1ad43b296ad0a7618a43c2831b1f52198c46094408a77199c8cc91e90e9e095c33e945f1f9e10747d4940d027e230429e853b0ae6194c8b0963717191e1687f839b27251d965ba9657153a04540e790208d6b183455c8b990f0a073c08a86b5156a05b48a092f08e9f095ca73857d0e6f18a4a2f8fcf083a3ea409f853c8def56e4555451f80ba147c1c9889b247a0f1439b87af232e2ac408a8b8a8a3f557c02e82570962147c034807710163ea409f889b0dee1a9c8cb87b50dae05ac30d8ad08a3f147c02e889b0dee1a9c12b867d0cd6465c37587ad0f560ba438791e904ee494410583292536194c1828fa90cc604fc46085390ae64584a208dd30e4e377237bcf5f15923ccc5d492350cd6045463d46a78c363ce228fc02f0ec90d3e02e834f243a1edc39d925f0726463c87f83c30c520ba4a2f84690c8d0d3e9da805d80ba0d3c1bc851f0c165af228fca4907260dc412b867d0c6a00bc2588df91c6e388c70c92a30afa4a7485f8e2d0f921dec41e8e0924320bfc13a8f8d28aa41d21bcce010c16391a1a7c37100fa495c17f82e39d7a4862124c5092485017602e938914910176524839306e2095c03e925704f20ba4181820b07861cd4387832f021a4232017c02f00ba0b8c124836d2ae60d3a171c05d005e0de4171921d0f5a1d6428f860b14da4fd46f9451f8d4e29ca171c2e31c8d0176017805d04920db42ce861b069f342467c8cbb19ce48743ae87b4849300bc1bc82570cfa0924189824ba3560d8cadb869b2af509269c7860b04950176017837904ae19f428f921d0f6e1cec02e824907260d3c87f83c30c520ba42ff8647099e56f2124c51f241e0924791943d1731092628c921b243a1ed43c7875d150d01761bc851f243a1edc39d87ad0e1e095c2eb833f21aa01740fa82490dee298c1c9918f21fe49241e283c327d6132c0db874f1fdd298e1bc851f243a1eac8f482570cfa43741b090bb222a107409f8a630736) (q (ReplayFast.packedGroup 6 0xdb433f90d90626054482d45bb819e182402c83a90a7632eca46960b282914ee734832721250ea61b8807d1f961d12067c059005e3dc47ac80cf1e5a15f472091970f6a1dec3c08ba2819f0ea402c802f019e377c18d8f711eb2390442284b10cfe12fc56181db0a76487468187b506da46f4aef86d7043a043409481e71746059c0b6890f001e04fc22d90568a7700bc72081db108a48743da8ba30a76003a25fc743137e2d549d095cc8753016401780cf1bbe0c6c7b886671eb239042588f071842340c1b691bd2bbe3f9c116821d021a1dac6318f45209a12fc1d48ba3297e3cb225fce410cce27544228ac303b6487499c86eb114218943da859f05da0bac2c185812d3a1af21d4c67f138a52345d192ed0726075caa19364819f01640178e411ee23d64adc8ac30736199c5d181d72d8e4e1c9c58f450ae651147964059805e181c25f83a9005e181c02c84bf019e2b3432585e510e24ccc5d740cf819e2b3225fc607005e12fc02c8abb0c96249c77f85bb1c722aec33386870f6a1b5c4d28b9b0c42073c08a8ecf02da13c496283fd00d2111c23849278c0e00bc3338ffd0b7512fe02c864b0c16181c017894f097e2114493800f13e2076c68b8b8693e34b5c3108b6c924f249c556857d232e1ed43bd8781143512fe42289f1001e12fc3c78b7893e32a844f88a471fce28e24f8d4951435253e02c8607005e29d44a786670c0e00bc9998b46934b4b5c80845e5a5ae1792493d2d70c422a62402c8050155033e789878f075101663258607005e033c37480591e6a4cac78986ad0bcb18847714059805e192c06786e90c0e01647928b9b0bca3bfc3108ecf0d5b13c41fe933e8bcb50f42dd40598c96033c2f28667005e1ba403e837102ba182c30389270afa057442291971a4e3e8492487b513a20b4c02c8071074a1dec356887b0ef9249e42289a500362e1a3f0c1d725511ba618d837100fa3f2c25893530fe647ec21985432b5e552a2f2c02f0c0e186c72440cf86e2192c03e8fcb0c0e00bc3a280cf1eca2ebc017860713e23934438807d06e20574422860b00350ea66878fe70c4631ba067c64b06e201f47e58745005e181c06783a9243a1edc39d87b50ef61eac8cc86670dd2375c5cd9679228a067c2f246e98dd215f4b1a878116651ba66e491e7170d0ea6067864b06e201f47e587450c0e00bc1d485bb99f63f9c3118c5a8753199c303802f07520eac64c8ce916060e6c2be856383ae4e1a1d5c12f20020fcc9f443a98c0e00bc1d483ab097f2c0c7f3862315d50eae2be86670c0e075c3c093870eee170c1cd875923a636f21d4cce91fce188c62540cf8c960dc403e8fcb0e8a182c303802f1b2238e471285bb1c36033c2c7856326da29ec2c940cf9b222d1c2be8927108a1f847dc8e2f2ba2063c94c83a907561ba425f80cf0c421af22ddc6670c0e00bc2dd894f8c4632b47f38c0a8fc34db48b089b1032d1d1603e837109621d0c7fd8745077652347c896210fc2477499f464b805e181c3058dfb1d1e3a8c3258a8918f62d6a325d21d0f6a1dec01786070c163a3c6fd864b1cf215f43c08b5a8c97192c18d8371005e181c3058e8f26a60e4c92485730af25114742464b805e182c303894f1d1e37ec4228da1073652c473c96d51cd6192cb3c968d21fe03441648623039616049394c8f8bb61d82007c1db243a1ed436b96410f6e1cec3bd86670f02167c37583c50b06160406a83a3001d31ee90e87b70e761ed43bd81db0cce1e04311859f0dd60f142c08621074608425e3d57f057d28e63118a3896eb2f1ca4a8c3c965713748fd4ab18a0e154a54ece9d0c123dc253dd16109ae1424b314a639e96379480d8d08942b02d42c849c98a12198a402c405100a11da4dac05d005924463e688d0900b011429547f389de13dc0604145828a539a29cc5350c8d10a61f391d2828b48ac27e91d3139214dc29c8145238210a23a5d5a71db91c4614682b68e170b4c16491028d6b3ef48ad87b928fd150e1da80c08a7f38dc5608e2c82ab0c4c1aa815501f20cda26ac05d0fe50de609892aa86a70d3c294852707ee3c7a1a7c50b0f9a3c7c205852e849716d432e85b300e73c7c29440658bee17bcb30835d27a64a5202ec9b50a5100be0178a6304ae017403280731492092c3c1834f0c520a54adc90ff0d5628841c9857306363ea429f8a7a869f00bc531805d00e6019412b85ff087a092c524878303b612c450a89bb243a5244323424b947e182c522407394c6092a032c32700ca01ca168cdf10c163862039c05d06f219f412b802f14c601740398fcf0bfe0b4421e95890b6a19741a784b10a9a05444dd89290c8e138c25496bb263a0d4c27a83552af512a6333857923b10d4e323865d263a15a425484f500d6244417394f7052d01ce02e834f005e48743d591990c521aac56085732d76143c12b87cf0cfa12c42a68a9d10160d4c0394065805e0174193867d04ae1c2c7e785ff15620b4426a806485a315cc2a1871080cb00bc12b85ff087a562432e87cf0cfa12c42a68151137601941c98355231e55ac13a4065896200bc12b85ff087a562432e8a631376191c271867d0a9a05444948857027e48743db873b0f6a1b5c3d6870f0cce175c19f915b00ca1ad440290db2206492487f920d078a0b440fa80d1099606dc931874b0c46) (ReplayFast.packedGroup 6 0x13d427680c0888f39343048e0080cb001c258867d279a50d42d6805500ca111cb0b8cd504b22442223c0072c0a01942128006886702d40f44065800e4f34a1a80550b5a12c421980652c2e141c4684433a79a50d402a84b107f2202c02a85ad0962087c6154425a79a16b41fc961880cb19f420983d70f9e17ec21d80650a910eae90e87b70e761eb4391839b13d657cc95942ed8cca3972126cc3d0c4a3ab20a4ce410c1237e209fc60b219d033e2238839096d0166631861f1ed900be8f195a48037188c30d8c6a800f016400d8f5f019e18247468e37138226f4003802f173204fc55c81e7039e052479191972cca1edc6ea873b06360f141c9803519f20db47f395df286e04a404b87a2806b073c8cb87b70e760f141d283a30f6a1b5c3d591e90f5a1c3c33481152c6e414c0b69141156a2f5c32980350d32093421285870a6d05265cc8ab9039e141c96b8ecd029233e41b68fe718b202547e992fb100905265cc8ab9039e3d7c08a91071baa4d644a583272c1105164dd8276827f016400d80cf0c123a3400386ad1d9a18747ad4037a6da49846a3401b819e19a43048059006e391c4f489e500362b245d480198d0e1edc39d87b50ef6076c922859f00321baa00dc059006e27944f48e47019e182474e866902ba0dc403e801b175100de01b813f019e01640a2833f0cd2182434387ad0f6a1b7c3bd814903b6003c9ae8b84801f4c64007414987562aaa0a2c0070a0e051433f813f03ce00dc18d80cf0cd2182402c802f05da4b5c34387b50f6e1dec39d814903b648342cc83930ae61a2c2a490b9071210cc95d414982922a5a176c50516b100de09f8007019e182402c8df914e62d140e880371a2e388a01bd2d7006d052630e8ac4828b051409f80cf0c1201640f382ed03ae052481884be8a0b25340078a86897f249c52241498e8a24040078a66828b04fc067805914e6363c3348b452c72192a09fc02f028a001c18d84bf06e204fc0678059067e0574334860902920eae2be8669232e52c469387ab0f6a27441d183a50c66176c8f4877b0ec214f43c08505108249a20a4c15d1342267473b85631709051609f814506e2001c06786690c1201640a4857d0b5616ec1d58d9f0a762d622ddd6a3192e0e6c9c345ab82ba1d146cf890111fe2cc42b1c07d003505266e38e770e8a0eac6734145800e00bc3a196d4827f001c06780590c1237e435680379c12003630e8e42800f016400380371e463bf45cc943d19f23f9ca7f4007806e01640068007086a3cca003c00d00b200dc0a28007153e4bdc777400780b2033c01b800d028a19a430481490bca158c2be813f000e291209fc36d027d158e4d08aab001e2e120a4c1490afa4c3c3bc87c529fa58d453342ed943256e459841498dee371a0a2ca731c32388c2be8b4520da4824922400d80b200dc00681451e1a016406786091d3a01f47998e4706360dc45d4943d1a12577c7f38df50cea0434370944d031620b20a2c00d00b200dc0678149028a3bbc2be87e116ed0bae98195df031619520a2c37102ba033c3348059067e0bac176857d027e2c04b51878127161ddc3bc8775074a1d643b1919902890bb602c8ce71fce16ea175d49505d62e120a4c3711c32388c09f82ed195504fe27e857d0cd2577c086867524561f143ab94e723d25592006c15d00b200dc067833f029204fc0068d091fce55121d4c61f1ee904fe19f8059019e00dc0ae8149001a19a409f92e31dde15f42b18b76827f016409f83a88a770e6c2b1413f9fce0dc4067860900b214ec1cd85ab00fa16ec9c18a012716043409f94108b77312430f8f2e8b572d642448e768a773f9c02c8bf30c3e37821d4d28f192d003633483a91bca27a44f28f0d1e660c24a3984fd232e048408987ad0f561bec8f4800c87531d146dd8dc705d715f427e8c8f1a4d052601b80cf0c1201644928e471b1e248470c8e230afa16aa02bd53118cd00de067860900b200bc2588057063600dc7af8e8d1dfa1ba455c814919f20db48de95df1fce08b410e810d20b630ac9be83a91e7905263c78efc806f0bac02b831b019e19a43048059096200dc74e8ac91e1a1e3c3438d090f5a0db48de8fe70eb208b410e905b175247b461583a91e9500de29d82eb00ae033c334860900b217942dd831b0a620cfc3b581db0d0e22843d687b50b061d6436b877b0b3e249c1b695df021a416c0b3816d0a4603b40a49259006d249e58088b5001d1dae18d84b1150e29141b691bd1fce1dac116821d20b62acc1d48c2a8bcb46fc2ddc989153e003c5bb453b85d6015c18d80cf0c1201642588df91c8e38641768cab06da46f47f3822d043a1dac6158e2d20b60ea618d867f096200a40ca815113e60e3c1b387f323b653aa176d49516890bae02b80cf0c12016401786e90a7632ec7f3925c80af033c304805900ae37547af8e371d1a0ea455c9679039e2e6202bc0cf0cd2182402c85bb00ae2b246f28e4713d2279493f81db11423f9c34386eb18d21ed43db862505da0bac3bd873b0b3e0f1425e83990d79015e334860900ae1794adc8901001e2cc22f2c92714ce291450c839b03ae5b1c9c38ab30ae61792493c7451b761e3c5334745a43a1edc39d87ad0e460e6c4f5967925664b4487f81dd0c261c1202bc66914e6363c70c80570c9732ac7f392188bcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1b487068ec71d8c57b94b313d60464afb8a268ed71de443886870f6a1dec3ba876a8ef321c434387ab233216742f886ab2492342c99e839b19311dd634387ad0eb21c3c3d589eb0652194c3ba849d1b5636a49568db08eeb146c7ef82668ed7165c25485f10afa27ac6e147638cce2ad457b4761a1fe48cc3adc70f0eb2148cad146ad8eb2148ca594271880609c2332d03f0575180e98480db2189158e34387ad0eb2148c55a875b0b39139e7c0852323a60434a0d8ce3292a2e02252c35f0c8d126e27b846b0312061424a92de888f0f5c27f84fd19c6194c27f84fd018a2e021ebd24d0a35096e33e863b04b617f215ad21d0f5a271ca594267a43a1aac3d689c71dd504067108b4d094a32ca03ac3ff293a57c4278897d00cb586c25b80a5056a431201ac00700ca040403a8267006a226c22395fd07ae2a3c4ae8b611d463a544b0866900310f5e30483d7159a2ebc7b287790f5e4cc48d14267a27e12c41b68313045e46a42e883390b5e0de4b1d4035800e01d4032810103ce44fc25882672dba126c27396172c261f34016853b0ac62a144a4894516ae32e401a8e748ac7158cb478b530afa422a2b1d21d0f6a1dec3d686df0f02003c2be8a8089cf158c2738a851cce1e3c65c456394222d443c78af489cf04dc90e87ad0dbe003c0eb8a3f14fe42c4810449ba43a1eb436f8e8f1512003c5ad4267800e01d4032810103ce44fc25886090936585cb0987cd005a139c29d8443089a4274856826708aa3e3a29dc67f2c59139e3048b47195a38e453a8115243a0744b4e87b48937079c09b8cdb0a764084226c8e5039e075c55d4075800e44fc258837100ea585cb098f1f005a052c2b143d78c122ebc7b28ee30723075cacb413b83ae1e042cf936f09cd01d6003869f00ca040403a95fd1d6a199430e86091d4d01d6003869f00ca040403a837102760f5c2098391002e16bc2e7945326e60f4c055912b224a3fbc2ed849b0d56395c2be8e5a8723104c90e87ad0eb2110c89283910bb60bfc89b90ff06be566a209cb5b1cd6525465e413b800e1a7c59c8df1292a327a03ac0070d3e182429d837107ae01d400b85af0276173ca29937307a602ac89591251fde114424d912f1d9e3abc6678b6d245a441203ac443224a113422a911f1f4201d420943d787ae0dc40a796070a6e180c1e985ce8d3f12c4189872c8ccb3c4ca4a8bae8c07199c34387b70e760f5c2c3960f072649242b9936324621dc22c3c5cf25a6174229dce0b0c3a3922134c0f90266014413444bb8b26532c9974479a9b601aa1c8d4b30c06187c25d435fab5e07a21adc75105750c0e81f864684e3585c25885cf0cba16c4803426989621754082c5d1081e229a080c065000e11e429d8699227e586c0f3874300520c7c221810106da595c3b0826720122304082835506b20d6c331826904ee08ac2e68fb304e2191cad792e684e313d427680a50b2602642c38b3911ae4baa134c4b106060bec17f80a5097e0a4c04c91b707222d8459c8af515ba0eac593426784de01fc13482710baa56bc3c5410180ca14ec003913f2c361d0c23c869903ce199407c8101045e1d8435693a504da13d48624101800e44fcb0d874301f2230434c85d522a21a7c080835f0ec207fc35693eb04ce0ae43d04665800e44fcb0d8743063e11e4032869903ce14ec332822f045604dc3b08f8527d64e94136826301660d8468883bb02160e1481a90eb24c91d863b0860914362a84523943d15591d865088a3f150250f453f474389621a4a332c00708f217542e891512c1e094c33286f7a37a0eea332c0070ba2583c2ea847922a2094c32f865d0cca1a6409b810b07760e1448590350dd3499430f92ae8d5b3e8481a816521391a7e33280f926ad1a662049379295114ee0328007096244fcb0d853b02a21a4e01688a70ceb0fe42e74665896217962ea83f90fed11e600384b10bca0fe4206913f06e200b40a584790ac706140c1853d80f207a223cc0070a7a158c332822b0bca10341fc84b1227e00b40a5837110161cb4032957d07ce0434b7d90610d2601e413682630d460d841c986990c8e18a43ee84b30ad611e433a90ff1cfe3a2c73891f11d291a6600385e5081a0fe4258913f005a052c1b886650d26098c1b0826d00f2158c405872d20c25bec086822b0a7a082c032957d10e2129c276856f0b26150c8d095cf0d16459c8b890e3221643e434f917e8d27001c2f2840d09620fe4332822b227e00b40a5837100ca3f2c0c392530d2618cc3238f8309651a4e00383710bca10341fc84b1227e00b40a5922d030d1a2e55a85f08ccb001c2f2840d07f212c489f802d02960dc4405872d0a7a01942e886572c1e18d432a807904ce19940f481828ccb0e4cabe83e70ac612c408686650c8e18a43ee89b10cea43fc73f893d1ce119d630491750cea3d4479a85751ec919d634993811dd519961c984ad19de0ae47ed86650c122b743d28c148ccb316c6378c3f2706312a32ac27d0c97061c319c30303d1179600384b10baa173c32b897d28fa0dc445386350296094c1318187030a494c2ddc4bf096d16ae2be87808b0f15a42b5806b25fd158e2589617081243d42e785b11e3d14f60038065029e14ee25885370b9e0fe4206913f0a0a41ca29bc5af2271141620d91a70ee20c0c17f8c66897f) (ReplayFast.packedGroup 6 0x178c30f8bc0820f50d49e680550b5a19ec2fd9589020e161c12f84a70c8d119616887d70b3a11940808c9d05022f3a1ebc3d70fae13f46764465a3361f5c45b44358c3e1672213ce6d0c3e30521adc7d715ed0c961688325068b1f5c2ce43258c3e1f5c5e78bc517862edc1be8ad485a30c94691859d05a22c7a192c61f17a22ed456b82d186120312083c4b10a1e41bc19281070add08361d0919b08ca49220ecc35b056d0706003820d03823a7469e88d71bf1070610681c1000e07646ab851f1dde0b441d094b11df907660e081d9041a0d1479984350e6e18dc14a43458382076410683450536001c26486870f561ed48cc84270eba38dc8cd94391eb627044de8464884f388c4ce89a111663cba1a2c0071ac6465c3da875d1ae1083630581c1000e446c106851f1cca37c41d094b11ccd0836305911d03824d0c305930a83b31b440e085d7041a2014aa2842713122a7c7848eef05a2050c8c994a50742466c9df92490f5606dc0ec84cb0c620c4438c8344884f48641d08799249222b455c8b992cce3c8a106c6d1041a070440285892a8a05741b99557000e0c548de91cf272a577c08692190742466c8c987992492132c3d687b7036e1d6439d83c30592034482c922b12ca268421345898da208341b980070772348488a420d8da207042eb800709921fdcaa28d050d0e1edc39d87ab0e3246643d6870f0fae08344b49556841b0c1c5c28ae910822d14106919b294a50e4aba91d5099603442c4920a85030a044bd41e1966207845a248b3a33650e4232c631116507064608465038219ec00384b1044e0bfc7e082bf27d609dc12881ff062a01b402589330d92595246bd4a512723a32460c1c10c6e1192459d1930f6e1cec8cd84cb294a55d40db92848c6f089c3bf83731f82081419a4465916618dc28f829508ca230400386cf1af92306003860b1a861b3e3368307201518de45981c10c6e235c3678667153e33644cc8b768d9f235c90e82ff0f6a1dec3678a451956466c314864709c64cdc3c146cfa43a1edc39d87ab0e3246643d6870f053614c446094392a8e1b3a46bc00705fe199c6418a571aae046455a820b057e22d69f5837504f922ce459851f052a1cde39b92c8916718dc0e088b3243a1edc39d87ab0e3246643d6870f02ba0a6c29888d728721b3e8cd84cb294a55d40db80d105920bc438386cf11fe22d4458927291ff47f4aec935a91af18dc4598e191492230690e87ad0e1e25a45a248b3800e1cf66418d57292a2c6a31bc1c10536175c003860b243a1eac3db91990e76446c459919b2872132ca52957501a20b2417887030e7a186c31b48b38c1648743d6870f05a229244b48b388383070436895448383070436880070fee22cc6048a37296e2ba2459c0070fee187c7218ac5296e2e923e9c0b304aa55ea0e0c1c1000e12c41ab80090c161f4c451cd7d10733dd46348de5050225ec72347d3896207041ab85d70fa5201600387f68fa7001c004860b0fa620146048da717e5201600380090c16187c7218da71bc11f4e00380090c161fda1abc373062a46f4aef821d045a049449487d28383070414a9545000e182c1ab46d18c1613020e0c8050382130436848058382182c368cd05000e1fdc183866727b63fd20e0c15d0bae001c36884c11976070469e46d182ba175c003860b0fee34140e0d21d0f561c648cc87ad0e1e14c418387d706564864392943926b647540e095d90da24fb23fbcbdd0c3e35e221ec639087a17fa3f0c8a304ed1f7660a8609187d1f1607e81348f7b16b49fb83d319a9057eaed815f0c3a30323d2c5130a7519561fd86548f47100c03e934d0f791e862d0949a8eeb41342b44763845e26ba37bd4350d5b44fc118802c88db4734236435d8b5e16c41bc435180da11bc981418586a20d740c246558b5a103c488460386f2266a134c03504cf3b7c3128c6a80eb3a7c30f8c1c806b187430f815e800f01d401a8007096220ec009913f0f9a100c133814b235209a4295426780ea00d400384b112be20ec014898708064ba437b410b80fa0dc413e407584ce001c01a8075021612964be82ff04560afc81f8602821700d400384b11076257c085836d045e0ce48de93712c19042e252810b04ce00d400384b1107601d44af86550d5a2304258913f12be20b2356c8710d0e1eb401486f707ce1ab237bc5d50f7a09bc37b465590e219541f386870f5a1ab637486ac8cab19542ea46f78b9e17543de86572c3d042e0038035096220ec014801312be0544085836d045e4d844f986f6821700d400384b11076144c0a884a500ea257c09b810b03161d8ca0d901d243a2bdc25594b30f5a51cca4a87690232231450b47638316407490e8af729661eb4a3994950e464994957811928d63e24506465584161d8c80e44a5806a001c03e8371094a0bfc115827c8c6732541cd8ca8894b00d400384b11076052c1b8807d04ce19540c386330949195601a80070962257c41d82670caa1dd41b8807d00ea052c01484e30f7a06140c383e7021a071435687770b3e12aa3bac37129a65b7c12f835f245a191a32ac007006a0dc403e84b11076052c32a42d58d5a48ca133c035000e12c441d8013227e01d44af93cd0cfa16b479490c11d020f9c83786291c1e13ec133901c85270a4c16a88b286d3229c2e7400385e2)) (q (ReplayFast.packedGroup 6 0x1c3048107053619b434387ad0e1e25a45998b9b175604ec5a34325864a32fc1928427064a12ec003843a864b182400483250c120024003853f020e19b4a63811f15d6187c5d5453f8fba187c787451f8c120024003834489cb34fc30f8bd4897726aca81811f084d10eea4a8b0e875319b434387b70e761eb4391836f075231ac5fa813b18b50ea630f81391bcd0dbe724861f18150d166bf861f17bd0c962ce861f1791041ea4a8b1c80871824305836e80130d141928107000e010c6988009062a4dac258863705fe3f0411382bf051a4f249f587cd125209dc33185f50752191a1a2c3252182010c1db8007008644a421d866d0d0e1eac8cc83451d3a3a346fc81ad1ced10ee083800700860024258867b0a0e149c294805d07ee1fe44038346868b186c2e28344864b0c94021810722020f1e1e38c130c3a307a1e3c61f0c4a397a192c0430b950a567e6941c85070fec18b837882f7464c3db873b0f6a1dec336920703ae0e741cf86eb02e7167c27484e524e504ee8c987b70e761eac38c866d072a25eca55965107860a0c7ea81dd2389010e09d90c10276010c113813b0086041c2588173062a01b49b5812f05fe3f0415f828d27d61f3413b85350d92191c81f8fb282e704ec02182ff1f8218dc15f81ff27d609da021c60b0276041c003817309921a1c3d591990086082c0bd8ab5021a086c25882291f3505ee0038c8319560a543c181ad0c19010e305813b000e05cc26486870f561c648cc817b05fe041c15b82bf05160a3445a83250c72010c00b850b0c7e10ec314916f014e09dca98823d0a6a5ae4182874b284614fc8ea83c71ae110ee1fb84af2b86163c03540438962334402187cd100e14d4060807904ed010e051804f013a010c27c8fc713ae3eac22b8fb0864b0bfc15b828d057e001c32383250a160ea681f8526864b12c49678f1f22aa0c9481f8000864b013c296918b13dd05ce0bd813b020e19ec0b9821b064a0ea409d82290436041c283867b05fe001c1ba84bb005210ecac244d19f3a3e7c22a91228977141c33d84b1100e14d42f6957b2b0223c4299929515610ea625881a308761f3c1308263224a11547d043258cf605cc114821b0a0e0bfc00384b10bf6191c7c6880703460dd419284150a5a0d1e07d89ee864b1f4c25884be82e70bfc00384b1056e0afc14688b505a245bc0b9827c82f704ec305817b020e0d1c11484b104361f3410580070992348417f8325054a43fc92486290c8e0ea425d93a9057603743a844bbaad241d4086868a875312c49678f1f0bfe00040ff8664868f001c6908107068e18a487f8324868f0bfc32382b7057e037410281ff0bfe09d413b84cf2b7a10fc95c93070cb255a2192c0071c8e1b2c5d492931af905ee305813b05fe001c083817b0436141c33d83b91a420c941ba83a90fa619b4833868705761eac9f5871904f608f4a0e8347061e2882192c4b1222a09843e781a285a3141c03181a2854b0ee469081e706ea0ea484b87d72d45068e78f935882f70adc0ff827504ee0dd40bd935882770c94a1a822f09620c9409d81e7279a041c2d681c7257a50d4105840f2c2e001c1ba81a32b7e277c26484bb276a42747f786870b1e1eb4899870f0be222b419787d7034a2c620d1c00702760dd419293cd020e16b40e392bd286a0ee4af08fef222a43bc1528bfa827712c419281070276585c9e6840f2b7e50d400381a3017e07b698f9538834712c40839617279a103cadf94350b5a277c003843f034618ec98f955d0711068e21f84b10b5a4d2c04b955d10c904ee1929435045e0c94a1a820b020e16b40e3835b09620c9400383b9279a041c2d681c7257a585ca1a851f05a244fc25d8f1f0b1204ec31c8433033607b4323826b034507b631c8645099e134413085fe8277001c19281070b5a071c28f85892c2e12ec33381ed0c5212ac0af8d1b270a04ea0f6c1072c2e10fc2c793cd0b5a071c0f6800707724af4a1a934b29de098412f922d25e613422c4caf316322c343a28b0a89a340bc0af44bb8a1212ec31c85890ad2134426d94ee8b134c8ca6294ee85a316b40e394350416277c18282d08b0f141c2b789591391147e6a7862517c90ea66978d711afa295cadc8d1e864b0c942c3860b000e1fdca87851f2432420ca5283a88b0f182ca878007020e182c3fb85d706e647e4690883924321e646d381d71ba90c9630580070fee0c9428fcc0915d2111e62c94a718d10c96003860b0fee0c942238cab2d46529414a444785521f5a192c0070c161fdc33683251c8e1b2c6698ba8864b19b434387b70e7655d490c41c1823e3f12083c1c121820704a1a822f038250d4083820b000e0c94264844708cb33843eb8d5e888f1a1c3da877b07ae1f5c66e43d79a52355458985ab1aa10c9625881c1286a041c10593cd00aa16b4003867b227e0c94439867529650c9666e87d71a5234645ec83ab1abd041e0e0900d020d0ad6aae9436820f041c0e0943504164f341f38007227e0c941eb80070992082c02a83e70962111c15a83f90e86201c0ca91ce864b44fc19242b585a2194c15a43d789921a1c3d6875923a60f5c6b44325896250d410593cd00aa16b433d88730f6219d4182901d05a3487494f8af6820f070489f943504164f341f38007064a1194314810709920b443eb859d07ae) (q (ReplayFast.packedGroup 6 0x4040a6c46511363f2480c41018cce001c1ba81010b86186c9578562820304dc0f393db20322ad4b51401b801e0bfc258801b02020d6c0ec4101801e006c17f8009096213c4323814d006b573c95d83ff071a0e240cc96ef0fa1006e007800900fa4fe417f8007096200d419282690d02026421381d9041608a413f859305b6001c26486870f5a1c8c160801b02021f5c8c68c9c8583001c26486870f5a1c3c3bc876b2b260ca2134c009001e0c9401a807d27f20bfc04c842703b2082c790829903fe0b042c986470bfe24b4004800709920ee4007829b0d6a1a1c08087b70e760d7c13483c286bf001c5928d210c42170c30d85631d62047c2ce4325806a002403e84f1029a496a16dd04d19d615aa0a6c00909e212c4b0e80c081af13c419240998bf209da02cc2ff057e0aec10d8f20806b003c004807d27f20bfc00380d7006a109c0ec92bb053207fc160849517fe1d4400782ff0012001c03e93f917fe082c01a864700b2035c98d83b905361a1c3d6870f06be066c2c88099029a4b0416d86b5021a1d6cad185c314c502661dc8449096243c47c68099085e2c9489e8fa721b6440c8a585db26190d7e2878413258e567cad48cea806b003c004807d27f2035c17f84b109e2191cac3933f0c520d7c95d83e7056e082c7c6814d05b60434003931b0d0e1d843d680350eb5035e03e93f905fe12c43fd843709e2554406b92c123ba53dc15f849b04c221aa213c0150436593a1ffc029002621941adc28b0181033e0678c2284e332cca4a8e2084d30ba432385ff125a11a48a5913b0e161ee47d340cf846a033c092833a846708cc095806c82bf527c784413faa32540440841078cd2041a067c65f062e0c643f785ce80b34c8c2668472806b001c6908607132d006e0038d7d0c0e360a007c0590012006c0048059027e033c003931b04d2100c8d485d5041609c400386870f5a1b7c004844902be12ac1ad8427006a003c52c42698012016409f94df019f13c496b83fd019e4b12133c32308d904fe02c8009027e006e00d83ff2039006e00d86072a89006e00d8f70827f099c09f800700b24c6c00484b10d0e1eaca6f94b302be09a48cc883b227e0c8c21d8af708db08bc41680fb00d910ee0039495084e0e8439285dd05290a060ca9540827f0a0480e8281000e016498d86870f56057c2558719027e10ec8cd83a10f3218ac2ee81d72ca22cd221dc6870f6e1cec0038427006a479c69144279622187458f428180b2002400383ff04ce228c30382811b05099e004805907fe13c4003826687ff13c4af8806587fe0192209c50f2cd1101620283f3102d0fd633d84370a0e59549ac43518bfe4c8c1a843a98cc20c64ac243518ad21964937432587e210c42384281864a5a5a133c28105c5016602c900d04cd0d163ac91d32965099e133951885034e34101426780b20024003828104ce0b8c1b9831529be080c27891932c3a1eb43db86df0e764e3444d83c507260e241c5931f03164534036428185c600240038281064b464ca6f87ab09e2466419282e90c8e18a4392932d10710c968c987b70e7655d41e188390c462fea140c0070405099e2588315237a577c0be91cf01f618ec12a923f1011080e1018bdd0c362f82101c61f0c4635e20bec3bd062a46f498f838882ef0c5c84d405980120164a4e8af700120164258883b286a082c9e683f5080e0f9c4c3800702ee1f5c2d68b13163e2b5c5868b230bc6080c58a8b0b0cf6144c7e8417780120164a4e8987292a52ca02cd4df0012010c4088d0502ee1f5c02c85c52a1d01660bb8d05060e047c02c83e711cd05de00395011636188c56b4059801213c444684f1096d010e27883fd258a4ddc2364009808605f402c800902ee12c403a8669045e174432f872d2a06099c30f886d10d23064515801917f9099e4ab89531d2237f400c8a8a82fb0164004804302ee172a02cc009008601640bbc00702933f0411382ff03be0afc13b827506e64faa083c66b0cda359202cc107008601642589617227e0de4b098f9a8277189430e8c6a820f0024083860904d1041e28f80590c12010c00484b12c3608bc89f874306321cb40f3836f089a1e64842839306a20ea2021c13b008600240838cbd0c0e32ec0bb817c820f010c004817d02ee04ec0218009000e44a40838009160a3a62083c1070c0e2a7474681490c56349c73b8b59186a54ba0bec13b078e05f434c804282fb04ec2e5413f868a099c30e8c2f1c160a046d8413b808604ec004813f02ef5bac252413f85361824422860b000e27546bb8ba3027e05ec0a4413b8086016400486092c2644fc25887cd04d252a402140598c12182c0048058820f186c74b4043864a010c14d8007020e34dc736893b127e39c41068df0820f0c940218009000e104c303866905fe424c262945312fa08ac32f890b07ce0afc0ef903f009e09d413b86472c2a1d0c1ba8177132614dc92684e680870c943048009000e010c0838b0319f6514c17f897d0456242c2d782bf03be1dc481f827504ee0dd40be8cad03ae4722083c0090c122114192829b000e041c6ac898b16f23bfc0bd8e1a820f002402183250c12001c083866d027648cc262870f0eb225a4a2982ff12fa08ac485865f07ce0afc0ef940f1f02148c027827504ee286c5c8810d2c2a1d0c0bb941a8277) (ReplayFast.packedGroup 6 0x186c209c413210642a4a2b4413968a28640ed8b9887ff2c341a6c1d11a590d1e58c81db14150bf65048afe857b18746504275813209961ba80092269091e02992d8842704340b6414d814653da07fc0091e02356c55181db2859027658f8b89176606b45ce4099813a18dc04e80ff044e026403683151fce053417f82bf01460552102c0a105f905561a38134829b027407f8227013201b418a90af279204c40078929069a018c1bc40ff829a0274113809900da0c54860815505fe0afc025916f0f3604d413b80ff258209d20aac09d05fe053404e8227013201b418a82bf27d6012c3cd8277026a191c07f8534829b027417f809d044e02640368131215e05540a6828d06f20fcc21882bf22de1e6c2384155813a0bfc04c90af013a089c0368131001e0c5415f93eb0f3614e413b414d862a3f9c1c4907b2b02029a04cc155013a084c04c881f044e091a04cc09d0426207c04c8155044e0994102833b290a0532102c3ff0409084e04e8099042619ec21b94d5029b3f040a6961d053109d63648470842709d404e8fe7044e0a6c19385d700120ee47e081ff042509d604e8fe702aa430496081571f8207fc13a4247a0ee4dfc102801725b1084e872914921a645740f782cf0082084c7ff8246840b081415e881681330274113809882ab027411381550131099611381ff04ca0ada13ac3b9001241ac87291490686348430d8d332b76361a04cc2ff213202620aac043013a089c7e082ff03fe1f8204ed00d082611ac189867d06da095c1b1836708da055412b83bb0d3618ecb0e8fcb0fa6027413a441388ee0dcc26490af062a10ec05d91bd005600a400b85b3239e104c0be80bf0c7609540cc95e7209a164c2b444c988ee0dcc1dc800909774b5488c449ba2c235b223bc00903ce0b8ca8c90b703ae073cb564473843a08b41998f9a88d70c4c33e836d04ae0d8c1b3846b237a495434d817104e511ae1b6867d04ae0c4c1b1846b08db02dca8e446b86da489c10e83130cfa095c1b186351b1649dc404892920e20f7441692010c0905568de815508d30c4c33e836d04ae0d9c0a8955b101111968e68fe10aa510ee8578356884f0de4404833c883338ec79386791bb1104e18a90af06e602ec21882b4880321e48de43f586e6205c1fa42b582fa0ad412a9368869b09441a640f193724dbc07888c487ff10c487443f59036009c05843f18c56466a1c6d31900310d7e34386eb0f5a0ba436f9509057d02ee1b980bb2bbd0d361468208801f003c3e642df89fa16f203dc10d26cd0166201897c8037062407c8186801f0a348b54009800e0024007801b00b201ec17f8fc104d213c496286471fca4aea16dc4030ba901ee004800f00b212c4003801b05fe01ec3238101013e08a410d87cd2b5e0c948f182df03b2264c3d482da85bf4b5c1fe868101fa000216dc0290646200c33180fb26b21a02160c2c5106501ee007800909e2016425284f705fe006c00384b1013e109c0ec82290f9a0c940ef85290602478c1ba80fd04f61a0423592e880b3006c0048043001e0bfc160864700f6016416d822722de026216dc00f00120b0417f864700f6016400d800709620b6c114821b0f9a0c041ba84b10f9a0c041fa83b90bae1d448b7832503ce54c413d81590bee17bc2fa80fd1f0a293c1a6407b8012003c16082ff003612c403d82271f820c549b593c9057e0a34016916f08620fcc238407b801e0bfc16086470c725874004801b000e12c416f822904361f341808375064a0c8c29c827b00f60302192c7cd060204cc01683f300010c06192852885bf2ffc76085f70fd50b0600780090582053400382c1001e002427b801b09620b7c114875104361f341804325ace63c7a180c4f705fe01640ec81ff0bfe10dc496852685bf0bfc16d42c18962002400784f705fe076414587f2854b344c4f7414d85fe089c7e0809903fe11a431f85fe82030bfc860822b013f2ffc0ef82b6813b11a447a401b801e002400384b1003602cc05a84f70602191c1de809d013e028415f82bb096e12cc0fc899307e223c4246409d803602d4059800f001213dc18086470c7a00d403d809d08ea11dc2188418813b0274a7b401b8202001c00d80bf001e002427783bd05fe3f9432384af096618e41f88401029a0bfc2588fc1044e256c40b81df04ea0dcca42813501f61e7a0a6c00909de003c17f864709ba18e401a8007017e0ef425882a510ca47ec0a642a583be5be2080c00f0012006c27782ff006a040459586468037003c0048035003509a617f82c11f8100d6860966f0949006e00782ff0012006c08084f10c8e12c401a8fc105be030201ac00f05fe002400d810109e2191c258814d04d200d20a6c137000e0dd400782ff0c8e18a400481e708920b6c10582a5029a04dc003837503ce199c87f86ab164a293c2b993330c6631ec81981171b190b6e2fc8bfe84d3006c09b80070012003c1ba82ff020213c4323862903ce12c416d820b043608a4134814c85b7006c0038009001e0dd417f810109e2191c31484b117fe0afc12880a3276a09a627890ff0d560e4c2b983ff00d64b2c0164101801e09a417f800703b20404160c1df044e1f82134c00f05fe0b040808fc1044e081413442c1801e0bfc0808315044e09a65e3833a8203003c0f382ff000e0dd409b8ec10416)))) (q (q (ReplayFast.packedGroup 6 0x32bc00482650132041c341800b0f5a03fc408875920da546207fc00b0082099404c8009020e1a0c10a80ff0012041c34187b50dae1eb411382ff1f82077c13b90e500d205648358341068645240a18383155e3c9c19d81db0425050e27e81430df62b2c2d18ac481ff002408386830f561c641138aa31de219e46df806d021a03fa10ac7ad0eb2387453b8e2720da2d22020c00b00820914132809907fa085400481070d061eb43ac91a907ce55f48b484e50852187c8e98bda885335442118d5887fb00241328099020e1a0c3d6824500161d641fe861b14ae358c8368b1a87fb186c6ab42ef89fa19b41774245848a464c3d6875904ca08541fe91a907ce187c8e9852315c6045c5184419a3a62b8a1fec215048a464c3d687590c36187ca8c8a3720da312217ec4231fad09d63c890b115e909161328099001601040048215048a46a4abe91690c3e305461b8423187d09160058811042b099404c81490083002413a826501320854020820302d708bcaf8404184ea010430e8d448083002413a82650132010410a81070d061eb43ac816b04050856193829b044e0bfc7e081df21a6439488681ef058a091437a86ef0c360852020c04104ca026408382750016295458988cf119a112400c8d5484eb09d417e861d0c36187c5498aab2cde28c217ec26504ea0bf401a822f2be2187c30e8c2685fb010413a866d0892186c5c289a1133a006479142758082002c132809904ea464c3d6875900120bf40b584fd23261eb433683fd08320c3cb2486af0b4a2b0a20cc61b14cd0ff68c987ad0eb2186c915810d0c3e01b41138a3685fb1e14278938d154d05ae21491a88283187c5114041a42e002c00486830f5a1d640208d2914a205ac69540418012010404c860a8083002c02082fd1c2605040a4863c85fb002c90b80090d0601043d591e90f661d2413a8a6f14ea29b427e82ef8b4e1abc21185eb06823f5a13ac009028605648354165a0963eec0b290b6808300240208d2b001634a452892170d061eb43ac816ba0da2c32020c2750081050653886cf1949032e30e8e048083485c00486830f5a1d64005913506ea01048d483e7006a0564835863d0286474c53740418012002c90b86830f5a1d642ed804107ce186c71191d31c310106004915d226a0dd490b86830f661d2412182e3064e0a6c11382ff1f82434c88681df00820bbc872870704821bc2005c00b0196112413a81070282238446f8a591a6635cc00c8b1e8283032c0a0840312fa002400582fd03ce05ac1c6c347039e187c51242fd8c3e2f4a0a0c00b0196112413a810700121a0c3d6814105fa237c52c8b1f1ae61b7c1c642fd8282002c065844904ea041c00486830f5a1b7c30d8a57163623641c68d7082835a64005c0cb0012002c201897d02820bf431e861f2352301c56d8a291fd62ee217ec1e7080646a42ea8375041642843eb8a4305f905ae85091a906e9050600480cb0016079cb4990a106ea08bc16d400b8016050442e81410016032c2248275020e186ca88861f146e21f443f801918b10506065844904ea041c0a08ba51c862b144ee89d900323d6a0a0c00b05c609d408380cb0016050422480090d061edc39d87b50dae5a4c1e583c5073a28ec0048143285a05ac0198623106505065c48aaf1c4e073ca528f3880170ff4004827501960504005837503ce101620990a087fb186c0a0400b844e4f240ab800b0c6e186c539814303ce104c827400b844e041c202861b0832286430e8a9707fa002c086841306bd10669e481570286079c2099050880b112408386830f5a1b7c30d8b85155626741c68f228487169c3168242828305041ba85dc8283089c9e481570282560c0f39693209d050613a80cb044e19d408380090d061edc39d87ab23d21c643d686df2d2652ac0a08405021a0f141c98686880b01b419d8a69120a10648ef840526ce373a343c009285a29a455e948b260505060048a1d02822cd233ac10700121a0c3d686df17122abc713947129ca0e4c6e5930300da062c086944d1e4d19963e6828d27e518f630f8c028c6f186c711463389f614a2306c2b7057e077c40a40cb8012032c305c375226917760f396932139032e2ee85f9045e0d7406594ba8c0b1874a5c41a18c4a2f82065c5f9045e0d742ee800903ce032cb0980ab2c2e44fc85b9005034a0684825907f011a0de2065c275020e17742fc822f06ba0f1c00486830f5647a43d987310c0a2d0c5a38b3f141e2cec8ef80cb230918160f385f70bf208bc2ee8275020e002434186050ba242dc67e9169084622ac5c1435da6aa47ac1ae4605845e1eb43918aeb108e3ed4599806d279204c445385d08c0757dc5fb435d86ba41f2065c0cb168117e62fb81e70012186c20990b68bef079c0049693216d177613a82ff0bba08ac15f8149116917762ee837503ce10ec84e4347868e2c322eec2750291176e30d8e408b8b4f2427385d30cbe4daa2e1d1f72c2e13142ea840f0c0505060a0942c81770c5405d45378b5a14da2dec6712d0514e60118538806f05bc01b40618b6a01822d9c5af0ce90e0e1c191c28b13142cab4400580be001207ac0f50fb5158e164945c8a7f19b44cc4539802a24da299c0d12691147e91088ca89ef488429944e7a3ee2542264d22111e111de910886488d753a43eb443bad26) (ReplayFast.packedGroup 6 0xcc00486850f56466430d82f1292a2e645c281ad17510bc677e8eef035a3c3214ac3ef299d05a698883411e3d01c6019807102d2186c30f95110b9621fc62c887d02f505a614d80710066186c0b48b851e4626744d0817b1ced05a614d82950c3619b400486850f6a1dec3d5919905e205a45808cf92d461e04a5587270ae6325cb5c8cf082d30bfc33686850f561c648cc87ad0e461c3c36f8307208a47f41a5820b021a0d1c0ba82bf0a52028c0b443478c360d1c5cc966d1ba90d1e30d829b035a2ea41a1d31902f50bc674681ad1d390a5630e861b076e263c96d896b12da05ea038c033001200140ae844900fa010ca6f829b05fe19b47dd910d019a01c4359870905e20e74162829523e90af68f5905f069e52a210bc61f17722b6c4b48c0083e3002433686850f5a1c3c30d8cab168a25a470c41438cda1a143d6870f03e1043e396822f0fb100ce08780330cda002434187b30f561d248f4821702860af431e861f18022ff438e82ef07ce4f341b74233846a08cc036810d05eb049429183e709cd0af610b8173006508668fb82350b8a24acafc840f102d085e31b8217001219b408786830f5647a43d687590c36515c6fc8e1923a60af448e844b23b1085e01982e3000a0736097837320ed043e0878033000a033c1228106819f47dc067410f889200cc336800500121a143d5919923d2043ca33861b10ba515c71189251c321c7427e81cd057a391c8d888a1123a539c1d783ad03aa0f320e6c66d0d0a1eb42d396490efe363a087c6850f5a1da409780672802186c10c4033806600240e682f50cda1a0c3d591e90f661d243d68759021e329464f8ca323a60bbc1f393cd1959043e2dc866d0d061eac8f487b30e921eb438791fd29e6082c01e861f286a0d0c4b4810f1be2384c48a8e1b0b4e108c10b86c286872ce459f8b3d05de2d1a17ac1cd05ea1874650861f081225f45dc42f58b72002433686830f661d243d6870f0f5647f4a79810d041641f4a1a91fd007a187c30e8def122638147058b3b0b4e108c361810f042f17ac28193b303ea085a0e6c0090cda1a0c17187ab2332186ca2b81cd1c450af62be8e46839b0bfc72394e70afa01be314951523b100ce0028009006601bc0e6824589e259da0e6c66d0d061eb415e870f0cda0c1c701824512d22cfa037c9870f4500ce002800905c6073414d844902ba01f417f904b1f764434019806f019a0bd21a0c321051a0b5652e838e84cf00dcb5c8321051a488ca9c426580560bfc7c68710839b04343368009039909163ac84fd23a61e8437d41cd8d0a1eb438781cc84871424ae091608433382471b8e23202a38b210ac61b1a91084e30f861d145907c608681cd8c3647f46554173846a50d404f416d846a170a0b4c7cd0cc21994146823d284e0e2204cc1d1180d01068da806a80331c3c18388c2800b002400281691a66296434487b70e7600640208be1163e073c1e58265045e34cc52c8b1f039e079c1549086808308ac860809f008100660028203001200140b48d3314b21a243db873b0f6a1dec46f88e105362c7c0e79471079605b404c8d7f0cd235cc16381cf0f0200640e1817282db05a40028d3314b200240e782ff0d121ed436b83750b3a0454074816d041601a413e4169800a00240f38169216e0d1c1c6834d14a105a60048689000a05a40e68099013e0a6c00487b50f6e1dec39d861b0876236446d8a571ae22c6c2cc94710b3e070c80983ca839b026404f946082d3001400486890f5a1c3c0b4837503ce0104860861b080905a6105822b0c362c6c64187c714ad001600285f682b3079c85b405f98ba565c618400b913642da002c66d04ca001411785d507ce174404c809f02b2002400581690b5e44fc30f861d039a05ac28286570cba08bc19385b903ce5614b2a91692096434c29b90b701da099c02f803d2bba113414b8219133e41fc87d86ed033e07c434a84212a050736a5982d515be045c5164169845e17442d7913f06ba187c30e8adf145a21d4a72837900da2faa0acc265000a08bc2ea83e70132027c336814300121a0c3d6861f0eb2300451487ff15b5050e04c809f045e0d74083c61f2bfd027e01a8148803f53a4a794005800a041c30d809f0132007a04fc519027d007e171861f18c60fc46344005803e089c04c861b000a041c04f841323261edc39d866d06be4ef408b8ac8813f2e8c1f88ba8803f186c00291930f5a1c3c083851927b647f45808a45039e52946844005820e19b400585310012186c53989250d061eb43d987ab0f6a1d643a491990dae027c04c8e410b4e090c5a281170a4614743298e471a1618ac2f4801f2756179c1a184c702ce05a40e6844f0009027e004866d0d061eb43878a732a8e32aa020c37505fe027c0204107820e204408382650012050c30d82270cda2a7c5bb94e5039e36ec036810d06bd050ea2c810784ca041c0a1861b08265294a9b414385c6041e04c81490132002c96b826881ff196c1d4842f102d010617f860c8017002c02080ff1ab629646b39667163d03fe1328099020e010400580090d061eb43ac80ff02863bc45578b89022e148c1f391a88287099407f822f0012026408380410d061eac38c800b0286537438e4143845e00245518e1d0cf236fc036810d285a073c5bd40ff808203fc389804101fe)) (q (ReplayFast.packedGroup 6 0x9c45cb42ef8efe504c33686850f5646641778cd7208a082ca1a8eff243e3c12177c77f0536504c33686850f6e1cec3d686df0a62057414a931903ae4ef46708995208a082caf8817b1ce10a5633686850f6e1cec3d5871923321eb4387883115f22dfc8fe83a12aea4ac4392951326b509c611f85e483c3007c0f0861b0c3e111ca8841e184e20024002801f0cda1a143d591990f5a1c8c0ae861b1a4240dc0f081d71baa3d7c0a1c143231907860f08ba884e300143bf80090066007c14d866d0d0a1edc39d87ab0e321eb4387829505de186c138866d060e25a41a58841041a2ea2177c66d00121a143db873b0c3643445bb81d7277a3c3214ac66d0d0a1edc39d87ad0e1e141c294810d23fa186c138d6a3277a34220a1c6130e49007e004866d0286007c34287ad0c3e1c8c5f3830f0c3e2f9c5fd8c11233e184c1bd401f84e200140f5801e84e30b8c0a1c005020e007c0a191f703e204ac09284e707f20fd20f8c235067607c410cc65f28b5085e086812b05e907c611a91f70676256c32f90aa8287001400f866d00121a143d687230c36391c3bf8d8f140a184c35d401f820e00cc004801f0286504c33686830f5a1c3c10b401f828600140198107282619b400481f104321a143d687ab0e1e1d643b49199003e0a54a11857305de175c9e6827107ce57aa177d66f2c36480c4be945307f2141432e8657207a229a14ac62b0c2209c4654947b194d007e70a8e17003e2b020f8c1430066041c004866d28261a143d687ab0e1e1c8c8cc821903e20a543478a051b1a345459242958c26007c31586bb04e232320f8c8250a1e0a540f89422852b18a400f862b04e232b433d93cd0b5a17ec2068fd084e353cc4b4820b286a2d1a10cc2711699007e6518e21003e5a9a0f8c573019303242b4414383e200240198507028614a20fac08f0116459415d4107820e464c3db873b03ea187430f84ab15be075c9de901c83eb041c8c987b70e761eb43ac8723000a07d410c823500e2158430e8295069a075c177434d9d560b646d642efa3261eb439187b70e7608d42b0866d277a0d7c086806d1b690a5659482d916c5086608391930f6e1cec30d861d131e4b6c0eb93bd1db907d61788107001207d430d82952da107d614d861d23261edc39d87b50ef61eb433681f50c363b1c5b58ecd12da25ac903855703ae1e041cf839d0b3e15dc93641f58e1e4db408691fd23e9041e08382f1190d06b609790f480e304bc10c403383ea01c40198009000a06b40ec82ef0cda1a143da877b0f5a1b7c30f834d06d20d3c0eb8781263252ac9ee86eb0b3e12f4431839f073a49b21a7c61f188e0d3c5f843698c3e2b64571834f89fa08e21a6cbed15c252b461d42ef800a00cc03881f5035a07ae11781ea85b342bc036810d0256049429188a7292507668fb810e835b06b433680090d0a1eac8cc861b03b106b63bf81ac848b082c2b041ad8cda002434287ab23321eb430d8245035a371c5c294ad1e4506b627e82391baa06b46f242398cda08e2122cdbb21a252b45bb423992f61854b2442258efe00120fac071000a04bc0fa824506ba47ac204822504720002122c005006601c40fa812f0432091430f861d09562b7ca568bea848b00148ff807083eb00240198071000a186c0e6866d0d0a1eac8cc81d98c3e312462c81ad18d103b620194430a5501c60ec80710066001417780ed048a07d433680090d0a1eb43ac861f19ba2f0416c8345a1e6474a0fac66d00121a143d587190f5a1d6436f8307208a0d2c10585d507ce187c0fa9495083107d65708c15068630ea076c2ef03b201c4019800901da07d4860945312fa08ac17f85a1057e4dd481f9173271a18446618d0f1efa33b20fac245000903b633686850f5a1c3c82291fd007a082caf894350cda1a143d58719060e0d2c14d85b90f5a1c3ca29897d05fe242c90185a119fa0afc0ef85e5262645a49ba90e501da0f448b981f501125b32177c07105de2bdc178d0c109490bbe0ec80710cda002434287ad208a082c30f861d286a175425283e7068a309a16cc66d00121a143d591e90f661d2430f8cdd17920bbc5dd41d983b201c40198009000a0b641788409279a19b434287b50ef60d341a78cfb07e234021a7c5f10f010d3620491eb26ce049c0968368868f1e04b44944c85e319b434287ab23322bfc57d81ad16110b660ec866d0066002434287b50ef627dc30e8ccb198e1e040eb85730aea52ac66496b9192107660198009208a082c03882db0cda1a143d6870f23fa043483e87ab0e320c1c1a5861f0c3a07645b28eb912ce05ec72b41d98cda00cc30e8009208a082c038943505b61a143d6870f23fa043483e83070f56076416c82f11d9e3b142d385010d850bc630e861f0cda1a143d58719060e0d2c3da877b0f5a1b7c3c093190aea05ec72c42d9969e2da45b68b670b4e1eea0ecc66d0066187430f8009208a082c03882db0d0a1eb438791fd021a41f43da877b26ce57e4207824303160b64b5c81d90ae62b7c3c084aa85b319b434287ad0e465abc3d58719060e187430f834b1652365c479817b1b59076612196b9099254c43a383bd05b20762038c0710cda00cc00486850f6a1dec3d6875905e2186c58096d119f2339cb518cd923a61e04a55859f07ce15ccb4284e3019212ba178c0710cda) (q (ReplayFast.packedGroup 6 0x411404e80cf174a31947ad82a90aad033e33680090d0a1eac38c83070696188c4438c5d15da5254620940102f6307a04ec01929bd01c61718019803e19b40028009019e006404e823500e207c43bf810d024a04ac27383e701e61a143d687b70e461d6439d85610a4636fa079c071001238747d68216813b006414d801f000a0574083809d039a03cc33680090d0a1edc39d87ab0e321eb43ac8723023a3c046ec830f072a5abc8c6965106920f140dd818d050e067c37f922b1fed047633680090d0a1edc39d81d7277a40dc1ca8dea81e719b400486850f561c643d68723174a2dec59a830f072a5abc8c696510b7e0d240dd80f3050e1ccc0a34107803e006433680050012390c04e8d93020e38742df86831c4e1eb43d5872323320474718850f1ca20e9c94b818b26a21a4208ec7590371041e71d8c9b1c4e465c3d59199020d02761128018807f19b434287b70e761eb43919045060e48dc01e8395231a1e9c1e140198cda007c004809d0d0a1edc39d87ad0dbe1674822820b060e48dc00280cf00320af408e811f1e02481c2ab8393072a0ba46df82bf0126028c01f9316823b007c00280cf0b3a006415e8b7b173a0c1c004866d013a48dc089884d0d0a1edc39d87b50ef61eac38c91990f5a1d64822820b02ba026c5d987252aea4d6ca5282c910f606ca04ec005003e033c2ce8019057a0c1c3368009023a2d2200cc01f019e006404e859d060e19b400480190d0a1edc39d92370286047c78081d7277a3c5a0a1c66d0012006434287b70e761eb4391859d208a2e740a1866d001216745d28b7b060e48dc82288b9041608142e085c905be52d417f8b8917260adc2c6835a813b19b4004859d060e48dc086940126b202742ce83070cda002434287ab0e320d2c3d687230dbe48dc14d8193059659b41a18dd8832719b400486850f6a1dec2ce81931e5e3d6c0eb87812a6a15ccb5c8f468327002482283070cda48dc08686850f5a170431986fa813b0c1c004866d246e04349ac866d00121a143d591990139050e59a8395231a52ac1e181dd0e0900662ce83070cda00245a48e43003204768898e1c803300646c983070cda002471d8685246e1eac086919926b2389c083d6811ca10066183866d001248dc08693591c4e38ec33680090d0a1eb438794f3060e48dc08685890b820064989840b0a0238c472885a90991033e00f866d000a002408386850f5a1edc39187590e7604740e68143046a15840678eb105b236ca067c005003e19b408380090d0a1eb43ac811d039a050c39187b70e7608d42b0819300121a143da877b036237640eb80cf2b2e368a0d8c23500121a143d6875900da043410b835f03ae3c020c9cb7b04662cd20a1c01f020e04740028eb302863b440eb94ab0efe36ca0a1c01f020e047475986211eb6188433680090d0a1ed43bd87ad0dbe075c2cf9037295612841c98de12a0a4c5a08ec2f1003e167433680090d0a1eb4387811d036218840a181928363007c08380090cda1a143db873b16de3b440eb93bd1dcd050e33680090d0a1eb43878c3523f9047600f859d0cda041c00486850f5a1c3c14d81430c4204740c9cba512d23c220a1c66d00121a143d58719060e0d2c3db873b0f6a1dec3d686df16de3b4475f81d7240e155c2cc859f073a0d0c2bd8210823b001400f81070cda002434287b50ef618845d28f5b1e5e075cacb94ab2a6a0edc6f082671e8d041e1788106813713f404d91d2820f007c72a40f789fe52d404dd31307ce5b2a01fc18b071608644014033823a026a00fc66d003e002434287b70e761eac8cc87ad0e46041c0198531000a05740f09413007e064c30f81b114d640dc07b8c6102862fc207bc66d0d0a1eac38c87ad03ae03dc56c41b195c230ec5f681d7079103de39183952d5e52ac0d880f6832700fc0028033020e0784336801f00121a143d6875903b2064c10b81f083270014083801f0cda002434287ad03c200fc01981d905361eac8cc87230e1e14c40ae819303de25a464a81431a0107be33686850f6e1cec3d6872315fe091459741938cda1a143db873b0f5a1c3c0c9896903ae0f149de8c8a832719b434287ab0e321eb45929037039603dc4118821041a2cda07bc7230cda0c3cb578239069203dc27f819283b30764a09866d0d0a1edc39d853102ba0a540f781d70cda1a143db873b0f5a1c8c66b8db9048b091482241ef878a4ef442f403f83c2041c00f8033000a00fc0f582710012187c0f78bc515aa0bbc5e7427183d609c2177c1d7207509c6a09866d00121a143db873b0a62057414a861f18763d34622403f800a00cc08381e10cda007c00486850f5646643bf82ef007e07bc4578d010e4a18ac67d867b279a50d42d683f9081a088c439403f801200140198107003e0784177877f0cda1a143db873b0f6a1dec3d591990f5a1d6436f8531020207bc138931903ae1e041e283cb277a167c0e1839d117e330c06a84bd0d8e1dcc2c594b509fe26e41f3803f07d204449e686d91a1e0c44357427196120e84a1c96330ae62bf4035930083df19b434287ad0e1e41148fe896904160434a1a81ef10b609c20f7d045060e19b434287b70e761eac38c9199074255d4958872523aa0fc4b2e80d10c6218bc0f788450d8909c610594350cda1a143d6870f12d20c1c5d786af09fe) (ReplayFast.packedGroup 6 0x2ac0ab81e083e304c409481f1043a08bc404820d8f9a08320f8c131066a198440b81f1041b018ca6f4203800a03c20f8c65f0506174a05ec0bd14d907be1139643031a4fac070c0e1057d078619b865b0cc2577c7c2818d04da098c059959d02c20a448758bd283b306644f741cd889a29d2078c0f1159d06ee7b3857d1e6d06e683a90df005906ce00391348363187c7bc41ad88620f7c340866283572dc4ab3967b0aea3cea0d0c61b158d064e98d8684831b4e9403f8045067905ee976854e82c723ec7b34147aa0e04467bf8d8528ca0442083d173020e43ea0a1c92b046a1f6209cc029082d044e089813908ae11647dd41399f6e116c8bb4121a2924e6cae5411d918e14aa08dd0b71f76058c8354113a2ba456422e8fae80a7014c20b411197623c546f493d91ea5041e30b9180802f00a400b813482034b6419e40f7862a01b4416805308dd03ce33e86b081e3187c51e40ed85864edcb798e94819f3cc47a485851eed03262688fa52262114c89340c78c3635ea056c61b18b1027619a833700a246b204dc247067901ee453880b27a901c6284824307aa15ba01cd39912522342019c6690cd6389200fc66b107d0066b4385712541001600c801f000a00cc01c88e3021d00e601980710032007c6998b1f1ae6075c00280090b3a52546ad94130812017c6b3820b0e4e03a403d8d6c806700641018019003e35cc0028d33163e075c0388d790072026c6ad848f0536075c46f88e100121a249ee87ad0f6a1edc1c986df0eb21dec39d859f0b320f2c25e81c3058e035452f86c70d6e1d4c3b9803303164c0c691818f23ce13ac4fe858a813735cc0048c9b1ace19ac8eb857d1b0d00e6038848f0032007c6b98b1f1a66167431194951ab6075c46f88e100121a249ee87ad0f6a1edc36f877b0e76167c3c083cb097a03542b981c3058e1afc35c8039021a046c9ac86f31ace4c5c393818b093501c600f80191a960684178801f0032152a02fd1eb20fa4d5401fc127025a229a00fc0190012001400f803f00be01c430f8861021d01c60d681f1046a0434092812b09ce0f9c34487ad0eb2148c6948d551626075c1af94352855017e00c82030536017c01f801f091e0064002815d00121a243d687ab0f6a1edc30d86df0eb247a43bd873b1a5e236446d8d711aae2c6c0eb87810b3e0f2c1e28573097a03541c982c703861df435e86b700e2358c019818b260604f468f818f1ad500ce0eb944d006606aa038d22b23a6044422592691fad017e01f8019000a002464d86890f6a186c3bd8d2f1ae2358c58d85ab1af900fe02f8019007e32046aa9495163100fe02f803f0032187c5ec8bb5292a2b5a01fc29b00be01c400c80090d121ed43db877b0e76026c01f8893112a2bcc0eb87810202167c9ee83cb097a31e427482c7232100fe0048019003e017c038809d0d121eac8cc87ad0eb21c3c01f949528e6206440e81210226040458780ad0a360f9c1f493cd163a169c357830b0d3a1b6c37f874d018e19a40f240c780121a243da877b0f661d243d687870ed21d6414d80c7162e03c459140c7891e1554591952b0c5617a423e919f059e0a1492740ad89f6194c27f8329162e082ca1a8b1d164618ac685919f0ae60324592403f81361a243db873b0f6a1dec3d686df0536123c46688cf162604040eb92070f0234dc2cf83cb058e070c2b984bd09d202b435f872f0d7200e408d86f3262e062c09e803f1aa5027602f8071003e00640028009018e02746aa8c811ac250f458c40c78c3e006402f8bd9176a2f6ca1e8ad6813b1a243db873b0f6a1dec3d591e90f5a1d64247815d01360274449889518fa31fc579922b23a6075c3c0811107ce167c9ee83cb097a15fc9e682c701aa321493482fd0d79027604e8d51292a2c5204ec6890f6a1dec3d68759013a5a848e9409d87ae357a04dcc771a525254586407180be006430d873c80bf007c34c801f0032001400486890f5a1ed436f870f0ef6186c30f82031a5e23746b88c8300be358c9ac82d10a0e2c6c086944b068e0d0202fc8db11b21a243db873b0f6a1dec3358b1b03ae481c3c085570b3e0b1c25e857f24d9007e00c860505e2007a01fc18f26de0eca01cc6890f5a1b7c0749043035d007e10a80198032007c01f80390cda0014004805f0d0a1eb43db87230e7607ac0388dd9019e3172038c07103ae52ac482810e80e3213c087405f8072007c01f80051262043a01fc01f007216e400c866d001216743428307246e1eb4086870f29e6082c02f8071007e5a6c83e8602807f19b434287ad0e1e53cc3db873b0e4604e401f405f800a007c00c80390b3a19b40048685060e48dc08687ad0e1e53cc10580710f6a1dec3ac805f0c4a0aa404e907d1172026c4b485571e01026e83e8b7b01ee2e4c04d85e5047e2e2204ec0090956155c5b7405f98ba2bb4a4a81d7188241f4076805f078d01c66068b49292a387483e95da80730274336807100121a143db873b0f5a1b7c00c801f000a00e45d28f5b03ae0f141c983951bc20dcc175403980720024311951918ba2fdc0eb96c2807319b400486850f6e1cec3da877b0f5a1b7c31195190c42221462e81d7079640dc1638393073e4c0c0c59317289a22842cf8039018e49c2067c395231a0a841e1409d803e0064038859d060e00243369237021a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc0818f6081ef03dc1b6826881ff187456740f780ee3d82063c02d126603e42a640a59d0e012c93380a5095e02d410340bfa04e409204fc0570ad101de00280770365026e189836326ae46f434d836722c609ca036c1db00d901de1b6800480db073c573400f801e05cc036400f800a3d8403b800f00da08bc00292910ba216bc80685d507720dcc0b5850503e6452489e809b08aa46947d3406d80ee003c002929106e605c40368f6b013e09fc7e095b480db00140b1817100ee003c002929106e602fc05c8fc104fe001403681db078a1cd439186bb018d02fe00780052d81027e6f68ad31b12076c390918c80db287c52d8fa323cd005e07f801703b62e7a007c00f017e027c002806d01ee3314a4b40f7800a33147b9406d817e05f4113806d215e04ac1bc800f062a052496b80f72589052605f800f029104ae05f822700da0bfc15f804b062a01dc1b9815481ef1a049f140bf801e01dc1b980f7062a55b405f812b09b2137c0f6802702ae05da07bc07706e6058405c822f0baa0b6c0bb80f682c3003c18a90af00ee058405c822f227e0b84095814482c309bca14888100d9051e52e882c802f29e407f8b4a801f01dc18a90af06e6005c0a3822705fe01b415f804b02c20554007853504ee010c8b74161aa96191c278957e828f403405c4017862a42bc03b8373002e051c11382ff057e01b49f5804b04ee17d429a85ef001e1f120a3c315002e18eca9c8005263e50d4aa74017a15e005c11382ff1f8201b415f8647051612fc3cd4017862a051c8578077002e11cc03b8373035a17fc18a90af279207649978d4709b626ec3c5401780ee0dcc0f38315028e17fc00281610362005c199826f20122b3c11781a0802f0c540368177002e04ac21f41b1862a42bc33d843d0f9e5624982865d0b6a4ee44dd8591032a2024016806d008a09da0d6c5ff00ee0dcc18a81612bce0f6c37c82a5235d06367528e6108f63a220bec28d02f9061e3b78f7e82fb089c18a953905ee0ada0b8c0052dc50586aee89ee82af4cbc0ec414784aa025ca9c412b817e26049bd40c7818e3612094c18d143d044629493590cb255c2080c22f0ba2197c19c4057a2be015a05dc1b118d902ae30d8f78813744f48a18451229101f69f591b680ef026c18a90af00ee02ec03e92ed07ba04a4014877f03b202ac2a0856880fb04a404d90af00ee02ec3bf807d015700a418a81d90a2a15a40b0859280fb026c85780770202577c05d802b126600a418a8923025201f408691f90efe02ac32b83e507ce04ac35181710aa215cc00281110a461d5c3ac91990eee5a948c18596825701dc080809b0efe42bc05d807d0156577c0158933025200a418a81d90ad215140c393e5245a12ca094c07d013642bc03b80bb00520c5424181d881570c549f187b121d901f603b809b215e02ec18a80ab00fa10bc1ee81ac80fb02ac03b807d013642bc05d802b0efe0c5423a84ef056a0b844dd827a815701dc04d81eb23f21dfc08080ab215e02ec015831502520b840ab841b25da1a042a381e102fa04ac208814718663fe489a96ed0c123b5a0f0c64b04f5055e04d807703d647e4208877f02ae05f408e812a82fb026c03b80790efe13e40b0c0bf02f9047608e832c82af026c03b81eb23f210443bf8fb30255051e12686210c463092095c82b05d904a68de90af01761dfc1ab8129025610e40be80b309f25872095c5ff29da098c9169246825318ec0be411d90264564228915282233c0c5be8e1f1e32513c6ae40d7a0ca0ada04dc09b20ee01dc113937f062e196c33083b90202044406b82ff1f8204a400281ff023a09cc0b8915682530014948411d8b1e07ba088c09b0207089c0f04101845a4eba04dc09b045e02e206bc1b920ea008440d409d92de403a04dc09b077201dc19e8335024a04ac18b810100fa09f413c82fb2bca09740029291020613c40dc80d723f6044440d91bb091a4e7c04e4103866a001432f85d11865040619a83170cbe01dc19e812b024a026c1dc85d10596001494893c7020206e40a34101882244ec1f583ed1db502e6002954e813b12c4859409b877201dc09784b9066e08741178319000a4a4404d84270b1230ca04dd23b0e3501de03b822d044e047404d83150d2d026e04d83b9149e445204dc077044e0ee4116822f03ce047405c809b12e209b4131959d013a05849618bd281ff07440e78e3c813b0584ace83ff2149026e04e8153020603fc0ab4077823a02e419e833502ee026c08080770cbe547c8de83b903ce09f413c82d704ba04a43aa8971149e432c89d90a52292171c2094129886e518c3218470823b047410e80b904060cdc09481f1215e0de41f98d4703b107c605c811d043a089c1168203066e08bc10687cd03e1083625883b90975080e33083310a5107c6b39837883df06ac8a3411d81720cd4330871f023a078617f8ec0831b2afc0eb8a78823b02e419a86610cbe4d1438f94de8173079c08e80af215e11b40c681e12396054c05c81e70b2207bc95b89e1119223f447c890c83df1f9c400880d0fd21f7c1be87fc83c3054c045808d1f0a293c1df87de823b07bc08e81e1062a10020f0c0050772445469293b4823b04748de95df043a08bc116820d06f104760f383b903e20cf419b811d045a198432d8319102e0f4c03195850406) (ReplayFast.packedGroup 6 0x418c44f809129921ab2187c197043e0bec2b384d4860309b4135817f1f0a03245464197913e17442ea81570b62121c05a8197081e0c020cbc5d1113e121c2d8865f0baa0bec831830f23a258ec0cb833b00d50c3e0ab80b50baa101c180c51f26120be47b042fb87c60bec2e842fdac9a2f8a17dc89f0122121c26b856b0a2e1ab217bd4c5099a1e5217acea11d5218ac75242ef82ba239422681d11c71040602a810085db095cb0183d31376215c468423b83f2003c11d42eb8df21114abe84ae8273004c09c4103abe2040a172d6e902050b8e83e810285bf4a2419742598cb2096216cc007233d0b5e99d869b0575094e6ff8e1f1c7a392c71482531ca50b3e25395e88587149c1fd8f1e857b202c61541f18af207c215ac65d20d21f32155c2ab26dd0ab65aa842f1e3d0aae90489b884cf19fc1334233863e08ca054ca3d153604dc66f80a90882287a01fd345007e4ff2153d13f2c361a4a0d9c67d03664f3210bc11f2426085a0d9c2570f7905c66a381b302e10a9602f8156854333f4abe85ce8533173c2e8805518550a5674e85791d050a461fc840d1015091633e8244850f2ec408f8f14850b3c4408f8bac8507310c08f8aee84f3141c2798fc284e33f1481382a7205509a6a508cc084cf0c7cb1542659fba162212ed3e30915096632e86611fd9095618f80f90499094e33784230afa26b20f5c1eb005906ee0dd8f7e849b095c97c419f833e4ad2123c14f1f7e3f8c12c8d10848b4be407c95d284870c74920422d8a1208b4121945509e63c7a121c509045a533418d8038847f1914259423989be191a119c5132d7d07feb2c81ff2c0508be96b96d4845b142483a84f31e3e127a113c7cd060108967d280c31fe1087612894308433188c5f64217831e231210ac3cb0ac6166a0d6ce21035a48ac715420d8c362fda0f8c57d170104ee0078157027600346668edd000a001c0ab813b001a38245b58ecd03ae199c95396cf0aae1eb46d7831b041a30b40f882a905562a5c1b88fd92b664202108c7ad0f6e1c3c391873b0031003600680050276055c30e94df174a3d6c3a581d700125b3c6f0831b041900360ab813b0019012e02582f88277001409d831b0c42001c0ab861b29be3b447068b6f1dce08360eb8667254e4ac42ab87ad07260ba436f838b057e062c3ea413b8c42186c773861b0c42001400392a70f6e1cec09d42078c425a5410380070c36058475842078c362dba101c11f065e172429041f18dbe074408a81af855a06ba0f7c6230c422ef20f6c3712dbd07ae011826483cb00a43d240638a16018a084c08d021103d60078bfe80b7016c07a41e1801e47820ecc5730b2906e604680910ad906ce0b785091a8e13cc32a4157a86a040a0a3c82f0ee904c633f81510a26455a025c04b028d040e0ab82db0012040c43886830f6a1dec09881b903660f9c0ec8ed51dc6398c21195491a8e3b2a0ecc61d093a39445d9842d1ed106ce43886830f6a1dec0dc87b70e761ecc39881b31dce3b547718e1112ee25e45b98e630c3e117c00f8781240e155c0e19282836718747bd8ea7230a3da209dce0d16de3b448f38db282630bc40078009020621c40ab82db2c0202742e885d50d061eac8f487b30e921eb4391840f114e04c41f18071031606ccafa4131878e04ec0ec8130827704ec30e8625189a3d3c6294071832a01c20ecc61f184e183c61741319dbe3b247a78ebe8207040c178901c82070bc4002800902ae0b6cb00810302e21752081c16f2daa076408184ab0af204c20ecc10309561874312857918a506e67618f2b1c5639fc1c88b8a8197032c71341b3873645144fa919f0c2616720d8c50103c9055e1788156835b596c659419d8a6e17420abc00f001252cc57b816102ae05f630f94d882ef00240b9c371226905c628383fb0a7601ee20783fb00f505ae283935900ba3f7429d813282c7003c57b4161823e23ac80b868282af53d457640c381864b720a4d56d0d82191a0a3c0d72afe02cc14c4135a2220e2a098cc290c3e3b22092c51b2965043e3d880f2815b02b462e41038d121ed425583c70ef616640ed8781107a284a07bc023004a16da079d1b925dd02be32f901e813f043487a409b83ae5b8203bcf5d174e075c722400f813e01dc8578315001e3f9c1b6825725f2489c4d780f9043a08b448b8103028d01de04f80f30cf6003c1b6831304ae0d8c03b846d013e0c4c33d836d04ae4be40a88469013604c47f44077813e03cc007836d04ae50547f3807726ae11a40578855111e24244fd81e311a903ce07b809f021e003c189867d04ae03cc6c5863508da0eec49482e50bf9043e07b809f001e0c4c33e825725f23e54ae94101809e0be207bc36d001d027e08090af001e26bc116821d062a027c615867f0ec63f9c07b802f12c6243c87640b1897e191a04fc00f06da04047f380f7135e08b410e9227062a42bc0a391cf209a03ec0588483013d04060078fe700ee0404117954e8203003c7f380772a9e003c080814901ee0c4c1b68fe700ee1744b0d86570b62026c8ca8253026a0494087869f037206742368156826b04d407c83bb2c1d04060078fe706da04020a4c00f01ee05847f3814882c308bc1ae4157a1ae2422080c0770202553a0aac2e92985052603b954e8257098c1b04103a09a11b44d340f781ee)) (q (ReplayFast.packedGroup 6 0x325209ad6d9026a4404b6c90c1229d04d66ed80072db236746eb81351b8a0a84a944135adb2376c17288fd2c2e079435640eb834a064206dd35502ad0036247800c80830134020401f949a007c52540b98a860012059ca1114fe058451f4097abc61742048c31b0269015e1878c88809b024400780970166005418d882d009a1594035404d812e024405990df00ae12bc25a8645097e1a8c026955513cd02ce86f8091048e0a9c05c4097801e015c04881b921d9015e04890df012e0fdc123840b100e003cb5c81b901663fa402b40b3812e437c1fb84090816003c0dc8091048e00b411f84bf051e03aa04bc09121be091c1538189012e02cc0278147096502ce04b8189001e024412390df054e08ec2598c670d46036406d80b30c8e56bc10e826300560c8412884772a720cfc1aa82ef2b95098e04881890476319c25980db21be091c15386472b5e24a405a904d05da02e211dc09721be024412382a7028f12fc075c9e70171025e0c490df0122091c153809704c608ec13d84f1059e105c29c838707b203ac0a3427b8966319c35180db04ed098e04b801500aa012490882768313003c048824721be0a9c24181b900d600546898189105908fe0488c672b5e08fa075c09101d6319c14980b32a624f4ca9c40eb81d6457a123c027050106e6048806b21be12040dc8592847f13d4a8684b28373143c2418d13100e4ee433f89ee83130c6c05c418783ae30020c1c063136903ae9e980b88123024486f823f014603ac0ca824704f61b0415b81870b66060a0c3c09121be08fc05081b904f6229405180eb25fa164c0ca8187124618ec2fd8806830f003c123809121be08fc0dc827b0d820adc05180eb0b26065410d8f8d05a2418436082b704360b4405088a513ce001405581e90ae60c8c1c9818705ce098c13081890629061e00283110c5218fc25783e71b9a061c34687c30f921d643bd852319620c5c3c083a11641061e002818686470014105832309c612bc1f38dcd030e00141058d810f861f2438787590ef6148c65883170f021b8c58342d185a20992191c00501560c440c38d8128121f0c67f90a71ae90c5618a903484f70bfc0dc84df09da191a123c09121be08fc0dc80a105160ac484480b081d715bc3308f8b2099024617f80eb090602447c68179857e0adc051828d005903ae0dc83e1090612042b28091004e004c191851f071e1f94360828b014213d415f85bb13da05e42c988270cfe054407585cd01e609bc131952682f3004c013851f13da079c95f83230026009c28f89ed03ce164c5e588270cfe05e42e680f3048e40b20dcc27b299206e42b48515047e028c0f54317a05233fa11fc4b3047e0c5c25f427b801e01aa10ec6a304f6087413e414183ba27342cf401f8b3a050400492a70f5646643d987490cce00142ce87e3069a186c52290c10456055c0818a47147e18ac68585e7003e15cc20e834914810d362d285a7148a430452343438f1e3c321a0cf03000a0ce678283391b723c0478180071306199c95387b30f56434430e874923323aac1a08eff0b4e18ac68582d90bce15cc1c9841d27de0d0c1a4d46f054d0d0ea858c3b13063bb4775860f032a308c7334341800e4a9c18d950b1876260c33e9435279a16b47078223121e0a6428b8eed27be3bd219cc3391c2e3c0478180071e0a514419ec61306770e6c16c4339801e335a19bcacf1e2a045c5d84335870a5752179c2f30a661c0a18cc5ad28e90bbe004954e817b02f450842858bda191a13ac0070f7d073613a8cb482ab0bbc0e640bb83ae1cec37383cb02aa521a055c319001e34341428e4b175a3d8c0eb80bb01563c444be82ff04560f9c15f80932782194c4734319815602ecb75831884db1b8437291e50e7209b4197433186365b6a196c5810e010c66770861d1ef10c5e14582ba83a3074415540ab81563dba18ac00519bd0c4633b866f1b110c3e590811f1ab90c06007859c84e3003cb4a40bf84e202fa17dc015128d0bde1418bcc84db0aa41e5425f9e52001211bc70f0eb208da062c7590e1e080a04ac0c51be6025473f42378656194c4254095812a39e412f8095106e08dc34787cb0e760f145a981d71ce908de11b8d9b07260e8469c826d07820c6c04a8e7d000e44240cb8b530f5a1b7c2b983270716062c0768ff32d723992136c3a11a72025441b8e7d000e2d4c2ab8e74846f025441b839b04da08dc347426d812a39e412fc62b1cf508de3e5801916a507061cd86072d9e5144311919f0f7e1a9406881b7117503160078cb6812b4c940d985ad28a634e411b8e7f0ce639ec3148c17012a366c9c883a721910256a1a820b279a0f9c69c8b53012a4404732800f196e0c1c0624095982e2d4ca1a93cd1cae53e404a825f1cca003c65b926b0381097e9e689432c2e08dc31c91791cae39ec37b80711ce611ec73e8009200508de0078cb71cfa002411b930b1cee3ca48228d38846f39ec10594350c3639da00cc73b0e2e1cac00c41978d0a4a9c3348ea28153227c245889f05ee02a4b7b86468153227c17d9063032e02a412f848709b20d420c1c237044600b2054c2ff061e065c17d8311062a060c054841a83074bd497f889f05ee02a4243800508660c02054d2ff25ea003c320954b04da09ac0f481831f0a00140544315a5fe5842188c19705f6) (q (ReplayFast.packedGroup 6 0x38405f82ac807300e402e8b5500b2141c71f894107a601ca01cc05d029e141c96b92e90a52102c01c40e181ee198a02ed3590a0e149c02e80e080f719fc0a88233066a0daa01cc15b014e19fc283854f27a20f4cae6801b8a0e006c01c40598456056c02c815100f6175202cc0a727aa016429b40e1801e006c09940a7a5d20c7c070831d105e0c6c32f867f0b0e038418e831f01ca022c01683d307ee141c053867f142a1522072c31b063a0be4115831d06360be4189831f01ca07d47c682ff07e64ea415d40e58a0e060c8f582f9236605d2070c31d06360402063c26f025503069f580e100fd006e063801b001e04dc20180c0802f005c09440c78272054433f86a103ca031c13580e4818f04e40638151063e19fcb1340c782a219fc35081e5001e144c18f80c7207e0a12063c67f005200840098027018e054435084db03ca04e400d831f026e05140b88590828b144c010802710a223a415d85ed05ba02c209cc01b0a26054418f867f001e04dc350816b04aa17b409c91a5285104e6007813702d6054433f86a1005200840098027018e136c12b814481cb144c18f86c904cd006e013802100523c7c00d91d102720394a1a81e481cb004c01080270475006e00d80c10b9a5692060c1510042009c0098fe3005d006e1b8815104ce00a400989f3004e008433f86a1018e136c100801b0182039413e423b852217346154223800e1a2210ec52f00923e6a0fdc19903f5026629888890afa0262089d1b72afa044a109c21311d10856950803e814b099405240998aea2e5a036c06d140e28a40eb8a3480db01b404c8ada80ab01540f041878682061c5704213804e00841a9813883a3462c294419f833e54d20e6c00f06e9071e003868480fb01f430d8009254e1edc39d81c714ce28648f38a72838f186c007800903a21c3c30f807d03fa007c51b8a272536428c105810d038e499203ec00f0426013430d81d10c3e1d6403e8a37039a02f45179265137102f6026826521ea102402080a527c243b203ec213009a186c004807d156615e495391090f5e1844002831b2a7d01f610982ff045625f401a9435057e0fe405e8771207e01f2109c61d0c3607443878009042604ec54b87f51426082c111800f003e4a9ca4a904506521eac5488a53060a466415a8e0f153218ac6858ac10ae65ae454a41d18cce48ca0e6c61f146502f605e8a8a83735ba40ab40bd801e007c5468a8f14da284400492a70c3a29f43db873b0f6a1dec3d591990fe21fb41088a61009a2a0c54280bd240e2b041d282148083010423c4197822e07420bdd49d0849040ea1a8102817f0dc4121407d889201f2059c51102f501d60dc8189017e07341f3821d081201d411580b316be39bc6ff811f009a0bfc7498e89057e075c27f8093278102ce10e8075218208ac102840907f2001c0cb87ab2332514c026890b05fe08ec32e8771057e12b432386292112508c9e580ec80eb21bc10e8409081a0fe40f9831b009a0a9c03a8319036501d611d807502a2052c0594075800e065c3d5919900ea19a411d823d0c5639b4a4a8b5c847b009c346857301da46bc15e41cd8312073410ec2f1078d07360c481b9017e0c9c0e685af2c3601044be90ec839b173c0c440b3864e02540e68007032e1ed43bd87ad0eb202cc9fa83391be2076c9ae41cd9d263aa46ff8e6f151a09a48b641c7a86a0b8a05fc1fd017e4f342ea820b03e600240cb87ad0e1e4a6c6d1861f17d102fe0fe83c7017e173410583e703fa071c11d81cd0bbe0024ac8861f1b4502fe1f3913f03fa0a5c1939435078e123cb0d840904760874174823d09ea12b431f80bf06e2073414e829f000e0bd20e6cbe915ba501460a40bf839a04dc0f3878b00fe40d47e280bf1f0e0d6480480c2847b586c2e886570cbe50d40fe86472b5e319c90082a30d62126211dcea916c25254738421d843a2d6c59c8b5f164e19bc1cd80090d49087610e823b1b4a52546cc423b80ea19bc1cd82111db2064417a421d9bfe52546f841fda27e08ac4be890b05fe0be44c98302837300146a04191800e4a9a0c4c189000a3a6a0c4ce9d0322367c74d8667000e1a140c487ad0f560e4c3b4919927de062c7468e991d3a0edc0268e83052a156c3088ac0832306441bb8e9d1d360b2c33380070d0a1edc5ac80191bf106460078cba8313001c6fc8e8d1d3a199c5ac81d72651051e0b0834081231674a23809119f643040a340918122002467f409199fe00142eb8cff28061eac8cc87b30e923404654859d0c5617a4685861d0676467c11e8ccb007e0e4c02680910cfe17c20a3c435178903ae825910d1f7640148a480eb216d00feb6c8ddb026a00fc081822b031100fe01f81471a3900fe6ed803f0682003c64a81911baa06e40fe87ac8323064409a949d2dad06460038dd70cd21a143d6870f007e0d040078c950322082c197811f165d06460078c95007e0d0409a81912be237540fec0c5165d06466d68157274500fe01f81912db106e600392a71bb9064609a8ddb000e003c64a898705b6375c105866905bd00fe0078c95026a23f40c88dd5007e29920c8c10d026a50049d3418997e2187c6ec4135965e376c09a8341001e00240b08c94826b376cb6c8d9d001e325409a8d1d0cda051c6eb86090d061eb438784a303fa0b8a0a3c00f08d6) (ReplayFast.packedGroup 6 0xe404a94b10afa539c9ae80870b2e21ec16981d5028902be33382230f5646643d6870f000e4a6ca0b9451067605c4107832c81530b1c06a8144814b0f3c0f98099801e004204bc15f0b39024e04881471731017eb3880db00be0b8c20480a480d72cd430f8ad8809f026444481f1171500d6007800a804b1c3cb1e401183fa002e012800b002243044be82ff04560afc81f82390291009632f94528023023c0088025016e439c01a400b801601ac262831b21ce0a642d7865d12fa0bfc11582bf009e07ac0a893d080d7002c26290c112fa242c17f94530456077c32e86570b5e03d415b82bf0ee20a2c0278553077a13da01ac3bd08ed002ea298035001616b4035897d05e20bfc11583e70d32013410282bf03d240fc2ca800904a606ac975406b8cbe002c1c5818b012225f417882ff04560f9c34c804d057e0d040498f1b0ebe1b9c9938b8d173e2e842ec8b82801702bc4c080b50726197c988865d00d615a4058864109a6137406e81e9001606ac8ba8106801718a4005800705b202ec262812922fa07642f880970151002e071800705b2002a071c1ab002e42d206ec4d3016a33cc11585d526120afa058c06b015e02c426792788163138427682f0815f197c98885ad0cae197403584c52ada54cc2b486c10c8e03b41da854301621fcc06e80e3057e17347d980ae81db001417080ec8213088c0c941079bfe3a4c5af8ea909120252078c7252872132c1d083070e761c5c35483c3078a53cc8ea80d1036e05aa037c9db00de4eb41158e1880df0d04710806f0afa384c2bc8e150ae6387c07893ad000a386433f81572be2013409e92ff279d01be17f8e1f01e2386c710866f068201bc35540f19c3a220c30d96c88153051c5c140978aea051c04c4061836643044c3806104461eb438785ad01e2082c1948653293a1d649e683e7024901862d68061268a06ca030c17b001e001c11180910f5a1d640c193cd0b5a025c12d867d0f5646642ce818d253a349c1c986290152471c03085fd24ea04249f88106831b1874663418399da0d14670408181024b820bac08105e505c604081c080b7020402d416b8102507a0a2c0810d7904e604086c682670204940412b810249ca075c08b01d504a615a82c30a510486763861d1e8d0466aa68c510c3e3d1a087cb93292a3be2080c6850f5a1c3c087832f013e0402087c6850f5a1c3c94d8b2d292a36da080c0090d0a1eb4387929b1b9e18746d540ff8456040a05dcf5701fe02ec62b40ff8c3e3d5205dc00f19ee02ec5cb94951df650ec11582a4817738d47ab800f156e33dc7a181db172e045429f864d1ade001c34480e90f6e082c15480bb18ad03f608c823681e34a940ab401f94f22b3c0d080f1001e007c55f80ff1536287c0f396eb154a04dc88240ed8356438405540af81da163c8be917100120632044c333026e173417d8051026603ec97291f31fba03f404484030b9a1024137826b04c216e43e681cd03ce0cfc60d9287024202a4003856f015e06ac2c796288113100c33d81e50399021e0e485830b31021633381c90b062282041c661060a0cac0868589299a201a040c0810c360404087800913961a243d686df01050206080810f000a02044ff81910f5a1b7c4e58083a6322132040c101001202043c487af0d11020608080050256211404281290202001433e80090112020c04385ad286a096c09c831b0102097487b900305664c7a09cc10100120224043873f21ee0eec05440818b5a025c9e694350202001433e800901020224043831b1c1e1ec4837895508f207e487b408582020014095884501020214044808702721684324864f0ca2071c3d6870f0e461da40a294350416025c2d9855d11a20e04194816b009a255444b416b801e22a20a2c10f010a022404389e92b32240402689b324fa157c4c4894b134104e608080050256211404480870c3218a409c89e9028a1eb40c84145821e021404480870e461da44fa8901009a26cc9a089c08273097c080412b8202043c04480870cd2493c0e387ad0dbe274c98c8858825318744b64041913e0102087c829125e043c30f8866821f043c007889d010e021409c85f311da013448d8129122a04ac0808039123e4c5448c4139841604e4492861b125d04e6087800f113a0404a4a96e9122904ae00281008253021404480830f39043e497861d1225040649a8853139e4c6436e91ef020204a44db410190a624d44e793190dba4a3408781008253021404493411405043ea10800f11790406483804d12e618744fc40f7801e3292079c41f08fd03960d487672409038610a8090815f01d4660407b80724ba420192d700f5029e01c807b800a0ec2039c02d100e3e2a02cc1fb005900e601c80a700b2006c974867f0a0e46e40878fbf02a2243c02ec00f03e9006e00d805d00720164053867f0a0e4f54087800f2c1214b200dc0390452029c070802100e6006c9744073814e4f5433f80390a0e46e403980e104ae05441b580210a5a02bc03d80e5032a0b5c1dd84ad2c3903960a880210cfe11940cd89e7097e12cc050843d0a85038603980a71fd24624322817480e7141c053939900b21054974405d814e0174b6a8b550a0e1b24a69405d96aa053c01c8059014e19fc2838fbf085e03ca01cc059014e19fc283805d029e4ba401c8fbf26b2)))) (q (q (ReplayFast.packedGroup 6 0x14027817727d5016e01a8271064e013c00282230f5a1d6403a800d2a7a1c8c0038e870b1201bc05a82b904fe186c02d94511b7d0006b188000809f02b40028035009e082c17f810a809f00d405c80a3011602b40218271064e001411187ad0e1e186c94d87412d360ca418d804d0ca6013c33f814f016604c40cc8072809f0034002831b008609c419382230f6a1dec3d68759009e4d3c0d68bb30f023da2027c04304e2001411187ad0eb21c3c02782031dd63c5a05cc005000e088c3d6827109e212dc1f3904704161ca401a40b585fe00d2057d5c30992120405c40ad808609c41938137000a001c0f3861b255e5a4c81140818102034c45040778ad20032033c66b036100d6007800504461edc39d80ad0c46019c01a8bb901aa2f3a01ac0ad000a019c3118007006a2b6c4078af128a20cf4057403580ce02b401a8621019e010c03a8ebd000a088c3db873b0f6a1dec311801903ae481c3c08891079602d41cc8397097a13a409540678c46019c1064035800a088c3d687590e1e02b431180670c3601dc01a8ad904062eda01ac005015a188c03382230f5a186c03b870f006a2bc4b1e8bce806b0014056862300ce088c30d80770f6e1cec01a8bb901ab479c56a4035800a088c3d6870f0c460c2494d80c5006a2b6a067c0050276082c11187ad0e1e019c311818103dd02b631185b9015902f6164812a816f1eac8f491990f5a1da47698585016e0b4c91c40b78a0216f491480f3230d019e2dc94df009a003400282230f6a1dec2dc8623015a3af4a8c861b03ae4dbc639405d83da00be002814f005e0dc412682570636568434d853d24ad00be00280bd00ba10cc0678067063602dc06c80df01ce00bc14d867f000e05741b880c71f1a243c9f184910449031e102813a80cf125406a83bb017a00140078067018e04ec10281e8818f3e4433f814f06e20d9487880c70309035624a83bb29020012067c0bf0009017602e80bd801e019c00282230f5a1b7c0e280bd0ae6511400680d5019e036c2bc809106722e6408f81ae81b75a2c68440d584461eb43ac862301aa15e45788bcf2dca311206ac62304461eb43ac870f01220ce41018ae6817b071400280670179033e5ba8ae8817b001ca0c8091028e1b4c0494067800a053c33f80390a0e455c0b7806704f20924117813a80ef01bc5df8877188a02bc10c40159c8a02f4aa780151eee2e9c06e8f3101aa00340678f5d2cd635ec03b867101b60394071c18b27de0e4c9c340dd81aa00345d38f771eba119c03b897f1af600e4785811f0555036e6f180d5001a3ddc5d380772d89035606a804d07610356aa98f771bc602f400a8077220d020e0c7800c802b3d745d3811f1e16043400a870d0e2a47bc3bd936d001a4d640cf8f30802b2e9c08f8f0b021a4db45d381d7001a00546f1818f03ee3dda00ac3b1174e047c7858115158e278c041801481a3226413694868197013400640bd801e341a029c52500a5027e065876501a238a400282230f5a1c3c0078ca5017a29c4152820b013e0cba068c00f194a2cfc714949500dd02f659f80bd1c5648743d6870f00de045c3ac851d0ca60cac07b40bd967e00140078007194a0454074820b03721d9205dc09514ad02de87385430661029693a858d0f81018e7cc8f8080b733845bf94a31b8100f603187ab0f6e466438c89ab0fae00f4183866d06961ceca52919b0742492447780f12aea475426582c9036e178412080d10266016c9894063a43a4a2a02fd29b061200d201fd2a70f6e1cec3d591990f5a1c8cb4394512d9e505c959833b037a0b3406884cb0df900d63db873b0f5a1c8cae392b313225662019c3930d6100561a98027002a018c0b481d100e500360068e33001e329c5a0949500de001471880090c3a187c30d8e07180a38b401c805122020b94019820b02010036007800d01222e347a08005044602ec108803f006a52541a040359e7e003c30e8ec500a23ada006c05f006a00346e8800f1ea6002c85e405f8eda00d6052800d001e02dc06a800b0082017c028810f006a2b9202fc05f006a3ba202fcb930c3a2d9a028c00b008202f420490f5025a43b201ac5b9001e525430f8c39006a102487a90ed00a2017a06acdcf0c3e07f45f740b7814a046405d8009000a02dc30d8b93021e075c01c8797283102de00282230f6a1dec5c781d7292a3bdc01c935d1e390296006800f19261674052861b001633c2006c00f001a2bf467a81d700125b3c05d400d801a082c94d870f0e6a02dc5ca91e7017502de94d87170f6e088c002400d801a1db40078f530c3e004462a400d801a04ec05b85b92be250d40048075021202eca9587b700320e6cb6783ab21fe1cec41a8b910786072c0ee862b0592189c09c40b7800a02dc41a8b8f0c4602ec30d80ae816f088c10880ba816b00143668222814b10d45e14065abe213c4a4e8064806b18746148dab006a3b1a02ac05504461eac8cc87af063602948bd80b127be54fc56084a90c22124c75f40b1ab4e5aa476e40a5aa2e048202ac13b014e141c33f81e100aa0aba04ac33f0009021e0078d0880eb025404380a5067e003c058861f00ea2eea058c0750b39029600280a4812b021c04c8188810f0294002800f04461eb43d587b523321dec215848f0982186c4a98e911d4e16745ae80c51cda) (ReplayFast.packedGroup 6 0x62c30e803b034d00ae00980010685007601380990066003c0008097003a003c00080da803b0014004801d04461eb438780270026003c0008b99005e00d200ec22300260004a4a802b25b62cc4026831b003900ce0138099004e00cc000800505fe38641b880071e1a261403a83412a5600f401f839306624b8a01fc0070cce009c14d82d904ea4ca4352858303ba02f201ec001000a001c03a8f0d2a56088c3da877b130a3bbca58935d02ea43f2019c02701fe000470c8f0d0cce2614224815d068200cc111805d0f6a3bbc784861d0ef6349c2be94b126ba18c48ec81b5010100ce000802701fe3c34009803d1aad009e0048013000a088c3d6870f0eb200cc01f820b008a009c1f383290ca6146a022c2230f5a1c3c01f820b0026003c374832e804f001411187ad0e1e004c01f820b2536009c118803306e20cbc08f9121001e01ac020912d092e0114876817c808b43b456f403f804e1754019803f04461eb43ac801307ce503c2f1804502e62aa403e8aae808b009c0ab810300660f9c031800d04461eb43ac851b09f650fc148840d286a4f4c052962f114d00fe0198013007e187ca4a8af0807f004c019878f02e62b42019d4790682088c3da877b002652cc01f861f00de00cc6df804d16f61e34006403f844601bca5983410f6e1cec3da877b29f6061c8f3936f01962fb200ec01d001900ce3d6870f00bd009e007813e8027004c013800f1a09009e14d800f0002004c58088b1007e00242ce8cab0c3a009c03a8001001e32ac95387b70e761ed43bd8b011162199c04896a302820214a9593dd0dd60e8c095402780124a9c0078449004e0242009c099007e003c00282230f6e1cec2ce952d0c3e2bdc5df80910066004c065403f801e16746a680010132021a016c0011e1a01bc66c802d16ed00d608f80e08067167430f952d176e2ee48f38bce805f002418d8001254e003c049861d00723b34791804d27be0032016c2111b7500ae95387ab23321eb43918001168a58d419d839b282e2e14309946906fe15cc820800c80530024000942501625644b694013a43a1ed43bd87ad0ed21d640e940018c420004009861b1c19004e00980010b7202c2009c0090002004c2dc8035014e4a9c3da877b0c363afc768857d0f022dba009c0130009009e3db873b0f6a1dec0eb8781085a0f141e584bd038602a2009c00f040e000600282230f5a1ed43ac877b009e01d40008013009a0034a9e833900de186c78b878d16f5004e0008035000a439c00382230f5a09c400983e7208e082c05a83f702f20adc027861b007201d424785b9009a003401380290a1a088c3db873b07260e141e296e7087500a6145828d08160c6c873879f01f63e6a013d697016e389a009c03500020014009803500020014873827104461eb4013820b0e8204342c493670a5a3a1c28680a300b1009e01a8001000a439c15f82b701460a343e6852680270c6c873802701460284158838f0026462c257852d015e0b52013c645096d004e4f384be8003009c30d80130002013c1388327000a088c3d6870f006a16e483a8b35109e2e2494d92a10072082c95780bf029a427c2db82bc804f186c138800504461eb43db8035004e00e406280291e2d009e138861b0026001411187ad0e1e001c01a829b1b9626a494d820f013e00fc79c40138c36009c0098bb2804f004c00282230f5a09c43878007006a0a6c30d8b3525362124107803f1691004e00282230f5a1d64027807513fa000413887b50ef61c3c36f87b70026186c0148509004e04349508d93068e04d2014c05b1b7d009e9b680008027004c30d8dea8027186c00282230f5a013c03a875913fa001411187ad0e1e09c4950810d00024db478b400184e2001411187ad0e1e1eac0068013253600042e080668003001411187ad002600d43ac804f00ea0034a9e8001004e001401a803904e2088c3db802900321d3a014c005006a00e43534001800a088c3d6870f04e2004c950810d00021d640278075001a54f42dc8029022a00ac5538ef306e2053c017817e8057001411187ad04e2004c0068759009e01d4a9e805b0f6d00a601a80278c362dec01c8b88802700d40028223002600e4006804f00ea123c30d8dcb016e37aa000c005006a088c3d682710002043400387410416013c010c04502e60302009c00504461eb43ac804f00ea0034a9e861b1b7d000602785b90002004c014802b082e00849f58e86804300ac00282230f5a1d640278075001a54f41388001005216e4009841700d21ecc398870f000e008427184630c36172494d8dbe80430c7c01480130042009c03a8371029609342db82bd08860472015c0010042009c10e400180d20034027807504e2001411187b30e621eb400380350b7200041f380490c36411c016802b082e00e423082710416013c03a8005006a00cc6e58423213e379a019c24f063a082c11187ad0e461c3c3d592a1008e08242d0865700ce2e2408a818f155e00cc4c64047883a09fc1449321031e2e2421181ff175500b600282230f5a09c430d8759009e01d4006953d0f6e011c0168f1716f6016e00c806e805b088c3d98731000e1624016846309c64622023c9051b7e16240164001800a088c3d68759009e01d4006953d04e21c3c01a805b0416011c10d861b253600046df405b80b6)) (q (ReplayFast.packedGroup 6 0x260018001001200fc013400980f2011401f8037006a085c02a40038012004c30f800f0022006c01b801d006a000c02a40098026187c0058037003a00d40178055003200f40224003823e03bc013801500b500060018045064e000400b8057001200ac01d80150041005e0228003002e01148fe870f0e6a00fc02a802f00663d3401a4001808a000c0008017807e01a2000c31b008a000c01f8055006e00bc019801f006a005c00c935307260f1439a870f0eb2031419785210002082ca6e401f806601541b88017803e073c01b805d006a03f436a87350eee059c0a0920d297a10b4a7e81bf074612f4095400380624d6428380030046149c04481e7002e4272011d2e907f6049c09794130006004404e86ac8007000c01c819c8007000c966812d008e008c2d8802c8047000c02192cd25d20fec096812f01f2141c011808d1fa2151402093468047000c02192cd25d20fec096804701f200b40118073000900b697483fb0346023c02f862501ae00b2023c04306ba0142021c00302a603e408292e88073010c03d80048007000ca0980390009000e01c8002808b003c00d400d8a1e003200dc0130c3e186c00d8011000100fe30f8012807b047c90a401980aa075c019400b801e004c00580188063006400940298026004400cc61b0001004e01f8031002605b40084013807e019c02c8031009e004c00c804d001a011403080530092075c0238039007a19c428080e30ab10066009804f0052014c007859d00321f2c018803f009e004c02280492c6a011c01c803c80cf1884000403180a6013c018803f008a075c002800f0b3a034408690f500050126022804f0026513c030807f00d500fe03e800d007e00140268029008a0124027801300a6479c39a870f2c7a0c0201fc07d001a00fc0fe804d05e100fe027804500a6075c033807d001a0124009803f0002018c026802920ea479cb3a87350e7200f436f80c50ef6143c2ce822100ea0d1a033c047001e1674022804f0026014c033952e80ff004c027944f0ae6013409e80290316026a03ec0130aaa0184022804f00a6075c03f807d008d01fe027897f002501f602280130092014c0cb801f009e075c155810d00ce591c2ce401583ae0342000c001002901e6000952280af000402b401f8002007a00bc001002d01d6000833680e3000417b406f80020bf2036c001015501ae00081ba80d30004141406780020a1a031c00107610186000946480bf00044ba405d8002222a02dc0011b2901660008ee480ab0004577405380022ec2027c0011c9d01260008f14808f00046c2404580023d9a01fc00113f500f60008f368077000469a40378002310a01ac00118bd00ce0008c0e80630004638402f800231d2016c001111d00ae0008d74805300046f4402780022fe2010c00117c500760008c4e803700045e6401380023dfa004c0011641001e34c800580023d82001d54f0003004c000813b2dd217e40bb800480030014003800102e600aa000c013001243340048001003a53e400282230f5647a43d6870f000e082c00984030b9a01d4001832f06520c1400d81e727aa01849b69005216e003403681a5113605547a7862516c9006e00e8001013a004c20180050b9a082c11187ad0e1e000c1948305000e0dc49ea80612afa000400e94f91fe2002481c815d061a0cbc03a9617067e087cb0985190f9a1ab40a592bf20ba006c8508433245a125482480790191006e0d281230f25000e00e80028013007400282230f5a1c3c105810d065e000e0b180018042004c00d813b0452086c0048003044e0084009801b0276086c0048003006e0034013822b014e00044218903134641544e140038042079c000801b027608ac20982ff0892025414d90a1212a0984137908f1f260b1416080cd0005009e00290e70042006c09d8229043608ac009800f00aa351c03883248043008400d813b0456082c00780288043006c09d822b0002004c00282230f6a1dec03a800f00aa5ae48bd8573107a16645b581d71c11006e0028007226a00840098043000a006c01382290436001c19f800f04c209ac137802d2b9623dc30080eb1f3500b601381e6805700042098158804f004c00280210456086c1b8800106a602340b7884321ce240c04190788043004c002802704ae056c010840b07ee202c063801d000e010c00d800f005600b4017803111ee3ea41c981e3006600041748485023629ca019c25704ed00c600980050086009c12b8110805f09641228528805b00ac0098005004e095c0ad802108160fdc405801d00860a6c0ae837106a6084c12592f904e613cc116949911a6014c018402b80260014013815b0042102c1fb80c70086006c03f824b2c31009e00980210816031c00280070086009c0b9807e804f004c021800500360bac14d80270026010c002801b0816001c247829b00ea003c08991351f7640fc0f390050186059447b811a804f004c0028007008601d4247815d06e2032481f82248043004c0028021008642fc29340218026010c002801b05d6001c03a852f00423eca00ec6990027004c04c802680270074009800100562a7c05d8a19000e0582015c02b00261e3c3338001001e01bc00e801327b602545bb8d57039e001c1119329246e1eb43db802d07260c2c36f870f0e764fbc19783cb1e12) (q (ReplayFast.packedGroup 1 0x26402283270006019400080790012004c30f8037004e01c402a80250f860034036943509864f32006c62b0bae00340008d0b275615cc037952500ed) (ReplayFast.packedGroup 0 0x3c0148031000e000400280010016018c2628011046a012c0a140018062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34750 : (runProg 6 (evenMask 217) (s34750,get4 s34750 0) p34750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s34750 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u112 112),Z7021,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z4730 u124 124) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,(R Z5237 u96 96),Z1751,Z1751⟩,⟨(R Z2663 u116 116),(R (R Z5597 u96 96) u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,Z4232,(R Z7401 u28 28),Z194⟩,⟨Z1032,Z4840,Z1032,Z1032⟩,⟨Z1899,(R Z5320 u112 112),Z1899,Z1899⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z5680 u112 112),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4399,(R Z7696 u28 28),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R Z4946 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2095 57),(R (R Z5402 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3525,(R (R Z5770 u112 112) u117 117),Z3525,Z3525⟩⟩,⟨⟨(R Z594 u108 108),(R Z4563 u112 112),(R (R (R Z7851 u44 44) u108 108) u116 116),(R Z594 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5021 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,(R Z5501 u124 124),Z2409,Z2409⟩,⟨Z3789,(R (R Z6727 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4065 u78 78),(R (R Z7078 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z895,(R (R Z4750 u78 78) u127 127),Z895,Z895⟩,⟨Z1768,(R Z5256 u124 124),Z1768,Z1768⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z5616 u96 96) u127 127),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z289,Z4269,(R (R Z7451 u28 28) u116 116),Z289⟩,⟨(R u54 Z1080 54),Z4863,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u54 Z1940 54),(R Z5341 u96 96),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3323,(R Z5700 u124 124),Z3323,Z3323⟩⟩,⟨⟨Z460,(R Z4445 u96 96),(R (R Z7746 u28 28) u116 116),Z460⟩,⟨(R u121 Z1279 121),(R (R Z4964 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5426,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3589,(R Z5794 u124 124),Z3589,Z3589⟩⟩,⟨⟨Z654,Z4599,Z654,Z654⟩,⟨Z1560,(R (R (R Z5041 u78 78) u112 112) u127 127),Z1560,Z1560⟩,⟨Z2507,Z5527,Z2507,Z2507⟩,⟨Z3835,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4099 u78 78),Z7151,(R u1 Z45 1)⟩,⟨Z932,Z4790,Z932,Z932⟩,⟨Z1814,(R Z5273 u117 117),Z1814,Z1814⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z5638 u96 96),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4310 u127 127),(R Z7510 u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,(R (R Z4888 u112 112) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z5361 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3385,(R Z5723 u124 124),Z3385,Z3385⟩⟩,⟨⟨Z499,Z4478,(R Z7785 u116 116),Z499⟩,⟨Z1355,(R (R Z4983 u78 78) u96 96),Z1355,Z1355⟩,⟨Z2232,(R Z5452 u124 124),Z2232,Z2232⟩,⟨Z3644,(R (R Z5821 u112 112) u124 124),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R Z4651 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5199,Z1614,Z1614⟩,⟨(R u54 Z2567 54),(R Z5550 u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3881,(R Z6891 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,Z7264,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z4814,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1842 u44 44),(R (R Z5297 u112 112) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2963 121),(R Z5661 u124 124),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4355 u117 117),Z7615,(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z4927 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,(R Z5381 u127 127),Z2024,Z2024⟩,⟨Z3454,(R Z5745 u124 124),Z3454,Z3454⟩⟩,⟨⟨Z548,(R Z4511 u127 127),(R (R Z7819 u44 44) u108 108),Z548⟩,⟨Z1388,(R (R Z5001 u78 78) u127 127),Z1388,Z1388⟩,⟨Z2332,(R Z5474 u112 112),Z2332,Z2332⟩,⟨Z3716,(R (R Z5843 u112 112) u117 117),Z3716,Z3716⟩⟩,⟨⟨Z780,(R Z4686 u124 124),Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z5218 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z5573 u117 117),Z2626,Z2626⟩,⟨Z3986,(R Z6980 u116 116),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u124 124),(R (R Z7049 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z859,(R Z4735 u78 78),Z859,Z859⟩,⟨Z1755,(R Z5241 u96 96),Z1755,Z1755⟩,⟨Z2674,(R Z5602 u96 96),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R Z7413 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,Z4844,Z1050,Z1050⟩,⟨(R Z1921 u117 117),(R Z5325 u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5685 u124 124),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u124 124),(R Z7716 u116 116),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z4951 u78 78) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z5407 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3550,(R Z5775 u117 117),Z3550,Z3550⟩⟩,⟨⟨(R Z598 u108 108),Z4567,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5025 u78 78) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2420,(R (R Z5508 u124 124) u127 127),Z2420,Z2420⟩,⟨Z3805,(R Z6754 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4071 u78 78) u96 96),(R (R Z7091 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R Z4771 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,Z5260,Z1788,Z1788⟩,⟨Z2825,(R (R Z5623 u96 96) u124 124),Z2825,Z2825⟩⟩,⟨⟨(R Z297 u78 78),Z4283,(R (R Z7464 u44 44) u108 108),(R Z297 u78 78)⟩,⟨(R u54 Z1089 54),(R Z4869 u112 112),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1954,(R (R Z5345 u96 96) u112 112),Z1954,Z1954⟩,⟨Z3339,(R (R Z5707 u124 124) u127 127),Z3339,Z3339⟩⟩,⟨⟨Z476,(R Z4450 u96 96),(R Z7754 u28 28),Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4968 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5433 u96 96),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3595,(R (R Z5800 u112 112) u124 124),Z3595,Z3595⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4605 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1568,(R (R Z5046 u78 78) u127 127),Z1568,Z1568⟩,⟨(R u57 Z2521 57),Z5533,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3854,Z6853,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4105 u78 78) u117 117),(R (R Z7167 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z4795 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1818,Z5279,Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R (R Z5643 u96 96) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4320 u96 96),Z7534,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z4893 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5365,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3413,(R Z5728 u117 117),Z3413,Z3413⟩⟩,⟨⟨Z519,(R Z4487 u112 112),(R (R (R Z7792 u44 44) u108 108) u116 116),Z519⟩,⟨(R Z1364 u28 28),(R (R (R Z4987 u78 78) u96 96) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u108 108),Z5458,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3656,(R Z5826 u124 124),Z3656,Z3656⟩⟩,⟨⟨Z762,(R (R Z4658 u112 112) u117 117),Z762,Z762⟩,⟨(R (R Z1631 u28 28) u64 64),Z5203,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u54 Z2579 54),Z5554,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3885,Z6920,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4205,(R (R Z7287 u44 44) u108 108),Z141⟩,⟨(R u84 Z1004 84),(R Z4822 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1851,(R Z5302 u127 127),Z1851,Z1851⟩,⟨(R u57 Z3020 57),Z5666,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4366 u127 127),Z7631,(R u71 Z370 71)⟩,⟨Z1182,(R Z4931 u78 78),Z1182,Z1182⟩,⟨Z2048,Z5385,Z2048,Z2048⟩,⟨Z3469,(R (R Z5752 u124 124) u127 127),Z3469,Z3469⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4526 u112 112),(R (R (R Z7828 u44 44) u108 108) u116 116),(R (R Z570 u28 28) u44 44)⟩,⟨Z1392,(R (R Z5005 u78 78) u112 112),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5480 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3735,(R (R (R Z5849 u112 112) u117 117) u127 127),Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z4691 u127 127),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1714,Z5223,Z1714,Z1714⟩,⟨Z2635,(R (R Z5582 u117 117) u124 124),Z2635,Z2635⟩,⟨Z3996,(R Z6993 u28 28),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4055 u78 78),(R (R Z7064 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z882,(R Z4739 u78 78),Z882,Z882⟩,⟨Z1759,(R (R Z5246 u96 96) u127 127),Z1759,Z1759⟩,⟨(R u54 Z2722 54),(R (R Z5607 u96 96) u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4249 u127 127),(R Z7424 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z4849,Z1070,Z1070⟩,⟨Z1925,Z5329,Z1925,Z1925⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z5689 u112 112) u117 117),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z447,(R Z4426 u96 96),(R Z7734 u28 28),Z447⟩,⟨(R u57 Z1250 57),(R Z4955 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),(R (R Z5413 u117 117) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3566,(R Z5781 u124 124),Z3566,Z3566⟩⟩,⟨⟨Z620,(R Z4576 u117 117),Z620,Z620⟩,⟨(R Z1499 u125 125),(R Z5031 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z5516 u96 96),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3817,Z6790,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4083 u78 78),(R Z7128 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4775,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1794,(R Z5264 u117 117),Z1794,Z1794⟩,⟨Z2840,(R (R Z5628 u96 96) u117 117),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z319 71),Z4289,(R (R Z7475 u44 44) u108 108),(R u71 Z319 71)⟩,⟨Z1105,(R Z4875 u127 127),Z1105,Z1105⟩,⟨(R Z1973 u118 118),(R (R Z5350 u96 96) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3353,(R Z5713 u117 117),Z3353,Z3353⟩⟩,⟨⟨Z486,(R (R Z4456 u96 96) u117 117),(R (R Z7761 u28 28) u116 116),Z486⟩,⟨Z1322,(R Z4973 u78 78),Z1322,Z1322⟩,⟨Z2189,(R Z5438 u96 96),Z2189,Z2189⟩,⟨Z3613,(R Z5805 u124 124),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z4622 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,(R (R (R Z5052 u78 78) u117 117) u124 124),Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z5537,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3861,Z6864,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4114 u78 78) u124 124),(R Z7200 u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z4800 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1824,Z5286,Z1824,Z1824⟩,⟨(R u57 Z2946 57),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4334,Z7560,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z4900 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z5369 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3427,(R (R Z5734 u112 112) u117 117),Z3427,Z3427⟩⟩,⟨⟨Z535,Z4494,Z7797,Z535⟩,⟨Z1369,(R Z4992 u78 78),Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z5464,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3672,(R Z5831 u127 127),Z3672,Z3672⟩⟩,⟨⟨Z771,(R (R Z4670 u112 112) u127 127),Z771,Z771⟩,⟨(R u1 Z1674 1),Z5208,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5564 u124 124),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3911,Z6934,Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4209,Z7298,(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4829 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1867 u116 116),(R (R Z5308 u117 117) u124 124),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3030 57),(R Z5671 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R (R Z7650 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4936 u78 78) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2068 120),Z5391,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3491,(R Z5757 u117 117),Z3491,Z3491⟩⟩,⟨⟨Z574,(R Z4546 u124 124),(R (R Z7837 u44 44) u108 108),Z574⟩,⟨(R u84 Z1428 84),(R (R Z5010 u78 78) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2347 u125 125),(R Z5488 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3756,(R Z5856 u127 127),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),(R Z4705 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,(R Z5228 u112 112),Z1739,Z1739⟩,⟨Z2655,(R Z5588 u96 96),Z2655,Z2655⟩,⟨Z4003,(R (R Z6999 u28 28) u116 116),Z4003,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4061 u78 78),(R Z7072 u28 28),(R u65 Z24 65)⟩,⟨(R Z890 u20 20),(R Z4745 u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1763,(R Z5251 u112 112),Z1763,Z1763⟩,⟨(R Z2745 u61 61),(R Z5611 u96 96),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z269,Z4260,(R Z7445 u28 28),Z269⟩,⟨(R Z1075 u117 117),Z4854,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,Z5335,Z1931,Z1931⟩,⟨Z3319,(R Z5694 u117 117),Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4435 u96 96),(R (R Z7739 u28 28) u116 116),Z456⟩,⟨(R u121 Z1271 121),(R (R Z4959 u78 78) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z5421,Z2136,Z2136⟩,⟨Z3572,(R (R Z5788 u124 124) u127 127),Z3572,Z3572⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4590,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1556,(R (R Z5036 u78 78) u112 112),Z1556,Z1556⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5522,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3824,(R (R Z6835 u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4093 u78 78) u112 112),(R (R Z7135 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z910,Z4779,Z910,Z910⟩,⟨Z1803,Z5269,Z1803,Z1803⟩,⟨(R u120 Z2857 120),(R (R Z5633 u96 96) u112 112),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4300 u117 117),(R (R Z7485 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R Z1125 u118 118),(R Z4883 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5356 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,(R Z5718 u112 112),Z3373,Z3373⟩⟩,⟨⟨Z490,(R (R Z4468 u96 96) u127 127),(R (R Z7768 u28 28) u116 116),Z490⟩,⟨(R Z1338 u122 122),(R (R Z4979 u78 78) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2212 u44 44),Z5445,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3618,(R (R Z5813 u117 117) u127 127),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R Z4644 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5195 u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2560,(R Z5544 u112 112),Z2560,Z2560⟩,⟨Z3866,(R (R Z6878 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4119 u78 78) u127 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z4809 u117 117),Z958,Z958⟩,⟨Z1831,(R Z5292 u112 112),Z1831,Z1831⟩,⟨(R u121 Z2956 121),Z5655,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4345,(R (R Z7595 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z4923 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z5376,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,(R Z5739 u117 117),Z3443,Z3443⟩⟩,⟨⟨(R Z544 u79 79),(R Z4500 u117 117),(R (R Z7808 u44 44) u108 108),(R Z544 u79 79)⟩,⟨Z1375,(R Z4996 u78 78),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z5468,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3708,(R Z5838 u112 112),Z3708,Z3708⟩⟩,⟨⟨Z775,(R Z4677 u117 117),Z775,Z775⟩,⟨(R u65 Z1695 65),Z5212,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2616,(R (R Z5568 u112 112) u117 117),Z2616,Z2616⟩,⟨(R Z3959 u117 117),(R Z6949 u28 28),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4216,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4836 u96 96) u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1871,Z5315,Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z5675,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R (R Z7682 u44 44) u108 108),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R Z4942 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2078 u112 112),(R Z5397 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3503,(R Z5764 u117 117),Z3503,Z3503⟩⟩,⟨⟨Z584,(R Z4551 u127 127),(R Z7846 u116 116),Z584⟩,⟨Z1461,(R Z5016 u78 78),Z1461,Z1461⟩,⟨Z2404,(R Z5495 u117 117),Z2404,Z2404⟩,⟨Z3760,(R (R Z5864 u117 117) u124 124),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4715 u117 117) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5233 u124 124),Z1744,Z1744⟩,⟨Z2659,(R Z5592 u96 96),Z2659,Z2659⟩,⟨Z4014,(R (R Z7012 u44 44) u108 108),Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R Z7025 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4731 u124 124) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R Z5238 u96 96),Z1752,Z1752⟩,⟨(R Z2664 u116 116),(R Z5598 u96 96),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4236,Z7406,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,Z4841,Z1038,Z1038⟩,⟨Z1902,Z5321,Z1902,Z1902⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z5681,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R (R Z7701 u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4947 u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2097 57),Z5403,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3545,(R (R Z5772 u112 112) u124 124),Z3545,Z3545⟩⟩,⟨⟨(R Z595 u108 108),(R Z4564 u112 112),(R Z7852 u116 116),(R Z595 u108 108)⟩,⟨Z1484,(R (R Z5022 u78 78) u112 112),Z1484,Z1484⟩,⟨Z2411,(R Z5502 u127 127),Z2411,Z2411⟩,⟨Z3793,Z6733,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4067 u78 78),(R Z7080 u116 116),(R u65 Z29 65)⟩,⟨Z897,Z4768,Z897,Z897⟩,⟨Z1773,(R Z5257 u127 127),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5619 u96 96),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z292,Z4270,Z7456,Z292⟩,⟨Z1082,(R Z4864 u117 117),Z1082,Z1082⟩,⟨(R u54 Z1943 54),(R Z5342 u96 96),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3326,(R Z5701 u127 127),Z3326,Z3326⟩⟩,⟨⟨Z462,(R Z4446 u96 96),(R Z7749 u28 28),Z462⟩,⟨(R u121 Z1280 121),(R (R Z4965 u78 78) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5427 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3591,(R Z5796 u112 112),Z3591,Z3591⟩⟩,⟨⟨Z657,Z4600,Z657,Z657⟩,⟨Z1562,(R Z5042 u78 78),Z1562,Z1562⟩,⟨(R u57 Z2509 57),(R Z5528 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3837,(R Z6845 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4100 u78 78),(R (R Z7154 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z935,(R Z4792 u112 112),Z935,Z935⟩,⟨Z1815,(R Z5275 u124 124),Z1815,Z1815⟩,⟨(R u120 Z2914 120),(R (R Z5639 u96 96) u117 117),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4311 u127 127),Z7517,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z4889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z5362 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3386,(R Z5724 u127 127),Z3386,Z3386⟩⟩,⟨⟨Z503,Z4480,(R (R Z7787 u44 44) u108 108),Z503⟩,⟨Z1358,(R (R (R Z4984 u78 78) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2233,(R Z5453 u127 127),Z2233,Z2233⟩,⟨Z3645,(R (R Z5822 u112 112) u127 127),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R Z4652 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5200,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z5551,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3882,Z6892,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4197,Z7265,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z4817,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1844 u44 44),Z5298,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5662 u127 127),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4356 u117 117),(R (R Z7627 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z4928 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5382,Z2030,Z2030⟩,⟨Z3455,(R Z5746 u127 127),Z3455,Z3455⟩⟩,⟨⟨Z551,Z4514,(R Z7821 u116 116),Z551⟩,⟨Z1389,(R Z5002 u78 78),Z1389,Z1389⟩,⟨Z2334,Z5475,Z2334,Z2334⟩,⟨Z3719,(R (R Z5845 u112 112) u124 124),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4688 u124 124),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1704 65),(R Z5220 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z5575 u124 124),Z2632,Z2632⟩,⟨Z3988,Z6985,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u127 127),Z7056,(R u1 Z17 1)⟩,⟨Z864,(R Z4736 u78 78),Z864,Z864⟩,⟨Z1756,(R Z5242 u96 96),Z1756,Z1756⟩,⟨Z2680,(R Z5603 u96 96),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4245 u124 124),(R (R Z7419 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4845 u117 117),Z1051,Z1051⟩,⟨(R Z1922 u117 117),(R Z5326 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3231,(R Z5686 u127 127),Z3231,Z3231⟩⟩,⟨⟨Z436,(R Z4419 u127 127),(R (R Z7727 u44 44) u108 108),Z436⟩,⟨(R u57 Z1244 57),(R Z4952 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z5408 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3551,(R Z5777 u124 124),Z3551,Z3551⟩⟩,⟨⟨Z599,Z4569,Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5028 u78 78) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2427,(R Z5509 u96 96),Z2427,Z2427⟩,⟨Z3806,(R (R Z6760 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4072 u78 78) u96 96),Z7107,(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4772,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,(R Z5261 u112 112),Z1790,Z1790⟩,⟨Z2836,(R (R Z5624 u96 96) u127 127),Z2836,Z2836⟩⟩,⟨⟨(R Z298 u78 78),(R Z4286 u112 112),(R Z7466 u116 116),(R Z298 u78 78)⟩,⟨(R u54 Z1092 54),Z4870,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1957,(R Z5346 u96 96),Z1957,Z1957⟩,⟨Z3341,(R Z5710 u112 112),Z3341,Z3341⟩⟩,⟨⟨Z480,(R Z4451 u96 96),(R (R (R Z7755 u28 28) u44 44) u108 108),Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4970 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5434 u96 96),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3596,(R (R Z5801 u112 112) u127 127),Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4606 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1569,(R (R Z5047 u78 78) u117 117),Z1569,Z1569⟩,⟨(R u57 Z2522 57),Z5534,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3858,Z6856,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4106 u78 78) u117 117),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z4797 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z5280,Z1819,Z1819⟩,⟨(R u57 Z2940 57),(R (R Z5645 u96 96) u124 124),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4322,(R (R Z7535 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z4894 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5366 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3422,(R Z5731 u127 127),Z3422,Z3422⟩⟩,⟨⟨Z522,Z4490,(R (R Z7793 u44 44) u108 108),Z522⟩,⟨(R Z1365 u28 28),(R (R (R Z4989 u78 78) u96 96) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2237 u108 108),(R Z5460 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3663,(R Z5827 u127 127),Z3663,Z3663⟩⟩,⟨⟨Z768,(R (R Z4659 u112 112) u117 117),Z768,Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5204 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),(R Z5555 u117 117),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3886,(R Z6922 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4206,(R (R (R Z7288 u44 44) u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z4825 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1857,(R Z5303 u117 117),Z1857,Z1857⟩,⟨(R u57 Z3021 57),Z5667,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z386,(R Z4368 u127 127),(R (R Z7639 u44 44) u108 108),Z386⟩,⟨Z1184,(R Z4932 u78 78),Z1184,Z1184⟩,⟨(R Z2053 u56 56),(R Z5386 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3471,Z5753,Z3471,Z3471⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4529,(R Z7830 u116 116),(R (R Z571 u28 28) u44 44)⟩,⟨Z1393,(R Z5006 u78 78),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z5482,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3737,(R (R (R Z5852 u112 112) u124 124) u127 127),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4696 u117 117),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1723,Z5224,Z1723,Z1723⟩,⟨Z2637,(R (R Z5583 u117 117) u127 127),Z2637,Z2637⟩,⟨(R Z3998 u96 96),(R Z6995 u28 28),(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u78 78),Z7068,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z4740 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1760,Z5247,Z1760,Z1760⟩,⟨(R u54 Z2723 54),(R Z5608 u96 96),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z247,Z4253,(R (R Z7440 u44 44) u108 108),Z247⟩,⟨(R Z1072 u117 117),Z4850,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u54 Z1927 54),Z5332,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z5691 u112 112) u124 124),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z450,(R Z4427 u96 96),(R Z7736 u28 28),Z450⟩,⟨(R u121 Z1265 121),(R Z4956 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R (R Z5414 u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3568,(R Z5782 u127 127),Z3568,Z3568⟩⟩,⟨⟨Z621,(R Z4582 u124 124),Z621,Z621⟩,⟨Z1553,(R (R Z5032 u78 78) u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z5517 u96 96) u117 117),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3818,(R Z6791 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u78 78),(R Z7132 u28 28),(R u1 Z37 1)⟩,⟨Z907,Z4776,Z907,Z907⟩,⟨Z1796,(R Z5266 u124 124),Z1796,Z1796⟩,⟨Z2842,(R (R Z5630 u96 96) u124 124),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4290,(R (R Z7479 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1108,Z4877,Z1108,Z1108⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5351 u96 96) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3357,(R Z5715 u124 124),Z3357,Z3357⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4462 u96 96) u124 124),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z487 u78 78)⟩,⟨Z1328,(R Z4974 u78 78),Z1328,Z1328⟩,⟨Z2204,(R (R Z5439 u96 96) u117 117),Z2204,Z2204⟩,⟨Z3614,(R Z5806 u127 127),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z710 7),Z4627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,(R (R (R Z5053 u78 78) u117 117) u127 127),Z1579,Z1579⟩,⟨(R u121 Z2547 121),(R Z5538 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3862,(R (R Z6865 u44 44) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4115 u78 78) u124 124),(R (R Z7223 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z4802,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,(R Z5288 u117 117),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4338,(R (R (R Z7562 u44 44) u108 108) u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z4903 u124 124) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R Z5371 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3428,(R (R Z5736 u112 112) u124 124),Z3428,Z3428⟩⟩,⟨⟨(R Z540 u79 79),(R Z4497 u117 117),(R (R Z7799 u44 44) u108 108),(R Z540 u79 79)⟩,⟨Z1370,(R Z4993 u78 78),Z1370,Z1370⟩,⟨Z2241,Z5465,Z2241,Z2241⟩,⟨Z3689,(R (R Z5833 u117 117) u124 124),Z3689,Z3689⟩⟩,⟨⟨Z772,(R (R Z4671 u112 112) u127 127),Z772,Z772⟩,⟨(R u65 Z1689 65),(R Z5209 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5565 u127 127),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3935,(R Z6936 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4210,(R (R Z7303 u44 44) u108 108),(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),(R Z4832 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5309 u117 117) u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z3031 57),Z5672,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4379,(R Z7651 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4937 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2069,(R Z5393 u117 117),Z2069,Z2069⟩,⟨Z3498,(R Z5760 u127 127),Z3498,Z3498⟩⟩,⟨⟨Z575,(R Z4547 u124 124),(R (R (R Z7838 u44 44) u108 108) u116 116),Z575⟩,⟨(R u84 Z1434 84),(R (R Z5011 u78 78) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,(R (R Z5490 u112 112) u117 117),Z2401,Z2401⟩,⟨Z3757,(R (R Z5858 u117 117) u124 124),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z823 1),(R Z4706 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,Z5229,Z1740,Z1740⟩,⟨Z2656,(R Z5589 u96 96),Z2656,Z2656⟩,⟨Z4006,(R Z7000 u28 28),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u78 78),Z7073,(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z4746 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1764,Z5252,Z1764,Z1764⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5612 u96 96),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z270,(R Z4262 u96 96),(R Z7446 u28 28),Z270⟩,⟨Z1076,(R Z4857 u124 124),Z1076,Z1076⟩,⟨(R u54 Z1934 54),(R Z5336 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3320,(R Z5696 u124 124),Z3320,Z3320⟩⟩,⟨⟨Z457,(R Z4439 u96 96),(R Z7742 u28 28),Z457⟩,⟨(R u121 Z1274 121),(R Z4960 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5423,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3574,(R Z5789 u112 112),Z3574,Z3574⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4594 u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1557,(R (R Z5037 u78 78) u112 112),Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),Z5523,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3825,(R Z6839 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4094 u78 78) u112 112),Z7137,(R u1 Z41 1)⟩,⟨Z915,(R Z4780 u117 117),Z915,Z915⟩,⟨Z1805,(R Z5270 u112 112),Z1805,Z1805⟩,⟨(R u120 Z2858 120),(R (R (R Z5634 u96 96) u112 112) u117 117),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4306 u124 124),(R Z7486 u116 116),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4884 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5357,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z5719,Z3375,Z3375⟩⟩,⟨⟨(R Z491 u78 78),Z4473,(R (R Z7772 u44 44) u108 108),(R Z491 u78 78)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z4980 u78 78) u96 96),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2213 u44 44),(R Z5447 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3619,(R (R Z5816 u124 124) u127 127),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R Z4646 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5196,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u54 Z2561 54),Z5545,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3868,(R (R (R Z6879 u44 44) u108 108) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4120 u78 78) u127 127),(R Z7254 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z4811 u124 124),Z961,Z961⟩,⟨Z1834,(R Z5293 u112 112),Z1834,Z1834⟩,⟨(R u121 Z2957 121),(R Z5656 u112 112),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4347,(R (R Z7601 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z4924 u78 78) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5377,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3445,(R Z5741 u124 124),Z3445,Z3445⟩⟩,⟨⟨(R Z545 u79 79),(R Z4506 u124 124),(R (R Z7812 u44 44) u108 108),(R Z545 u79 79)⟩,⟨Z1377,(R Z4997 u78 78),Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5469 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3710,(R (R Z5839 u112 112) u117 117),Z3710,Z3710⟩⟩,⟨⟨Z777,(R Z4678 u117 117),Z777,Z777⟩,⟨(R u65 Z1698 65),Z5213,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R (R Z5570 u112 112) u124 124),Z2619,Z2619⟩,⟨(R Z3967 u124 124),(R (R Z6955 u44 44) u108 108),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4226 u112 112),(R (R Z7366 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4837 u96 96) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1879,Z5316,Z1879,Z1879⟩,⟨(R u121 Z3058 121),(R Z5676 u117 117),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4395 u112 112),(R (R (R Z7683 u44 44) u108 108) u116 116),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4943 u78 78),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2083,(R Z5398 u112 112),Z2083,Z2083⟩,⟨Z3505,(R Z5767 u127 127),Z3505,Z3505⟩⟩,⟨⟨Z586,Z4554,(R Z7848 u116 116),Z586⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5017 u78 78) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2406,(R Z5497 u124 124),Z2406,Z2406⟩,⟨Z3762,(R (R Z5865 u117 117) u127 127),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4716 u117 117) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5234 u127 127),Z1746,Z1746⟩,⟨(R Z2660 u116 116),(R Z5593 u96 96),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4018,Z7016,Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4027,(R (R (R Z7032 u44 44) u108 108) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4732 u124 124) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z5239 u96 96),Z1753,Z1753⟩,⟨Z2665,(R Z5599 u96 96),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4237 u117 117),(R (R Z7407 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4842 u112 112),Z1044,Z1044⟩,⟨Z1919,Z5322,Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z5682,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u117 117),Z7704,(R u65 Z428 65)⟩,⟨Z1235,(R (R Z4948 u78 78) u117 117),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z5404 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3546,(R (R Z5773 u112 112) u127 127),Z3546,Z3546⟩⟩,⟨⟨(R Z596 u108 108),Z4565,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1487,(R Z5023 u78 78),Z1487,Z1487⟩,⟨Z2413,(R (R Z5504 u117 117) u124 124),Z2413,Z2413⟩,⟨Z3800,(R Z6738 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u78 78),Z7083,(R u65 Z30 65)⟩,⟨Z899,Z4769,Z899,Z899⟩,⟨Z1779,Z5258,Z1779,Z1779⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5620 u96 96),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4274,(R (R Z7457 u44 44) u108 108),(R Z294 u78 78)⟩,⟨(R u54 Z1086 54),(R Z4866 u124 124),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1946 u46 46),(R Z5343 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3333,(R (R Z5703 u117 117) u124 124),Z3333,Z3333⟩⟩,⟨⟨Z469,(R Z4447 u96 96),(R (R (R Z7750 u28 28) u44 44) u108 108),Z469⟩,⟨Z1282,(R (R Z4966 u78 78) u96 96),Z1282,Z1282⟩,⟨Z2171,(R Z5429 u124 124),Z2171,Z2171⟩,⟨Z3593,(R Z5797 u112 112),Z3593,Z3593⟩⟩,⟨⟨Z663,Z4601,Z663,Z663⟩,⟨Z1563,(R (R Z5043 u78 78) u117 117),Z1563,Z1563⟩,⟨(R u57 Z2512 57),(R Z5530 u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3840,(R (R Z6846 u28 28) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4103 u78 78),(R (R Z7159 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4793,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1816,(R Z5276 u127 127),Z1816,Z1816⟩,⟨(R u128 (R u120 Z2924 120) 128),(R (R Z5641 u96 96) u124 124),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4316,(R (R Z7518 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z4890 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5363,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,(R Z5725 u112 112),Z3388,Z3388⟩⟩,⟨⟨Z514,(R Z4485 u112 112),Z7790,Z514⟩,⟨(R Z1362 u28 28),(R (R Z4985 u78 78) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2234,Z5455,Z2234,Z2234⟩,⟨Z3647,Z5823,Z3647,Z3647⟩⟩,⟨⟨Z758,(R Z4654 u112 112),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5201 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2573 54),(R Z5552 u112 112),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3883,(R (R Z6897 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4202 u96 96),(R (R Z7274 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4819 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1845,(R Z5299 u117 117),Z1845,Z1845⟩,⟨Z3018,Z5663,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),(R Z4362 u124 124),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z4929 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,(R Z5383 u112 112),Z2035,Z2035⟩,⟨Z3456,(R (R Z5748 u117 117) u124 124),Z3456,Z3456⟩⟩,⟨⟨Z557,Z4518,(R (R Z7823 u44 44) u108 108),Z557⟩,⟨Z1390,(R Z5003 u78 78),Z1390,Z1390⟩,⟨Z2336,Z5476,Z2336,Z2336⟩,⟨Z3722,(R (R Z5846 u112 112) u127 127),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4689 u127 127),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1706,(R Z5221 u127 127),Z1706,Z1706⟩,⟨Z2633,(R Z5576 u127 127),Z2633,Z2633⟩,⟨Z3990,(R (R Z6988 u44 44) u108 108),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u127 127),(R Z7058 u28 28),(R u1 Z18 1)⟩,⟨Z869,(R Z4737 u78 78),Z869,Z869⟩,⟨Z1757,(R (R Z5243 u96 96) u117 117),Z1757,Z1757⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z5604 u96 96) u117 117),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4246 u124 124),Z7420,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z4847 u124 124),Z1054,Z1054⟩,⟨(R Z1923 u117 117),(R Z5327 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5687 u112 112),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4420 u127 127),(R (R (R Z7728 u44 44) u108 108) u116 116),Z440⟩,⟨(R u57 Z1245 57),(R (R Z4953 u78 78) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R Z5410 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3563,(R Z5778 u127 127),Z3563,Z3563⟩⟩,⟨⟨Z605,Z4570,Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5029 u78 78) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2438,(R Z5511 u96 96),Z2438,Z2438⟩,⟨Z3808,(R Z6783 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4074 u78 78),(R (R Z7114 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z4773,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,Z5262,Z1791,Z1791⟩,⟨Z2838,(R Z5626 u96 96),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),(R Z4287 u112 112),(R (R Z7470 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R u54 Z1095 54),Z4871,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1963,(R Z5347 u96 96),Z1963,Z1963⟩,⟨Z3351,Z5711,Z3351,Z3351⟩⟩,⟨⟨Z481,(R (R Z4454 u96 96) u117 117),(R (R Z7757 u28 28) u116 116),Z481⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4971 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5436 u96 96) u112 112),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3609,Z5802,Z3609,Z3609⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4614 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1571,(R (R Z5049 u78 78) u124 124),Z1571,Z1571⟩,⟨(R u121 Z2535 121),(R Z5535 u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3859,Z6858,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4107 u78 78) u117 117),(R Z7192 u28 28),(R u65 Z67 65)⟩,⟨Z943,(R Z4798 u127 127),Z943,Z943⟩,⟨Z1821,(R Z5281 u117 117),Z1821,Z1821⟩,⟨(R u57 Z2941 57),(R (R Z5646 u96 96) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4329,(R (R Z7548 u44 44) u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z4897 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5367,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3424,(R Z5732 u112 112),Z3424,Z3424⟩⟩,⟨⟨Z523,Z4491,Z7795,Z523⟩,⟨(R Z1366 u28 28),(R (R (R Z4990 u78 78) u96 96) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2238 u108 108),(R Z5462 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3665,(R Z5828 u117 117),Z3665,Z3665⟩⟩,⟨⟨Z769,(R (R Z4666 u112 112) u124 124),Z769,Z769⟩,⟨(R u1 Z1663 1),(R Z5206 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z5560,Z2596,Z2596⟩,⟨Z3895,Z6923,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4207,Z7295,(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4826 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5305 u124 124),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z3022 57),(R Z5668 u117 117),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4371 u96 96),(R Z7641 u116 116),Z387⟩,⟨Z1196,(R (R Z4933 u78 78) u117 117),Z1196,Z1196⟩,⟨(R u120 Z2059 120),(R Z5389 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3488,(R Z5754 u112 112),Z3488,Z3488⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4531,Z7831,(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5007 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5484 u117 117),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3739,(R Z5853 u117 117),Z3739,Z3739⟩⟩,⟨⟨Z811,(R Z4702 u124 124),Z811,Z811⟩,⟨Z1726,Z5225,Z1726,Z1726⟩,⟨Z2651,(R (R Z5586 u124 124) u127 127),Z2651,Z2651⟩,⟨Z4001,(R Z6996 u28 28),Z4001,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u78 78),Z7070,(R u65 Z22 65)⟩,⟨(R Z886 u20 20),(R Z4742 u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1761,Z5248,Z1761,Z1761⟩,⟨(R u54 Z2726 54),(R Z5609 u96 96),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z267,Z4255,(R Z7442 u116 116),Z267⟩,⟨(R Z1073 u117 117),Z4851,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1928,(R Z5333 u112 112),Z1928,Z1928⟩,⟨Z3317,(R (R Z5692 u112 112) u127 127),Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4431 u96 96),(R (R (R Z7737 u28 28) u44 44) u108 108),Z452⟩,⟨(R u121 Z1268 121),(R Z4957 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5418 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3569,(R (R Z5784 u117 117) u124 124),Z3569,Z3569⟩⟩,⟨⟨Z644,(R Z4585 u127 127),Z644,Z644⟩,⟨Z1554,(R (R Z5034 u78 78) u124 124),Z1554,Z1554⟩,⟨Z2463,(R (R Z5519 u96 96) u124 124),Z2463,Z2463⟩,⟨Z3821,(R Z6808 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4089 u78 78),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z908,(R Z4777 u112 112),Z908,Z908⟩,⟨Z1797,(R Z5267 u127 127),Z1797,Z1797⟩,⟨Z2843,(R (R Z5631 u96 96) u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),Z4291,(R (R Z7483 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1114,(R Z4879 u117 117),Z1114,Z1114⟩,⟨(R (R Z1975 u110 110) u118 118),Z5353,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3359,(R Z5716 u127 127),Z3359,Z3359⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4463 u96 96) u124 124),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R Z488 u78 78)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z4975 u78 78) u117 117),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2207,(R (R Z5441 u96 96) u124 124),Z2207,Z2207⟩,⟨Z3615,(R Z5810 u127 127),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R Z4642 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z5193,Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z5541 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3863,(R (R Z6870 u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4116 u78 78) u124 124),(R Z7248 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),Z4803,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1828,(R Z5290 u124 124),Z1828,Z1828⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5653,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z4921 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5372 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3433,(R (R Z5737 u112 112) u127 127),Z3433,Z3433⟩⟩,⟨⟨(R Z541 u79 79),(R Z4498 u117 117),Z7802,(R Z541 u79 79)⟩,⟨Z1373,(R Z4994 u78 78),Z1373,Z1373⟩,⟨Z2295,(R Z5466 u112 112),Z2295,Z2295⟩,⟨Z3696,(R (R Z5834 u117 117) u127 127),Z3696,Z3696⟩⟩,⟨⟨Z773,Z4673,Z773,Z773⟩,⟨(R u65 Z1692 65),Z5210,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5566 u112 112),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3939,Z6937,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4212,(R Z7341 u116 116),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4833 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5312 u124 124) u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z3032 57),(R Z5673 u112 112),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4383,(R Z7658 u116 116),(R u1 Z402 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z4940 u78 78),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),(R Z5395 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3500,(R Z5761 u112 112),Z3500,Z3500⟩⟩,⟨⟨Z578,(R Z4548 u124 124),(R (R Z7843 u44 44) u108 108),Z578⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5014 u78 78) u112 112),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2402,(R (R Z5492 u112 112) u124 124),Z2402,Z2402⟩,⟨Z3758,(R (R Z5859 u117 117) u127 127),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z825 1),(R Z4707 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,Z5230,Z1741,Z1741⟩,⟨Z2657,(R Z5590 u96 96),Z2657,Z2657⟩,⟨Z4008,(R (R Z7005 u44 44) u108 108),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u78 78),Z7074,(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R (R Z4747 u78 78) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z5613 u96 96) u117 117),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z285,(R Z4263 u96 96),(R (R (R Z7449 u28 28) u44 44) u108 108),Z285⟩,⟨Z1077,(R Z4861 u112 112),Z1077,Z1077⟩,⟨(R u54 Z1936 54),(R Z5339 u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3321,(R Z5697 u127 127),Z3321,Z3321⟩⟩,⟨⟨Z458,(R (R Z4442 u96 96) u112 112),(R Z7743 u28 28),Z458⟩,⟨(R u121 Z1276 121),(R Z4961 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5424 u112 112),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3575,Z5790,Z3575,Z3575⟩⟩,⟨⟨(R Z651 u79 79),Z4597,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1558,(R (R (R Z5038 u78 78) u112 112) u117 117),Z1558,Z1558⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5525 u112 112),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3830,(R Z6841 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4095 u78 78) u112 112),(R (R Z7141 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z917,(R Z4782 u124 124),Z917,Z917⟩,⟨Z1808,Z5271,Z1808,Z1808⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z5636 u96 96) u112 112) u124 124),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4307 u124 124),Z7487,(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4885 u112 112) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z5358,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3382,Z5720,Z3382,Z3382⟩⟩,⟨⟨(R Z492 u78 78),Z4474,(R (R Z7778 u44 44) u108 108),(R Z492 u78 78)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z4981 u78 78) u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2214 u44 44),Z5448,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3620,(R Z5817 u112 112),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z4649 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5197,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2563,Z5546,Z2563,Z2563⟩,⟨Z3875,(R (R Z6880 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4190,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4812 u127 127),Z969,Z969⟩,⟨Z1837,(R (R Z5294 u112 112) u117 117),Z1837,Z1837⟩,⟨(R u121 Z2961 121),Z5657,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4348,Z7602,(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z4925 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5378 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3451,(R Z5742 u127 127),Z3451,Z3451⟩⟩,⟨⟨Z546,(R Z4509 u127 127),(R (R (R Z7813 u44 44) u108 108) u116 116),Z546⟩,⟨Z1381,(R (R Z4998 u78 78) u117 117),Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5471 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3713,(R (R Z5841 u112 112) u124 124),Z3713,Z3713⟩⟩,⟨⟨Z778,(R Z4679 u117 117),Z778,Z778⟩,⟨(R u65 Z1700 65),Z5216,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R (R Z5571 u112 112) u127 127),Z2620,Z2620⟩,⟨(R Z3974 u78 78),(R Z6957 u116 116),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4229,(R (R Z7392 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4838,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,Z5317,Z1893,Z1893⟩,⟨(R u121 Z3059 121),(R Z5678 u124 124),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u112 112),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R Z4944 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),(R (R Z5399 u112 112) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3519,(R Z5768 u112 112),Z3519,Z3519⟩⟩,⟨⟨Z589,(R Z4561 u112 112),(R (R (R Z7849 u44 44) u108 108) u116 116),Z589⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5019 u78 78) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,(R Z5498 u127 127),Z2407,Z2407⟩,⟨Z3763,(R (R Z5868 u124 124) u127 127),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4718 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R Z5235 u96 96),Z1749,Z1749⟩,⟨(R Z2661 u116 116),(R (R Z5594 u96 96) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4020,(R (R Z7018 u44 44) u108 108),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R Z7043 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4734 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R (R Z5240 u96 96) u112 112),Z1754,Z1754⟩,⟨Z2668,(R Z5600 u96 96),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),(R Z7409 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z4843,Z1046,Z1046⟩,⟨(R Z1920 u117 117),(R Z5323 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5683 u117 117),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u124 124),(R (R Z7714 u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z4950 u78 78) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R Z5406 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3547,Z5774,Z3547,Z3547⟩⟩,⟨⟨(R Z597 u108 108),Z4566,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1490,(R Z5024 u78 78),Z1490,Z1490⟩,⟨Z2418,(R (R Z5505 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3803,(R (R Z6744 u44 44) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4070 u78 78) u96 96),Z7084,(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z4770,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1787,Z5259,Z1787,Z1787⟩,⟨(R (R u54 Z2795 54) u56 56),(R (R Z5621 u96 96) u117 117),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4278,Z7460,(R Z295 u78 78)⟩,⟨Z1088,(R Z4867 u127 127),Z1088,Z1088⟩,⟨Z1951,(R Z5344 u96 96),Z1951,Z1951⟩,⟨Z3337,(R (R Z5704 u117 117) u127 127),Z3337,Z3337⟩⟩,⟨⟨Z470,(R Z4449 u96 96),(R (R Z7752 u28 28) u116 116),Z470⟩,⟨Z1288,(R Z4967 u78 78),Z1288,Z1288⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5431 u96 96),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3594,(R (R Z5798 u112 112) u117 117),Z3594,Z3594⟩⟩,⟨⟨(R Z673 u30 30),Z4602,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1566,(R (R Z5045 u78 78) u124 124),Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R Z5531 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3841,(R (R Z6852 u44 44) u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4104 u78 78),(R (R Z7163 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4794,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,(R Z5278 u112 112),Z1817,Z1817⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z5642 u96 96) u127 127),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4318 u96 96),(R Z7520 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z4892 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5364,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3390,Z5726,Z3390,Z3390⟩⟩,⟨⟨Z515,(R Z4486 u112 112),(R (R Z7791 u44 44) u108 108),Z515⟩,⟨(R Z1363 u28 28),(R (R Z4986 u78 78) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R Z5457 u112 112),Z2235,Z2235⟩,⟨Z3649,(R Z5824 u117 117),Z3649,Z3649⟩⟩,⟨⟨Z761,(R Z4655 u112 112),Z761,Z761⟩,⟨(R (R Z1630 u30 30) u64 64),Z5202,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2576,Z5553,Z2576,Z2576⟩,⟨Z3884,Z6910,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4203 u96 96),(R Z7276 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),Z4820,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1848,(R Z5301 u124 124),Z1848,Z1848⟩,⟨(R u57 Z3019 57),(R Z5665 u112 112),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4364 u124 124),(R Z7630 u116 116),(R u71 Z369 71)⟩,⟨Z1177,(R (R Z4930 u78 78) u112 112),Z1177,Z1177⟩,⟨Z2041,Z5384,Z2041,Z2041⟩,⟨Z3458,(R (R Z5749 u117 117) u127 127),Z3458,Z3458⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4519,(R (R Z7827 u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨Z1391,(R Z5004 u78 78),Z1391,Z1391⟩,⟨Z2339,(R Z5477 u117 117),Z2339,Z2339⟩,⟨Z3733,(R (R (R Z5848 u112 112) u117 117) u124 124),Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4690 u127 127),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1712,(R Z5222 u96 96),Z1712,Z1712⟩,⟨Z2634,(R Z5577 u117 117),Z2634,Z2634⟩,⟨Z3992,(R Z6990 u116 116),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4053 u78 78),Z7059,(R u65 Z19 65)⟩,⟨Z873,(R (R Z4738 u78 78) u96 96),Z873,Z873⟩,⟨Z1758,(R (R Z5245 u96 96) u124 124),Z1758,Z1758⟩,⟨(R u54 Z2720 54),(R (R Z5606 u96 96) u124 124),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u124 124),(R Z7421 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z4848 u127 127),Z1060,Z1060⟩,⟨Z1924,Z5328,Z1924,Z1924⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5688 u112 112),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z446,(R Z4422 u96 96),(R (R Z7729 u44 44) u108 108),Z446⟩,⟨(R u57 Z1248 57),(R Z4954 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z5411 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3564,(R Z5779 u117 117),Z3564,Z3564⟩⟩,⟨⟨Z609,(R Z4574 u117 117),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5030 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z5515 u96 96),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3809,(R (R Z6789 u44 44) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z35,(R Z4082 u78 78),(R Z7118 u28 28),Z35⟩,⟨(R u84 Z905 84),Z4774,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1793,Z5263,Z1793,Z1793⟩,⟨Z2839,(R Z5627 u96 96),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R Z4288 u112 112),Z7471,(R u71 Z318 71)⟩,⟨Z1103,(R Z4872 u117 117),Z1103,Z1103⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5348 u96 96) u117 117),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3352,Z5712,Z3352,Z3352⟩⟩,⟨⟨Z482,(R (R Z4455 u96 96) u117 117),(R (R (R Z7759 u28 28) u44 44) u108 108),Z482⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4972 u78 78) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5437 u96 96),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3610,(R Z5803 u117 117),Z3610,Z3610⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4618 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1572,(R (R Z5050 u78 78) u127 127),Z1572,Z1572⟩,⟨(R u121 Z2541 121),Z5536,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3860,(R (R Z6859 u44 44) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4108 u78 78) u117 117),(R (R Z7198 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),Z4799,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,(R Z5283 u124 124),Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R (R (R Z5648 u96 96) u117 117) u124 124),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4331,Z7558,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R Z4899 u117 117) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5368,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3425,(R Z5733 u112 112),Z3425,Z3425⟩⟩,⟨⟨Z529,Z4493,(R Z7796 u116 116),Z529⟩,⟨Z1368,(R Z4991 u78 78),Z1368,Z1368⟩,⟨(R Z2239 u108 108),(R Z5463 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3668,(R Z5830 u124 124),Z3668,Z3668⟩⟩,⟨⟨Z770,(R (R Z4667 u112 112) u124 124),Z770,Z770⟩,⟨(R u1 Z1672 1),(R Z5207 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5562 u117 117),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R Z3899 u78 78),(R (R Z6928 u44 44) u108 108),(R Z3899 u78 78),(R Z3899 u78 78)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4208,(R Z7297 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4828 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1866 u108 108),(R Z5306 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3029 57),(R Z5670 u124 124),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4372 u96 96),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z4935 u78 78) u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u120 Z2062 120),(R Z5390 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3489,Z5755,Z3489,Z3489⟩⟩,⟨⟨Z573,(R Z4540 u117 117),(R Z7832 u116 116),Z573⟩,⟨Z1423,(R (R Z5008 u78 78) u117 117),Z1423,Z1423⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5487 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3741,(R Z5855 u124 124),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z814 1),(R Z4703 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5227,Z1729,Z1729⟩,⟨Z2652,(R Z5587 u96 96),Z2652,Z2652⟩,⟨Z4002,(R (R (R Z6997 u28 28) u44 44) u108 108),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4059 u78 78),Z7071,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z4743 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1762,Z5249,Z1762,Z1762⟩,⟨Z2735,(R (R Z5610 u96 96) u112 112),Z2735,Z2735⟩⟩,⟨⟨Z268,Z4259,(R Z7444 u28 28),Z268⟩,⟨(R Z1074 u117 117),Z4853,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u54 Z1930 54),Z5334,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3318,Z5693,Z3318,Z3318⟩⟩,⟨⟨Z453,(R Z4434 u96 96),(R Z7738 u28 28),Z453⟩,⟨(R u121 Z1270 121),(R Z4958 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z5419,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3570,(R (R Z5785 u117 117) u127 127),Z3570,Z3570⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4586 u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1555,(R (R Z5035 u78 78) u127 127),Z1555,Z1555⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5521,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3823,(R (R Z6814 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u78 78),(R Z7134 u28 28),(R u1 Z39 1)⟩,⟨Z909,Z4778,Z909,Z909⟩,⟨Z1799,Z5268,Z1799,Z1799⟩,⟨(R Z2848 u56 56),(R (R Z5632 u96 96) u112 112),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4298 u117 117),(R (R (R Z7484 u44 44) u108 108) u116 116),(R u71 Z325 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4882 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5354,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3372,Z5717,Z3372,Z3372⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4466 u96 96) u127 127),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z489 u78 78)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z4978 u78 78) u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2210 u44 44),Z5444,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3616,(R (R Z5812 u117 117) u124 124),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R Z4643 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5194,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2556 u117 117),Z5543,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3864,(R (R Z6874 u44 44) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4118 u78 78) u127 127),(R Z7249 u28 28),Z88⟩,⟨(R u84 Z952 84),Z4807,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1830,(R Z5291 u127 127),Z1830,Z1830⟩,⟨(R u121 Z2955 121),Z5654,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4342 u112 112),(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z4922 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5375 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3437,Z5738,Z3437,Z3437⟩⟩,⟨⟨Z543,(R Z4499 u117 117),(R (R Z7804 u44 44) u108 108),Z543⟩,⟨Z1374,(R (R Z4995 u78 78) u112 112),Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u61 61),Z5467,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3707,(R (R Z5837 u124 124) u127 127),Z3707,Z3707⟩⟩,⟨⟨Z774,Z4674,Z774,Z774⟩,⟨(R u65 Z1694 65),Z5211,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z5567 u112 112),Z2613,Z2613⟩,⟨Z3951,(R (R Z6942 u44 44) u108 108),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4213,(R Z7353 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4834 u96 96) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5314 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z3033 57),Z5674,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4386,(R Z7676 u116 116),(R u1 Z405 1)⟩,⟨(R u84 Z1209 84),(R Z4941 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2075 120),(R Z5396 u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3501,Z5762,Z3501,Z3501⟩⟩,⟨⟨Z580,(R Z4549 u127 127),(R (R (R Z7844 u44 44) u108 108) u116 116),Z580⟩,⟨Z1447,(R Z5015 u78 78),Z1447,Z1447⟩,⟨Z2403,Z5494,Z2403,Z2403⟩,⟨Z3759,(R (R Z5862 u124 124) u127 127),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4714 u117 117) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,(R Z5231 u117 117),Z1743,Z1743⟩,⟨Z2658,(R (R Z5591 u96 96) u112 112),Z2658,Z2658⟩,⟨Z4010,Z7009,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u78 78),Z7075,(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R (R Z4749 u78 78) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1767,(R Z5254 u117 117),Z1767,Z1767⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z5615 u96 96) u124 124),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z286,Z4266,(R Z7450 u28 28),Z286⟩,⟨Z1079,Z4862,Z1079,Z1079⟩,⟨Z1937,(R Z5340 u96 96),Z1937,Z1937⟩,⟨Z3322,(R Z5698 u117 117),Z3322,Z3322⟩⟩,⟨⟨Z459,(R (R Z4443 u96 96) u112 112),(R (R (R Z7744 u28 28) u44 44) u108 108),Z459⟩,⟨(R u121 Z1277 121),(R (R Z4962 u78 78) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5425,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3579,(R Z5792 u117 117),Z3579,Z3579⟩⟩,⟨⟨Z653,Z4598,Z653,Z653⟩,⟨Z1559,(R (R (R Z5040 u78 78) u112 112) u124 124),Z1559,Z1559⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5526,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3833,(R Z6843 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4098 u78 78),Z7149,(R u1 Z44 1)⟩,⟨Z928,Z4787,Z928,Z928⟩,⟨Z1813,Z5272,Z1813,Z1813⟩,⟨(R u128 (R u120 Z2912 120) 128),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4309 u127 127),(R (R Z7508 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4887 u112 112) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R Z5359 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3384,(R Z5721 u117 117),Z3384,Z3384⟩⟩,⟨⟨Z493,Z4475,Z7779,Z493⟩,⟨Z1341,(R (R Z4982 u78 78) u96 96),Z1341,Z1341⟩,⟨Z2230,(R Z5450 u117 117),Z2230,Z2230⟩,⟨Z3642,(R (R Z5819 u112 112) u117 117),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R Z4650 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5198,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u54 Z2566 54),(R Z5547 u117 117),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3880,Z6889,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4192,Z7262,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z4813 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1839 u44 44),(R (R Z5296 u112 112) u124 124),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2962 121),(R Z5659 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4353 u117 117),(R (R Z7614 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z4926 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5380 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3452,(R Z5743 u117 117),Z3452,Z3452⟩⟩,⟨⟨Z547,(R Z4510 u127 127),(R (R Z7814 u44 44) u108 108),Z547⟩,⟨Z1384,(R (R Z5000 u78 78) u124 124),Z1384,Z1384⟩,⟨(R Z2321 u61 61),(R Z5472 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3715,(R (R Z5842 u112 112) u127 127),Z3715,Z3715⟩⟩,⟨⟨Z779,(R Z4680 u117 117),Z779,Z779⟩,⟨(R u65 Z1701 65),Z5217,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z5572,Z2623,Z2623⟩,⟨(R Z3976 u78 78),(R (R Z6978 u44 44) u108 108),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨Z189,Z4231,(R (R (R Z7393 u44 44) u108 108) u116 116),Z189⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨Z1894,Z5318,Z1894,Z1894⟩,⟨(R u121 Z3060 121),(R Z5679 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4397,(R Z7694 u28 28),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4945 u78 78) u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2089 57),(R (R Z5401 u112 112) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3521,(R Z5769 u112 112),Z3521,Z3521⟩⟩,⟨⟨Z593,(R Z4562 u112 112),(R (R Z7850 u44 44) u108 108),Z593⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5020 u78 78) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2408,(R Z5499 u117 117),Z2408,Z2408⟩,⟨Z3776,(R (R (R Z5871 u117 117) u124 124) u127 127),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4719 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5236 u96 96),Z1750,Z1750⟩,⟨(R Z2662 u116 116),(R (R Z5596 u96 96) u124 124),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4022 u112 112),(R Z7020 u116 116),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34750 ok34750)
