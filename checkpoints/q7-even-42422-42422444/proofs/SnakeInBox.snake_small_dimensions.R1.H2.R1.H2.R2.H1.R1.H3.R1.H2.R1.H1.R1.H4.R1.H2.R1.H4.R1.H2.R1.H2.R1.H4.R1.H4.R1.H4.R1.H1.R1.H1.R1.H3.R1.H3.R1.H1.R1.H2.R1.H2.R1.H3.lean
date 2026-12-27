import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 855766398478565398) (lf 57349)) (node (lf 11208532131) (lf 8855401009271242670104) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 8265006138411358617658) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806309) (lf 1103503964831989786) (lf 6778806309) (lf 6778806309))) (node (node (lf 614411) (lf 3514795) (lf 7231979450987862016036) (lf 614411)) (node (lf 102815948431523) (lf 1116978477548535836) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 8412697187890150195264) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856897103) (lf 1103512763877933126) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 702645114753925252) (lf 819754091852234763) (lf 882809992917844030) (lf 702645114753925252)) (node (lf 12550856883) (lf 9371909854331165917228) (lf 12550856883) (lf 12550856883)) (node (lf 16107962577) (lf 1117012562409111628) (lf 16107962577) (lf 16107962577)) (node (lf 17114783975) (lf 8781559980984648679432) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983818403986) (lf 9371648634557661675544) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814629402) (lf 9150566944242804670516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999919527894007962) (lf 9371981937213971415130) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 999876089399148556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3211583) (lf 7453223280784909303834) (lf 1335429)) (node (lf 10773348927598900822020) (lf 9150666008041444212760) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336097181763) (lf 119859250413626) (lf 42336097181763) (lf 42336097181763)) (node (lf 56631493189671) (lf 1103490771363348516) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 3539315) (lf 882806693175001126) (lf 385041)) (node (lf 97318390292621) (lf 8855446047466539712540) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514207752328) (lf 981894675969966152) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856716849) (lf 7010429355525432049672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 12482723851) (lf 1071967774337515594) (lf 118209782161559)) (node (lf 101716973625493) (lf 7379517383576880857140) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 123159664394326) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105533) (lf 666609716570521612) (lf 2105533) (lf 2105533))) (node (node (lf 88521223348365) (lf 6863008534118911098904) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559221) (lf 8412553067204515938358) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 1103458883646619656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 6051252713483388846100) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 999883785980543002) (lf 4630814725)) (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 9371954898024021098554) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121016421) (lf 1103486373719425066) (lf 8121016421) (lf 8121016421))) (node (node (lf 5436219409) (lf 3539327) (lf 8191264187117543702566) (lf 5436219409)) (node (lf 4228259887) (lf 6863008545114027376684) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 8412679177889687191624) (lf 5436448781) (lf 5436448781)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 10330573015638421454868) (lf 125351037075467) (lf 936853182003937342) (lf 10330573015638421454868)) (node (lf 105015777091735) (lf 105565196386356) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 139653010145376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061708850118846) (lf 7010483400919983849484) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1564823) (lf 105563317338136) (lf 1564823) (lf 1564823)) (node (lf 106115691405495) (lf 8043681236124437119030) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621479638) (lf 1103472078054785036) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277083) (lf 855785094202769428) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3359063) (lf 7453367399271520305184) (lf 1122313)) (node (lf 12416589989) (lf 9371810766343270563868) (lf 12416589989) (lf 12416589989)) (node (lf 117661167575234) (lf 981890277923455040) (lf 117661167575234) (lf 117661167575234)) (node (lf 16040878251) (lf 134703731900490) (lf 16040878251) (lf 16040878251))) (node (node (lf 7748434236364146507923) (lf 1026906483658555403) (lf 1071950177185234986) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 109962706092076) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 9372062992111659581512) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007221) (lf 7231979435594699227144) (lf 2007221) (lf 2007221))) (node (node (lf 828750302635262088) (lf 1026943867054456839) (lf 8781650089261079969866) (lf 828750302635262088)) (node (lf 12416639129) (lf 1026919677798481972) (lf 12416639129) (lf 12416639129)) (node (lf 12691900407449987383320) (lf 8412724221582542372950) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 1008889885857775640) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 8412697182392592056374) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 1103490770289606676) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162411) (lf 7453205264187376533526) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548869) (lf 3506485) (lf 891795195497594902) (lf 548869)) (node (lf 11476983971) (lf 9371927857734559154200) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9150449853951027707962) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 134702523744288) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 7674728330355460833316) (lf 81000833945388945089052676)) (node (lf 102266125508770) (lf 123155772080156) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933166948361) (lf 8412724209487914467392) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 1103512764549021776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 810733705035423876) (lf 1026919677798285323) (lf 999903583229689918) (lf 810733705035423876)) (node (lf 12550824083) (lf 9150566939844758159404) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 1117015860944044108) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830107) (lf 8855211858086892765208) (lf 2214830107) (lf 2214830107)) (node (lf 105016045559979) (lf 9150611980239078457396) (lf 105016045559979) (lf 105016045559979)) (node (lf 794701) (lf 9371972933313251541088) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 6051207677487115059220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3375425) (lf 7453277323980437848090) (lf 1597603)) (node (lf 125905692565667) (lf 6715425576528734748700) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 131953878499386) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 1103503965503078436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385031) (lf 3424633) (lf 101166210547750) (lf 385031)) (node (lf 130303739125901) (lf 8855464061865049227292) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033081294923) (lf 1080973869248512072) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107185) (lf 828744803935240200) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386017198226) (lf 1080966172666970123) (lf 7305793463174249873470) (lf 963870386017198226)) (node (lf 9002839869819446395028) (lf 8486322028001467220020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 136353804124246) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864851644) (lf 7453160222693544607756) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 720662262378037388) (lf 7896026202248525037592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685058205) (lf 7379562420672666271798) (lf 12685058205) (lf 12685058205)) (node (lf 12913288357932669026390) (lf 1103472077786349576) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3162391) (lf 7231844334202947633172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 7453223284083444187168) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 9371765730346996776988) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834057990211) (lf 9371981919621785370682) (lf 47834057990211) (lf 47834057990211)) (node (lf 8121016393) (lf 134702523875376) (lf 8121016393) (lf 8121016393))) (node (node (lf 1812111379) (lf 864774695634010123) (lf 792726998811541546) (lf 1812111379)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 8412697192288196706376) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8781397851398063046664) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462613) (lf 14630469643) (lf 891820484265033796) (lf 101715094462613)) (node (lf 135801968320663) (lf 8486367063997741006900) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 139653278580836) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249067257) (lf 720652912099065868) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 8855301930079440338968) (lf 1318945) (lf 1318945)) (node (lf 140200686117047) (lf 1035927976699068470) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018385) (lf 1103492968776024076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 7453340371076686266388) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 891800693055733792) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 8265042150715703230492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126458200121538) (lf 117660629778496) (lf 126458200121538) (lf 126458200121538)) (node (lf 130857723248810) (lf 1103489673596534846) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 29139004497941) (lf 819749693805658123) (lf 101166881636400) (lf 29139004497941)) (node (lf 131954281685164) (lf 981879282807177260) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192783) (lf 15301640268) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 855758701897170952) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404368996933625331722) (lf 1117015860944044043) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115288703129) (lf 119858847760436) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586587) (lf 8855464093750886432854) (lf 6107586587) (lf 6107586587)) (node (lf 3252619) (lf 101164465717260) (lf 3252619) (lf 3252619))) (node (node (lf 15101075617) (lf 1143997876692156440) (lf 15101075617) (lf 15101075617)) (node (lf 106115691323553) (lf 9371927874227233570870) (lf 106115691323553) (lf 106115691323553)) (node (lf 13060754226330580041762) (lf 1103512760522489876) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 8781559988681230073878) (lf 155659)) (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 8265042167208377647162) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 1103492970118201376) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049477) (lf 3285391) (lf 909817290588504100) (lf 95118293049477)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416009) (lf 8486529200181396406336) (lf 5436416009) (lf 5436416009)) (node (lf 16175194343) (lf 5903588682303826657288) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256632912558071889926) (lf 12214255627) (lf 107764488273988) (lf 10256632912558071889926)) (node (lf 169328347856916) (lf 9371972904725949218860) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698602707) (lf 1117018059967332428) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 6272559594774731063308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888187405) (lf 7084360455804573614104) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221082) (lf 9371981916323250487348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 9372026976508780085344) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 675621313871790100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 855768597501820954) (lf 1409359877)) (node (lf 15369347237) (lf 7896017197248293535772) (lf 15369347237) (lf 15369347237)) (node (lf 125357748953282) (lf 8855401027962940342330) (lf 125357748953282) (lf 125357748953282)) (node (lf 135805189808295) (lf 134702523793446) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3187075) (lf 7305766428382346068006) (lf 2214731789)) (node (lf 103915460010125) (lf 9150666010240467468316) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 119860189937736) (lf 14698504387) (lf 14698504387)) (node (lf 132507057660081) (lf 5903651732698609958920) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48929945346069) (lf 1026926274868150279) (lf 7453376422963449479230) (lf 48929945346069)) (node (lf 30239992635415) (lf 7379535397975390371892) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 126458467762266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640414) (lf 6272586616372495335436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846764701413179532) (lf 8486322012608304431128) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823350956091) (lf 8265006136212335362102) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 1103486371437723656) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 8781370836397368541204) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 7453232291282698944544) (lf 11074183301)) (node (lf 15503646887) (lf 8264979100320919928860) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 109964048269376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098313) (lf 1103492971191943216) (lf 8121098313) (lf 8121098313))) (node (node (lf 10134659219) (lf 1080947480969019403) (lf 855777393594843178) (lf 10134659219)) (node (lf 1450033) (lf 7084387488397454164012) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8486529204579442917448) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 792708307113869320) (lf 2023635) (lf 2023635))) (node (node (lf 101715631349909) (lf 16107044871) (lf 909835982286176326) (lf 101715631349909)) (node (lf 9076626847213796245654) (lf 109963242962996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 136355548954736) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018097) (lf 828753600296828940) (lf 17249018097) (lf 17249018097))) (node (node (lf 35736342700049) (lf 7896107267041817853976) (lf 35736342700049) (lf 35736342700049)) (node (lf 17114325179) (lf 119858981978166) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 1103464382010146836) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 7674755343157132083220) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10268778629) (lf 3391835) (lf 828753601907441700) (lf 10268778629)) (node (lf 101166882275464) (lf 9150485866255372320796) (lf 101166882275464) (lf 101166882275464)) (node (lf 4899528773) (lf 126456722931776) (lf 4899528773) (lf 4899528773)) (node (lf 1974509) (lf 1103503967247908926) (lf 1974509) (lf 1974509))) (node (node (lf 86321931657363) (lf 11543085067) (lf 7453367408067613327408) (lf 86321931657363)) (node (lf 3557187603) (lf 125355869110316) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 17046683724) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 7453376393276635529224) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550643867) (lf 1144039658134208523) (lf 12550643867) (lf 12550643867)) (node (lf 12953526425) (lf 131953475846196) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 8412724223781565628506) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 855760900920426508) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 8855464076158700388406) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1103478675795738646) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 7453250300183650320406) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 7231844337501482516506) (lf 548883)) (node (lf 55528894341157) (lf 9150611964845915668504) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 9371846811632964010042) (lf 14161633475) (lf 14161633475)) (node (lf 7449927751) (lf 1103478676735262756) (lf 7449927751) (lf 7449927751))) (node (node (lf 11544002701) (lf 3482023) (lf 7453250308979743342630) (lf 11544002701)) (node (lf 1351104630041640972) (lf 9371909845535072895004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614601) (lf 9371981922920320254016) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654084813030) (lf 8190984947447971807240) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10256777044238822162438) (lf 1080963973643681803) (lf 1071965575314260038) (lf 10256777044238822162438)) (node (lf 103915996995733) (lf 9372026947921477763116) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 1117024657037197388) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 7231790286609372577804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397525) (lf 7896017195049270280216) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559227) (lf 102266795671606) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001999) (lf 9150666049822886068324) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293455) (lf 7305604288900155785236) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 7674755346455666966554) (lf 2483134469)) (node (lf 125906229436549) (lf 9371756723147742019612) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357547602052) (lf 9150566947541339553850) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108012517094375590) (lf 1103492970520854566) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473609) (lf 3383707) (lf 7453376409769309945894) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996997) (lf 131954818023496) (lf 5167996997) (lf 5167996997)) (node (lf 1085498367919390896) (lf 7453205256490795139080) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143619751945) (lf 622603) (lf 7674755366246876266558) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 8855274923874838855732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 125359358771296) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887615) (lf 7453178237092054122508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1826977) (lf 8264979098121896673304) (lf 1826977) (lf 1826977)) (node (lf 11732417495893935570990) (lf 9150449851752004452406) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 140202699612375) (lf 1103496267042521096) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490073) (lf 7453232284685629177876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73735) (lf 3260753) (lf 909828290536620064) (lf 73735)) (node (lf 11208532105) (lf 105563585773596) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497987) (lf 8486403099391829803072) (lf 118210990497987) (lf 118210990497987)) (node (lf 1621361844068057160) (lf 1103512762401538096) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 10403111059) (lf 900805692213133323) (lf 909820589123387434) (lf 10403111059)) (node (lf 62126769446929) (lf 8412580083304722071596) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449862223) (lf 8855473093253559795784) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 909828288926007304) (lf 1728691) (lf 1728691))) (node (node (lf 720660063086346376) (lf 981902372551442443) (lf 936859779073704010) (lf 720660063086346376)) (node (lf 12416639157) (lf 8486403092794760036404) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 8486484176279750525014) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248952513) (lf 8781397853597086302220) (lf 17248952513) (lf 17248952513))) (node (node (lf 10625756967207516209176) (lf 9150485864056349065240) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356162593) (lf 131953610063926) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 1103475377126588436) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 999880487445659668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109961364447364) (lf 3244383) (lf 7453277329477995986980) (lf 109961364447364)) (node (lf 10994466657705893576714) (lf 1008892084881031196) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 1103512763743715396) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339658901) (lf 1026915279751708683) (lf 909823887658270768) (lf 99516339658901)) (node (lf 12282405043) (lf 8043744281021662281772) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1117010363385823308) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114800375) (lf 8781541966586139164680) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073885339) (lf 7379400274593406222360) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 9371909858729212428340) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 8486529214475047567450) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178761) (lf 8781541968785162420236) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 9372062982216054931510) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 1103490770423824406) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 909828289865531414) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 7453367393773962166294) (lf 90117)) (node (lf 11476967587) (lf 9150548914451132366872) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8412580091001303466042) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1103472079396962336) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3195235) (lf 7453340379872779288612) (lf 1155085)) (node (lf 11611234467) (lf 1144000075715411996) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 8486484164185122619456) (lf 5436416069) (lf 5436416069)) (node (lf 69826572574799) (lf 1103496271471706186) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 810733705035423890) (lf 837768490630152203) (lf 891817192172601406) (lf 810733705035423890)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 131956429430984) (lf 1026943867054456908) (lf 131956429430984) (lf 131956429430984)) (node (lf 17114783959) (lf 936823495189987336) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 9371927873127721943092) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794715) (lf 9372026973210245202010) (lf 794715) (lf 794715)) (node (lf 3326217) (lf 1071933684510818316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3277119) (lf 828753601236353050) (lf 1597573)) (node (lf 11611185315) (lf 9372026936926361485336) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 123157785346106) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 1103492970386636836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3252619) (lf 891813892429758502) (lf 647185)) (node (lf 103915460059301) (lf 9150593952646429409308) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699792520) (lf 1008916274136842312) (lf 114362699792520) (lf 114362699792520)) (node (lf 7583965233) (lf 7453151213295266594824) (lf 7583965233) (lf 7583965233))) (node (node (lf 12282159251) (lf 1008908577555300359) (lf 114361558040656) (lf 12282159251)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 125358687682646) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277))) (node (node (lf 103914654638229) (lf 7084369463003828371480) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559213) (lf 8486340043499488362550) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1103463281693196296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 6125039689778361270292) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 1071941381092212762) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 7896026204447548293148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 8855464078357723643962) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913040457) (lf 1103492970789290026) (lf 6913040457) (lf 6913040457))) (node (node (lf 82209907429036952849055752) (lf 774702701744422923) (lf 8781559997477323096102) (lf 82209907429036952849055752)) (node (lf 7449485359) (lf 7084369473998944649260) (lf 7449485359) (lf 7449485359)) (node (lf 5167947789) (lf 9150548940839411433544) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 7453232278088559411208) (lf 679987) (lf 679987))) (node (node (lf 10330573015638421454856) (lf 139646433067019) (lf 999903577189843006) (lf 10330573015638421454856)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 126459138850916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153061708849987774) (lf 7231844329804901122060) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1826967) (lf 8265006119719660945432) (lf 1826967) (lf 1826967)) (node (lf 12953575611) (lf 9371846809433940754486) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 1103475376589717516) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 909828289731313684) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 882793493800976416) (lf 13745036271621)) (node (lf 11879620745) (lf 900805692481929244) (lf 11879620745) (lf 11879620745)) (node (lf 126457260597442) (lf 1008911876090331200) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040681643) (lf 134704134553680) (lf 16040681643) (lf 16040681643))) (node (node (lf 1220629) (lf 1080949679992307723) (lf 855785096081817648) (lf 1220629)) (node (lf 16174686381) (lf 8043681230626878980140) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 14362001484) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 7305766411889671651336) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1026943867054456843) (lf 1071971067906162768) (lf 1269787)) (node (lf 16711622839) (lf 1035926877187440692) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8486511197877514797142) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 792710506137124876) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 1035911484024651800) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421873) (lf 8486484158687564480566) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589553824) (lf 1103492969312894996) (lf 140752589553824) (lf 140752589553824)) (node (lf 3195179) (lf 720658409657204758) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 7674755344256643710998) (lf 155655)) (node (lf 12013887651) (lf 8412724187497681911832) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9371810782835944980538) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 1103486373048336416) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 8781532974780047196196) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 8486511185782886891584) (lf 4899512329) (lf 4899512329)) (node (lf 13503521126143398363182) (lf 134706147213400) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 1080962874132037643) (lf 891820490707484740) (lf 1237015)) (node (lf 6863008549520194945170) (lf 8412724198492798189612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151123) (lf 1144037459110920268) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 5903624713299868942348) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 9150359763266782461976) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 9371972909123995729972) (lf 103916399648939) (lf 103916399648939)) (node (lf 794653) (lf 8855473106447699329120) (lf 794653) (lf 794653)) (node (lf 3260685) (lf 828744804740546580) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106663500726404) (lf 3408193) (lf 909828290133966874) (lf 106663500726404)) (node (lf 125906229436579) (lf 7379508363183486566428) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 136351925076026) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805726941383) (lf 1103512761596231716) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 3449251) (lf 999900283486847014) (lf 647215)) (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 1117002666804346952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303419363537) (lf 7305586267904576503816) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 1144016568389681163) (lf 7453367415764194721854) (lf 1253401)) (node (lf 9002857884217955877012) (lf 8855256909476329340980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 139652339056726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 675616915825278988) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228692) (lf 8043600154838469885976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12684992669) (lf 864791189114060854) (lf 12684992669) (lf 12684992669)) (node (lf 12913288357932668993614) (lf 1103473177297993736) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211543) (lf 7305631310497920057364) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 738678305724858400) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7379535384781250838556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 9372026955618059157562) (lf 56630151012419) (lf 56630151012419)) (node (lf 8121098341) (lf 1103486374122078256) (lf 8121098341) (lf 8121098341))) (node (node (lf 5570207763) (lf 10200743947) (lf 909828291207708714) (lf 5570207763)) (node (lf 4228243495) (lf 8855256905078282829868) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8486484168583169130568) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453250292487068925960) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349911) (lf 15033171979) (lf 936856480538820676) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 8855301945472603127860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 131956831289446) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067249) (lf 7453223273088327909388) (lf 17249067249) (lf 17249067249))) (node (node (lf 35736342732825) (lf 9371810764144247308312) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 1080963973643862070) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018337) (lf 1103496267310956556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 855765298966937620) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 7674755349754201849888) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 8412616103305648078876) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 130857723052202) (lf 1103490773108179006) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 29138736029701) (lf 837764092583575563) (lf 1071957878195994672) (lf 29138736029701)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 15435874380) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426366930954) (lf 1144037459110920203) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 136902151184565) (lf 123157382692916) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107521051) (lf 9371981935014948159574) (lf 6107521051) (lf 6107521051)) (node (lf 3260675) (lf 7231979437793722482700) (lf 3260675) (lf 3260675))) (node (node (lf 106113677893785) (lf 117657945423896) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 8412724203990356328502) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 1103469879702585366) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 7305658333195195957270) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 1071939182068957206) (lf 286731)) (node (lf 29140078338083) (lf 9371954879332323426328) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 8412616119798322495546) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 134700912541728) (lf 1892455) (lf 1892455))) (node (node (lf 94568470126724) (lf 3309935) (lf 8191264186018032074788) (lf 94568470126724)) (node (lf 26941055082509) (lf 139648446742556) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286921) (lf 8855464081656258527296) (lf 5973286921) (lf 5973286921)) (node (lf 17114734831) (lf 7305541231908302716936) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777027746147745798) (lf 1008906378532012039) (lf 909835988728627270) (lf 10256777027746147745798)) (node (lf 169328347742228) (lf 9150620983040286703660) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134467) (lf 1080990361923141708) (lf 14430134467) (lf 14430134467)) (node (lf 140754200477940) (lf 6493920523659648335884) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 2214830101) (lf 7379508360984463310872) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844155546) (lf 9150666023434607001652) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 9372063005305799114848) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 6125012668180596998164) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 7453367395972985421850) (lf 2483101701)) (node (lf 12148056197) (lf 8264952078723155656732) (lf 12148056197) (lf 12148056197)) (node (lf 109964384813188) (lf 9371909862027747311674) (lf 109964384813188) (lf 109964384813188)) (node (lf 1108016365720846534) (lf 1103486373450989606) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473613) (lf 3219847) (lf 7453340380972290916390) (lf 3288473613)) (node (lf 130303739076749) (lf 9372062967922403770396) (lf 130303739076749) (lf 130303739076749)) (node (lf 14631395522) (lf 123158724870216) (lf 14631395522) (lf 14631395522)) (node (lf 141303419117745) (lf 7453178234893030866952) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768329) (lf 1080969471201902599) (lf 7674737351848366751806) (lf 18143619768329)) (node (lf 34638307581975) (lf 102266661453876) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 131956025983066) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640382) (lf 7010456379322219577356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1319067) (lf 9371765728147973521432) (lf 1319067) (lf 1319067)) (node (lf 35738356211759) (lf 8412580088802280210486) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862871) (lf 1103489669972656136) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326231) (lf 7453223277486374420500) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 7453250305681208459296) (lf 13221666949)) (node (lf 126456052375714) (lf 8412553052910864777244) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217785703672605851654) (lf 7896107289032050409536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621357445350457416) (lf 1103496269726875696) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 10403094675) (lf 1143997876691730443) (lf 7453367404769078444074) (lf 10403094675)) (node (lf 35737416622125) (lf 8855274919476792344620) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 8855464086054305038408) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 855785093397463048) (lf 2023603) (lf 2023603))) (node (node (lf 101715094446217) (lf 16107044875) (lf 936857580050448454) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 8043681235024925491252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 139654083887216) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 7305658327697637818380) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293657) (lf 8043681219631762702360) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325175) (lf 123157516910646) (lf 17114325175) (lf 17114325175)) (node (lf 141302345490641) (lf 1103469879568367636) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 909808494495481876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110511187370117) (lf 3293533) (lf 7453232293481722200100) (lf 110511187370117)) (node (lf 101166882259080) (lf 9371846795140289593372) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 131954281152576) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 1103490773510832196) (lf 1941733) (lf 1941733))) (node (node (lf 99516071190675) (lf 981879282806915083) (lf 7453376415266868084784) (lf 99516071190675)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1008923970718318668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 7674737322161552801800) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698127515) (lf 1144046255204073483) (lf 14698127515) (lf 14698127515)) (node (lf 16711688377) (lf 136351522422836) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 8486511200076538052698) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7453367388276404027404) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453062808) (lf 126454038577176) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 9371972910223507357750) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 134702523662358) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 7453277321781414592534) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 7305631313796454940698) (lf 548899)) (node (lf 55528894275589) (lf 9371972893730832941080) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 12482871354) (lf 15235375299) (lf 15235375299)) (node (lf 7449927719) (lf 134702523777060) (lf 7449927719) (lf 7449927719))) (node (node (lf 94568470126724) (lf 3359091) (lf 828759099599880230) (lf 94568470126724)) (node (lf 1351106279510409228) (lf 8412697168098940895260) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912455598217) (lf 9150666030031676768320) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 5534689829625983565832) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 1144014369366392843) (lf 936859785516154954) (lf 100615582834835)) (node (lf 99517816152213) (lf 9372062976718496792620) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 1144046255204073548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754200461496) (lf 7305577262904345001996) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88521223397517) (lf 8486313005409049673752) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107381) (lf 7896044233139708969014) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 9372026978707803340900) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 7453178241490100633620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 909811793030365210) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 6863008536317934354460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357748953220) (lf 8412724206189379584058) (lf 125357748953220) (lf 125357748953220)) (node (lf 1108016365720617126) (lf 134701315194918) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5435957257) (lf 3408255) (lf 8191246172719034187814) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 8043591158634331406380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 720650713075810312) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48930482233365) (lf 117653516156939) (lf 909831584239665214) (lf 48930482233365)) (node (lf 11437512784544503578646) (lf 9371783757939645825076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 126458870415456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310257855) (lf 693631314334793740) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269911) (lf 8855274908481676066840) (lf 1269911) (lf 1269911)) (node (lf 11732696719620923932718) (lf 9371810780636921724982) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14967070935) (lf 134699301928968) (lf 14967070935) (lf 14967070935)) (node (lf 3162395) (lf 7453250299084138692628) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3342673) (lf 101165807894560) (lf 188423)) (node (lf 12416589991) (lf 8265006121918684200988) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 9371846814931498893376) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040960171) (lf 134702926594110) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013723795) (lf 85767007469579) (lf 8191264189316566958122) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 8855301941074556616748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100949364644900102929465414) (lf 9150620998433449492552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1108019663920054450) (lf 936849886690279432) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 828750302635278484) (lf 1026938369496236043) (lf 8191291228506517274698) (lf 828750302635278484)) (node (lf 12953526455) (lf 9371846808334429126708) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438467608) (lf 8855419057754612645974) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248821441) (lf 7305676342096147333132) (lf 17248821441) (lf 17248821441))) (node (node (lf 10625756967207516209168) (lf 9371846792941266337816) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028272) (lf 136351656640566) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668560) (lf 1103478675661520916) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 1071938082557329428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3277151) (lf 792723700276658212) (lf 106507)) (node (lf 10994520702001000833034) (lf 1026906483658948636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5973286983) (lf 8412679173491640680512) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 1103496271203270726) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 1080958476085460999) (lf 8191264192615101841456) (lf 99516071190661)) (node (lf 12550840499) (lf 8412679162496524402732) (lf 12550840499) (lf 12550840499)) (node (lf 131956429430984) (lf 1144031961552699468) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712130791) (lf 7674755336560062316552) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 85772107743256) (lf 14698111123) (lf 14698111123)) (node (lf 34638576050203) (lf 8412697181293080428596) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 8855464095949909688410) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211529) (lf 7674755338759085572108) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 8043744270026546003992) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 7379562422871689527354) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 134700241453078) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 101165136805910) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 882787996242837526) (lf 155653)) (node (lf 12013838499) (lf 8412697165899917639704) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 8486367067296275890234) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1103473178908606496) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 3342691) (lf 855774095059959844) (lf 42334217805837)) (node (lf 12550774955) (lf 117658213859356) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 134703731114058) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810731505810817156) (lf 900818886352863243) (lf 909831590682116158) (lf 810731505810817156)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1035951066443415628) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 999873890375893000) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236565) (lf 94568200896536) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 8486529193584326639668) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745549) (lf 9372063002007264231514) (lf 745549) (lf 745549)) (node (lf 3178765) (lf 5682272796012252938260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3309887) (lf 7453232287984164061210) (lf 1335443)) (node (lf 12148056227) (lf 9372062965723380514840) (lf 12148056227) (lf 12148056227)) (node (lf 11953832472922519257092) (lf 125356808634426) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526599) (lf 1103496268921569316) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 3375481) (lf 909828290939273254) (lf 385035)) (node (lf 95119232770189) (lf 9371954881531346681884) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699776136) (lf 1026930672914759752) (lf 114362699776136) (lf 114362699776136)) (node (lf 1657386792661942320) (lf 666607517547266056) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782145171) (lf 1008908577555300363) (lf 1071971072872398928) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 8043600170231632674868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 126458199326806) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007229) (lf 8781316788803793485836) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638221) (lf 7379517368183718068248) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 8855274924974350483510) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 1103464381204840456) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277077) (lf 828750302298767380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 7231862355198526914592) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8486322014807327686684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 9150611983537613340730) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121098343) (lf 134701583630378) (lf 8121098343) (lf 8121098343))) (node (node (lf 1204243) (lf 819738698689216523) (lf 8781650069469870669862) (lf 1204243)) (node (lf 3154468903) (lf 100067101294636) (lf 3154468903) (lf 3154468903)) (node (lf 12248998395249496195084) (lf 9371909869724328706120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1666396739890462770) (lf 747672310840082440) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10330573015638421438472) (lf 14362001415) (lf 1071961172301512766) (lf 10330573015638421438472)) (node (lf 135802102669479) (lf 8265006135112823734324) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 131956697071716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708313116862) (lf 7305631306099873546252) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1827007) (lf 8412580072309605793816) (lf 1827007) (lf 1827007)) (node (lf 140200686117051) (lf 12214435894) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338137) (lf 1103478675124649996) (lf 6510338137) (lf 6510338137)) (node (lf 3440925) (lf 101165002588180) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 8191237162221244547104) (lf 40133852274697)) (node (lf 12416491657) (lf 109961632350236) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575462789314) (lf 1035933474257207360) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15235375275) (lf 16443179096) (lf 15235375275) (lf 15235375275))) (node (node (lf 29138736029715) (lf 1144000075715018763) (lf 909828291610361904) (lf 29138736029715)) (node (lf 132504104607917) (lf 9371846803936382615596) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 14630469708) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 7453340364479616499720) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 1080987063388209163) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297241) (lf 1144013269854945332) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087635) (lf 8855446079352376918102) (lf 6376087635) (lf 6376087635)) (node (lf 3219847) (lf 855785093665898508) (lf 3219847) (lf 3219847))) (node (node (lf 12953329817) (lf 1080947480969445400) (lf 12953329817) (lf 12953329817)) (node (lf 106115691389105) (lf 8855419040162426601526) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1103496267847827476) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7453223278585886048278) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 909809594007109654) (lf 286727)) (node (lf 15235113123) (lf 8486511163792654336024) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 900822185156345914) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 1103489671583268896) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 7453376408669798318116) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 126454307012636) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 9150593972437638709312) (lf 5973352521) (lf 5973352521)) (node (lf 13503584177088541343790) (lf 5460866824533992112136) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 30238247673875) (lf 1144013269854748683) (lf 909834889216999492) (lf 30238247673875)) (node (lf 1482805) (lf 8855464070661142249516) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1035953265466703948) (lf 6107586627) (lf 6107586627)) (node (lf 9372063017957162926262) (lf 6051198665889813790732) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1946378261) (lf 9371720692151699734552) (lf 1946378261) (lf 1946378261)) (node (lf 103916399583387) (lf 8855473082258443518004) (lf 103916399583387) (lf 103916399583387)) (node (lf 630813) (lf 9371981940512506298464) (lf 630813) (lf 630813)) (node (lf 3293453) (lf 7010438369321756573716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3440961) (lf 101165405241370) (lf 1089541)) (node (lf 12148121765) (lf 810733699934355484) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 139650460008506) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 1103475378334548006) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9961593105863934033926) (lf 3506553) (lf 1071957877524906022) (lf 9961593105863934033926)) (node (lf 103915728511117) (lf 9371972895929856196636) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175202411205714526218) (lf 1144024264971223112) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303419363505) (lf 7453160220494521352200) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619768341) (lf 105558217064459) (lf 7674728344649111994430) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 9371765743541136310324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975096895) (lf 8191029985643268849676) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 846764701413228684) (lf 8264961083723387158552) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1103478674856214536) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 7453205263087864905748) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 828753601639006240) (lf 11074117765)) (node (lf 12282290339) (lf 837755297698627612) (lf 12282290339) (lf 12282290339)) (node (lf 56630687883331) (lf 9372062984415078187066) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584129097) (lf 1103489672657010736) (lf 7584129097) (lf 7584129097))) (node (node (lf 1812127763) (lf 1008889885857349643) (lf 7231979454286396899370) (lf 1812127763)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 9371927884122838220872) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7305703361494888349704) (lf 2007219) (lf 2007219))) (node (node (lf 101715094462601) (lf 15301640203) (lf 999906875724726340) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 9371810779537410097204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 136354877866086) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249067233) (lf 738667310608580620) (lf 17249067233) (lf 17249067233))) (node (node (lf 53328528777241) (lf 900803493458673688) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325111) (lf 1144014369366573110) (lf 12819325111) (lf 12819325111)) (node (lf 53332689952801) (lf 134699570364428) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 7453367392674450538516) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3277145) (lf 909815091565248544) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 8486403079600620503068) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757540335786) (lf 1103492972131467326) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 83417800140907063963435012) (lf 900814488306286603) (lf 7453340386469849055280) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 119858310889516) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 16107044940) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 7674728314962298044424) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426299748362) (lf 1080989262411497479) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416622745) (lf 125356405981236) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 9372026971011221946454) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 7305766414088694906892) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938201) (lf 119856968712216) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171377) (lf 9150593966940080570422) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876195) (lf 1103473178237517846) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 7453232285785140805654) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 6051252716781923729434) (lf 548875)) (node (lf 55528894275619) (lf 8486529178191163850776) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 8855337977568157040698) (lf 14161600707) (lf 14161600707)) (node (lf 7449927779) (lf 1103503965234642976) (lf 7449927779) (lf 7449927779))) (node (node (lf 10470137988) (lf 3342703) (lf 936838888352776228) (lf 10470137988)) (node (lf 1351106279510458404) (lf 8412679153700431380508) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455614661) (lf 9150611986836148224064) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735783) (lf 7453115184498247565320) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546404981246148614) (lf 1008906378532012043) (lf 936857586492899398) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 9371981911925203976236) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1117019159478976588) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 828743704692031500) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946329101) (lf 810731500911099928) (lf 1946329101) (lf 1946329101)) (node (lf 846779546229620890) (lf 9372026952319524274228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034767) (lf 8855473108646722584676) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 7010456383720266088468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 15369412773) (lf 8412526031313100505116) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 8265123232001670463546) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 1103489671985922086) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957261) (lf 3416479) (lf 855775194571587622) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 6862999537914772619308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 125357748158536) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011731837136) (lf 693629115311538184) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 48930482233367) (lf 13422362631) (lf 891817185730150462) (lf 48930482233367)) (node (lf 65424633159703) (lf 8043618184630142189620) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 136354072559706) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563509310) (lf 7231817308207136849932) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1319063) (lf 837753098675372056) (lf 1319063) (lf 1319063)) (node (lf 69823350956087) (lf 8486367065097252634678) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321431) (lf 1103490769484300296) (lf 15101321431) (lf 15101321431)) (node (lf 3408153) (lf 738671708655091732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 7453277327278972731424) (lf 13221798021)) (node (lf 11879637157) (lf 7379562406379015110684) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821732469624815622) (lf 8043681241621995257920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843396968520) (lf 134701986283568) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 12013707411) (lf 837755296490422283) (lf 7453376411968333201450) (lf 12013707411)) (node (lf 35737416605713) (lf 9371783753541599313964) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 9150611991234194735176) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 882806691161735176) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 16643981323) (lf 999907975236354118) (lf 101715631349897)) (node (lf 9076653868811560468630) (lf 8265042163909842763828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 139654620758136) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018049) (lf 7453232280287582666764) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625612834976674545680) (lf 8265042148516679974936) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1144019871287689398) (lf 125356540198966) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123710025113761) (lf 1103472078591655956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 8191264177221939052564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490004101) (lf 3162463) (lf 7453250307880231714852) (lf 13490004101)) (node (lf 1400875) (lf 10469605404) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 136352327729216) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941677) (lf 1103496271069052996) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626131) (lf 1008900880973791243) (lf 891809489148756016) (lf 99516339626131)) (node (lf 3691405347) (lf 136350985551916) (lf 3691405347) (lf 3691405347)) (node (lf 101553901283135817486237712) (lf 1026938369496236108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 891787498916200456) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 6641530511643681980440) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 139650057355316) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 8855446081551400173658) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7453376395475658784780) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 131951596797976) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 9371981917422762115126) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1103486372377247766) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 792716003695263766) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7453205266386399789082) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 8855473066865280729112) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 1008908577555447866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 1103486373316771876) (lf 6912794663) (lf 6912794663))) (node (node (lf 139275) (lf 3391859) (lf 7453277330577507614758) (lf 139275)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362699792580) (lf 9372062987713613070400) (lf 114362699792580) (lf 114362699792580)) (node (lf 7584211025) (lf 5903624711100845686792) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282175639) (lf 900822184887795723) (lf 111063023157322) (lf 12282175639)) (node (lf 103916265447589) (lf 6863008549512073887796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1144050653250650188) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 86322065875085) (lf 8855247886883911794712) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 9150666050922397696102) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490065) (lf 693635712381304852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8191264180520473935898) (lf 2483200005)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8855446063959214129210) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1103512761730449446) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3441023) (lf 7674755353052736733222) (lf 3288604689)) (node (lf 3288719403) (lf 8412526040109193527340) (lf 3288719403) (lf 3288719403)) (node (lf 5167996941) (lf 139651399532616) (lf 5167996941) (lf 5167996941)) (node (lf 1153054011731607728) (lf 7453223270889304653832) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 48929945329673) (lf 119852807847947) (lf 8191264200311683235902) (lf 48929945329673)) (node (lf 11437512780695877238806) (lf 7379562419573154644020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917328870719638) (lf 131956428636256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203773386943) (lf 8781343810401557757964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1564827) (lf 9371783742546483036184) (lf 1564827) (lf 1564827)) (node (lf 11732696719620923899950) (lf 900819986133090358) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 17114587355) (lf 1103503963624030216) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 7010555462912068419604) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3195219) (lf 7453340377673756033056) (lf 319495)) (node (lf 11879637129) (lf 8412580074508629049372) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 12885524544) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906463915) (lf 134703329247300) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 10469212171) (lf 8781559999676346351658) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 9371810775139363586092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 9150666034429723279432) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 101164197281800) (lf 2040053) (lf 2040053))) (node (node (lf 828746454143238280) (lf 1026940568519524363) (lf 999910174259609674) (lf 828746454143238280)) (node (lf 106115288719513) (lf 12080218164) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691900403601495359512) (lf 9150566962934502342742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9482770504547611443392) (lf 7453250294686092181516) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10625756967207516176400) (lf 10201169944) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 175926223028256) (lf 139650191573046) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709957996704) (lf 134702523645972) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 7453178242589612261398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3318163) (lf 855785095276511268) (lf 221195)) (node (lf 10994520700901422022666) (lf 1035913683047907356) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48933166964745) (lf 9371909865326282195008) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 134703462678598) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 1080958476085461003) (lf 936845485422542896) (lf 99516339626117)) (node (lf 12148170915) (lf 8855401020266358947884) (lf 12148170915) (lf 12148170915)) (node (lf 15034097864) (lf 1026940568519524428) (lf 15034097864) (lf 15034097864)) (node (lf 16712130775) (lf 909801897425715208) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 8412417942723020161048) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 8486484157588052852788) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489179290) (lf 9150612001129799385178) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227913) (lf 909804096448970764) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 8265105198911463276568) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595480224) (lf 105565599039546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 1103486372645683226) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 999900282413105174) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 7453376400973216923670) (lf 286725)) (node (lf 15235063971) (lf 9150566928849641881624) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 8855301948771138011194) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1103478676466827296) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 7453367401470543560740) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 119857237147676) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 9371927879724791709760) (lf 5973286981) (lf 5973286981)) (node (lf 69826438291535) (lf 134704133767248) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810733704834072708) (lf 12080021515) (lf 104465953390654) (lf 810733704834072708)) (node (lf 12550824099) (lf 8855419034664868462636) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1080987063388209228) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 5534689831825006821388) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 8412490000317058220056) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834533905444192282) (lf 8855464075059188760628) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 745501) (lf 8855464099248444571744) (lf 745501) (lf 745501)) (node (lf 3195149) (lf 5903633724897170210836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3350935) (lf 7453250302382673575962) (lf 1597587)) (node (lf 15369281699) (lf 8412490002516081475612) (lf 15369281699) (lf 15369281699)) (node (lf 97926681079912863791333380) (lf 126456320278586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 134701180977188) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647179) (lf 3408249) (lf 936849888703545382) (lf 647179)) (node (lf 103915460059277) (lf 8486529180390187106332) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 1035937872303718472) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 5903633718300100444168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429905047) (lf 1026922976333217803) (lf 122058139484248) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 8412535051706494795828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470487) (lf 131955757547606) (lf 52232641470487) (lf 52232641470487)) (node (lf 1941693) (lf 7305586270103599759372) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 100065759117336) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 9150422830154240180278) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393756520526) (lf 1103469878763061256) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326229) (lf 7010483405318030360596) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 7305649331493499338784) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 9150404801462079504412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 9371972912422530613306) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145481) (lf 1103503965905731626) (lf 7584145481) (lf 7584145481))) (node (node (lf 1543675923) (lf 837753097467133963) (lf 7453277332776530870314) (lf 1543675923)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8265123239698251857992) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 8191102041038283653128) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 14362001419) (lf 7674737355146901635140) (lf 84122774184073)) (node (lf 135802102669463) (lf 8412580087702768582708) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 136354743648356) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148553160883421374) (lf 7453205258689818394636) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999903581619568790) (lf 8486367048604578218008) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12953575607) (lf 963870381587398710) (lf 12953575607) (lf 12953575607)) (node (lf 6510338081) (lf 1103490769752735756) (lf 6510338081) (lf 6510338081)) (node (lf 3178785) (lf 7231979442191768993812) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 7453376406470775062560) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 8043681221830785957916) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129735) (lf 1144019866924712000) (lf 126458200129735) (lf 126458200129735)) (node (lf 130857723248842) (lf 134706147819630) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 29139004465171) (lf 810742494416699403) (lf 936849889374634032) (lf 29139004465171)) (node (lf 16174817457) (lf 11543347244) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 15033172044) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 7674701293364533772296) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224881745549475850) (lf 1117015860944044039) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953526453) (lf 117659824472116) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 9150593984532266614870) (lf 6376087579) (lf 6376087579)) (node (lf 3227907) (lf 909828289194442764) (lf 3227907) (lf 3227907))) (node (node (lf 15100813465) (lf 1116976278525280280) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744825) (lf 9150566945342316298294) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806339) (lf 134700107235348) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 738672808166719510) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 8191264178321450680342) (lf 548871)) (node (lf 8338730055520019054755) (lf 8855446045267516456984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 109963645616186) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1103490771094913056) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136196747268) (lf 3244399) (lf 7674755351953225105444) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 131951865233436) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 9371954901322555981888) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361578709332299202606) (lf 5682227753418909384712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447000599) (lf 837769590141796363) (lf 936856486981271620) (lf 47832447000599)) (node (lf 169328347856932) (lf 9150611975841031946284) (lf 169328347856932) (lf 169328347856932)) (node (lf 12470404365078690807826) (lf 1080989262411497548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 6715425574329711493144) (lf 1946378253) (lf 1946378253)) (node (lf 855787295844221098) (lf 9150620987438333214772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1567305452923486236) (lf 9150666047623862812768) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3326221) (lf 7453160227091591118868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3506497) (lf 7453340374375221149722) (lf 872488965)) (node (lf 11611185285) (lf 98966515908636) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 8412679170193105797178) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 1103478676869480486) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 3539321) (lf 7231979452087373643814) (lf 1140957193)) (node (lf 130304007577741) (lf 9371981903129110954012) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175256455500754599946) (lf 117661166649416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507191877809) (lf 675614716802023432) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 12885426187) (lf 882809986475393086) (lf 13745439023113)) (node (lf 1499191) (lf 7084387492795500675124) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 125358956118106) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 6125012663782550487052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846763051944411276) (lf 8412535036313332006936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 134702523547656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 720657310145576980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 7305658338692754096160) (lf 13221601413)) (node (lf 15503515811) (lf 102265050841116) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 900825483691229248) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121000009) (lf 1103490772168654896) (lf 8121000009) (lf 8121000009))) (node (node (lf 5570224147) (lf 1026904284635267083) (lf 7453340383171314171946) (lf 5570224147)) (node (lf 7449600047) (lf 9371765739143089799212) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7453277314084833198088) (lf 2023651) (lf 2023651))) (node (node (lf 88520954912905) (lf 15435874315) (lf 7674755370644922777670) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 900818886621462580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 139653412798566) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067201) (lf 6272640659568023879692) (lf 17249067201) (lf 17249067201))) (node (node (lf 53330676293661) (lf 109961363914776) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866551) (lf 117659958689846) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510288929) (lf 1103503963892465676) (lf 6510288929) (lf 6510288929)) (node (lf 3326241) (lf 7453376399873705295892) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205143287027277830) (lf 3342681) (lf 8191264183819008819232) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 8855337961075482624028) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964805) (lf 125357211287616) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 134702925807678) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182728842672787832836) (lf 94563100622859) (lf 855780692129726512) (lf 10182728842672787832836)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 16643981388) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 882780299661443080) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537361555) (lf 1080989262411497483) (lf 10537361555) (lf 10537361555)) (node (lf 16711622837) (lf 126455917625396) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 9372062999808240975958) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 9371954895824997842998) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 1103475377260806166) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 747680007421476886) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7010483408616565243930) (lf 286739)) (node (lf 29140078338053) (lf 8855464059666025971736) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 9150485882748046737466) (lf 15235342531) (lf 15235342531)) (node (lf 6913024039) (lf 1103475378200330276) (lf 6913024039) (lf 6913024039))) (node (node (lf 11543879812) (lf 3375473) (lf 828755801064947750) (lf 11543879812)) (node (lf 1351106279510458380) (lf 9150548916650155622428) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 110514274869385) (lf 9371972915721065496640) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 630578720528236552) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238889312262) (lf 1026920777309929483) (lf 108863999901766) (lf 10256777044238889312262)) (node (lf 103915996995749) (lf 9150666019036560490540) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 1144040757645852748) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 7010429357724455305228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10477894764999764770828) (lf 98966247473176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 855786745484361882) (lf 7379535399074901999670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 9150621013826612281444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 7231817312605183361044) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 891797394520850458) (lf 1409392645)) (node (lf 15369281669) (lf 9150395794262824747036) (lf 15369281669) (lf 15369281669)) (node (lf 1026930679425286276) (lf 8412697184591615311930) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 1103490771497566246) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731785) (lf 3359103) (lf 882796792335859750) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 7379508371979579588652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 126457259802696) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 828750301493461000) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48929945346057) (lf 1026930672914726923) (lf 8191246185913173721150) (lf 48929945346057)) (node (lf 11437260579116744491030) (lf 8412553066105004310580) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 139652607492186) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884026638398) (lf 7305604284502109274124) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1564833) (lf 102264782405656) (lf 1564833) (lf 1564833)) (node (lf 69823216705591) (lf 8855301946572114755638) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 1103492968507588616) (lf 17114603743) (lf 17114603743)) (node (lf 3424537) (lf 828753600833699860) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 855785095008075808) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 864776895462899740) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 8265042170506912530496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361844068073544) (lf 1103503966308384816) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 14161191059) (lf 864776894657298443) (lf 7674755355251759988778) (lf 14161191059)) (node (lf 62126769446957) (lf 105564659515436) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 9371972920119112007752) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763))) (node (node (lf 6789122479188201341064) (lf 17046683659) (lf 8781650087062056714310) (lf 6789122479188201341064)) (node (lf 106115288719541) (lf 8412616116499787612212) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769369) (lf 8412697199984778100822) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248952545) (lf 747674509863337996) (lf 17248952545) (lf 17248952545))) (node (node (lf 10625756950164750401552) (lf 8412616101106624823320) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1581121) (lf 126456051843126) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 1103473178103300116) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211559) (lf 8781559987581718446100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490135177) (lf 3211615) (lf 765702102512386084) (lf 13490135177)) (node (lf 90067113590792198824411146) (lf 963856087936237596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416071) (lf 139650862661696) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 134703328460868) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321931657349) (lf 1026915279751708679) (lf 7674755358550294872112) (lf 86321931657349)) (node (lf 3691405331) (lf 139649520484396) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461298454544) (lf 1080981565829988428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 8191246156226359771144) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 6862891440528599253016) (lf 120407060603027) (lf 120407060603027)) (node (lf 9150449853405433594008) (lf 8855401024664405458996) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 9150593986731289870426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 891789697939456012) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 9372026953419035902006) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 1103489670912180246) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 720660608680460314) (lf 1204357)) (node (lf 10773348923200854310916) (lf 9371981900930087698456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 117660227125306) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1103489671851704356) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139271) (lf 3424627) (lf 855785095410728998) (lf 139271)) (node (lf 103915728511147) (lf 8412724189696705167388) (lf 103915728511147) (lf 103915728511147)) (node (lf 936859236700815496) (lf 13422395464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584210993) (lf 828743704423596040) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429659287) (lf 102259682131979) (lf 999910180299456586) (lf 14429659287)) (node (lf 103916265447573) (lf 7084369478396991160372) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 119861129461846) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105581) (lf 7674512144379207122956) (lf 2105581) (lf 2105581))) (node (node (lf 103914386186389) (lf 9371756720948718764056) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 8264979114614571089974) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 9372063008604333998182) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 8781343814799604269076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8781559990880253329434) (lf 4630683653)) (node (lf 56628540137507) (lf 7379517370382741323804) (lf 56628540137507) (lf 56628540137507)) (node (lf 43435608825923) (lf 9150593969139103825978) (lf 43435608825923) (lf 43435608825923)) (node (lf 7584145509) (lf 1103478677137915946) (lf 7584145509) (lf 7584145509))) (node (node (lf 5436088337) (lf 3506559) (lf 909818390100131878) (lf 5436088337)) (node (lf 3288719399) (lf 9371756731943835041836) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 8265105225299742343240) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011597390000) (lf 828753600028393480) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 48930482233353) (lf 123151745384459) (lf 8781560010671462629438) (lf 48930482233353)) (node (lf 11437512784544503480342) (lf 864790089602433076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951382) (lf 136354475212896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153061708850118878) (lf 6051252709085342334988) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1826971) (lf 7379562404179991855128) (lf 1826971) (lf 1826971)) (node (lf 11732696719070832541742) (lf 109963377180726) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 17114587351) (lf 1103512759717183496) (lf 17114587351) (lf 17114587351)) (node (lf 3244315) (lf 7453277320681902964756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3227987) (lf 855771896036704288) (lf 581639)) (node (lf 12416508041) (lf 8486367050803601473564) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044291) (lf 963875879145537600) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040878283) (lf 134703463465030) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 1008892084880637963) (lf 936842186887659562) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 900814488574951468) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535523156041) (lf 9372026963314640552008) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 1071957875511640072) (lf 2007269) (lf 2007269))) (node (node (lf 828750302635278472) (lf 1080983764853276679) (lf 1071967769371279434) (lf 828750302635278472)) (node (lf 136902151184567) (lf 1008905279020564532) (lf 136902151184567) (lf 136902151184567)) (node (lf 103972048137830297584074776) (lf 9371927891819419615318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162371) (lf 765688908372852748) (lf 3162371) (lf 3162371))) (node (node (lf 10805813401) (lf 963853888912982040) (lf 10805813401) (lf 10805813401)) (node (lf 1441187619047604256) (lf 9371909859828724056118) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589668512) (lf 1103489670777962516) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326247) (lf 828750302432985110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 352267) (lf 3342687) (lf 909828290805055524) (lf 352267)) (node (lf 10994520702000933650442) (lf 1080949679992700956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4899528713) (lf 8265123235300205346880) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574823) (lf 1103503967784779846) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6641530511650192507012) (lf 1144008871808172043) (lf 1071953475720118320) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 9150548925446248644652) (lf 12148170899) (lf 12148170899)) (node (lf 16107839688) (lf 1035947767908483148) (lf 16107839688) (lf 16107839688)) (node (lf 16712130743) (lf 8191264170624869285896) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 9150287705672744402968) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 8855419039062914973748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 9371972930014716657754) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260681) (lf 936825694213242892) (lf 3260681) (lf 3260681))) (node (node (lf 6644097059) (lf 8412679151501408124952) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933327044768) (lf 8043645209526441345082) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806341) (lf 1103492969715548186) (lf 6778806341) (lf 6778806341)) (node (lf 3326257) (lf 7453340372176197894166) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p36893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c160978066a60720fc3bc530186c20d3297fc69b09fd4bf694f81dca47748ec05652fb858a4812426c8b3109948f602c80ad0f2222c43bc806b000e481a421c0ad247a044a3cac0ad0f221e5445888a30ef2210c034800908a14be624284f2a5e701f497952f787b2295297ac333242d4bce066833324e54bc613f801702cd4bbe017808aa5db49d43f252eb80b211e422947698172135430e87688f371e6c05652e9815a1e44458877900d54b9e02c813302254b960b3858702d94b8e0c18094a5c30ebc0ea48538b9a214a96fd27510ad1da623f80590ed14b7614682daa5b70b9c1fe5207a40e091295ed2bd0159227645a889d0d894b660268094a593016496452d7858e4b561bd83b8a5a749d43fc52d188161182967c0b7259b016403752cb80960252964c03300cd4b1e09980b7057e485a962c059245d4b0e02c8035091601a2960c3d905bd485e02c924910fa1f741218017000e485a924c0590f021ec4924523ba476092295fc18303ad4af63cb88239122208a95dc0cd00fe0dec199816725524ae691f87bea43f0074056921f0ec54ade43e87e89073228c41c4849904e212295ac87d0f854ace3c980ac90a702b427b88530f214ac694a83e0a55f49dc0ea52ad80b202bc0438069255749d43c452a9819a044213bc37b04ed4a9e0d981b0a54b0ec41ed52a3815a16540ed52a19176205e45a8816a53f48fc3e5529d91221f9a94dc08725331fa443e878ca52f0aac9345295915220b22a2c45d0a8921c645a8870a3bb48fc3f24815a3ba2052454c8ab115122fe3cc80ac90cf219c44088bea52704b4188529185de0c428dbc7e1236e0b6a947c1fb24cb499490251e387b6478c40a51efa3de0c3a946c6ef0b361cd2945c2ef061d4a260dd834ea50f0bcc1db8380916f22e445b91f495ff2c242d08afea50b07041a8528385a209c2940c1b7080149c61779270a4ff02b490f87e2a4fb22c43f0527b8266019a93cc8a30fb149de3e5927591461df2936c05d24d949ce02d80ad247a0462938c30f23aa0e02937c8b91029490e3f1924305b946b602291aca4db00c4033478791661e1a900d20105b949ae3c880aca4d30134049526780fe01740fd924f24cb09e4931c7d724c322cc3f1523ba4761f6292fc1ef0801497602e924ea46f010c049476f808601140d747618faa1f743b0876f0ef2211c91b525b8f2a02b23b4c0ad0f221e543b087690ef2210c91bd23700d5496605684530f2a495e4518842a4ab1f5492752538fba21f442352518ffa0b72927c1fb0489493613c924b8516025a924c067000a0442923c08705b649163c3924391661fda920d23d015948e691c80aca47f228c3d6523d8f5a48ee4518794a4731e5c8d481108ffb1dbc3fe52378012114a91ac04d012d48ce0d091f8a46322c43d4476580b61d92917c06723ff02b48ff8778a45b1a7c16f522b91221f02914c4950869489e19783d4a427484c3ea522591621f52911c8b30f7920fe458883ea44302b43de921f91661e4a90ec7c703ad486e3ea88b10f8d1d9606680ad0f221e4c3ca87610eca1da43e387bd0f5a075c0b48593022548663d788910fb5485e0888067242b1ea4909c8b10ef148463e4920f91661e82906c4990a75482e0218096a4131dbc3ee52078fba02b43b78798a40b07ec121520385b6480605687f523ff22c43c851fd835a06ac8fdc04b012d47e6025809290271d2c34a87408eeb1dd440951d5a3aa20528fbd1e10eef1ddc45b51f58dca1cd28e7d1cf102947ce17791f18e220c448f7c8a7100722d440151e98dc247a28f6c82d07b51dde3bb88a50e2147ae37984470a5547a617c832686bf1bfc36e875506be1c5a38ac6dd0ea21c528f3c6dd0ea21c4a8f2c6e50e21478e3bb8828a3c31bc439a51df83a60f728eec77710520f728edc3dd06764766414880d91722032402c10b02b11dc640283dd0ee220b28ebc8b723ab22e440051d385da0c428e8c10f0675227e44f86c48f731be43a047738ee61ee28e7c8b91149473636e8712a397043c80451c98ee2204419d4861917221828e3c8ab1009471616c81d107c1225e45b88b9112d470e37883b50671470600f8027086546fe10182a3051146f61e283909a2b0c6c06a80fe9a27104c2594d0d9a1a343e687863f0c963452687cd190c82344a686cd111a1e191468651bba3763c0c23b8ef48e371d4c38d51bb891a11ec77951b985ba1f548dbc8b10fe946d61ce8394903f22c440f51b38e9e46c61d18728a35f118c3838460a35b053c03c51ab908a46a644887aea34f0e6c17d8324840b081410386da8a7b1c1c231853ca34b054419080fe8a37035c28d51a38d9e1b5429f51a18eaa1c6a8cfc6fb0e3121d64588874a33b0344080519b8dba1c6a8ccc6dd0df21c5a429c8b110a5150e2a186d10a7917662ec8728a32f174c39451958dc208d430851938a7e14f4383918ea3231034259518f892a46362058462a31712642315189893601e28c3c49908c1461624c8502a307144c28a86d90d960c94115c239045600aa8c0c6eb0aae1c428bfc3a50e5108261048288a2fb1b64368836104a20d428bdc62f22d145e63999177914a45d645c88b6a2e71ba42a88710a2e334f42a48d26a2df1bac388516d8e221b04187516b85e60ebc1bf51698412094a8b3c2d70529459627684f11a11) (ReplayFast.packedGroup 6 0x1f0490290271fe23d7403e80cd06661e6483a826521951e66059805d03ee0a4c01c82430fba1f5443e88b10f321db43c687b10fea02b400e808b02320b74201844909c6147486a918721ad4816160807f03f648147ee8f2906f609fc3f287e3114622cc3e987d90fee3fe414780b303f601741328fe50072493c932c2dd0c7e087a902c33303f601fc02e82c1240a3ce41479264a40b0ccc0fd807f00ba0b041bd933e8f830b0484c90251fda3d5403f837b00b60334059828f04f61f8c3f488b310fa1e4c3e180ad02ce061c0c590511f7246b40dc90c12632135485e849921711ebe3e09205204e3fc43d792bd20a604d486c52e5a1b2149486a52bd888606847dd813121b11ebe19992a90f5e22443ed82c121960174132930f20e9481616092bd1fba0ccc0fd807f00ba48143ec88a30fca09e4146902104ca40aa95ec1fb00fe0174160837b04fe1f943f187e9114622cc43e87d90fee1f0c95e80c1017a4c1c0fd805d00860b047fc900b1fc2055403c8499048a4b7630e9006a57b0dec02e82c1240a4ccc19992bd04ca3f847f283d925b94af699a8442a553017419992a88f8340947f680cd21320dec03f82c10886060c0b387c111221f9c13f81f9089741cc13290a48887010c04a443f84ca41ca1ffc3ff087e42cc876902f219e3b947ff9105234a110c05c81fb00fa0afc02e92bd08963f2402581fb00fa0afc02e8183034241743d4925581721df445187cb0f77160c0eb47a9817201bc235924b04f21f8c45987930f921fdc05681d705ba170c272869b0a0644e2225c0cd017207ec03e82bf00ba00c4936877911621d7c3d487d524d6007408982450806112c28e92552261110e05c81fb00fa0afc02e87bb20ba04cc2218183257b4af493382790c261f943f188a311661df43c987f700ce01bc05682dd006a111499c52bd85160a349349082a4ab017495e84690ef2184c4589254a57b019c037803508d64b4489544438266033403e805d02d21efc3de88a311661df43d687d90f261f24033806f25ce091405681d7006a110c30984e5266d1eee3dd91a5826e44ea3ddc0cd017207ec03e82bf00ba1eec93382790c261f943f187e9114622cc43e877d0f5a1e4c3e1926d2592019c0378113015a05a47e49083005a11ac2218183234a44c401384628f7702e403e828b051a48cc8418fc9009a49b40498779030622c43dd8168a4f701f49a0443f87fe10fc84e90991d8640947f6807f06f6033493d92e4a51f01fc13f827b03f20a2c9349072a4f702e402c837b00fe0b043df87c1114622443be87e704fe09ec003828b251e49ec828528f80b248cc9828fb88d071a0c93981190b461ec441283be8d0716842cf92bd077d10fe1ff805d059610fc1998fdd1fe63ab47f8807d01720dec0fd827f0fca1f8c45188b30efa1f643c987f7104209140568613251e403c0dc8fe107b24b041dd869b0d061cac34c9010a66b01f40c181a102ce03247c7528f817202b498c84d52016401c8c79003006a01ac244900c887f0b2c02e843f1d6640a48138fdd017201fc0fd92c7240a485c80e87d9025e228c7cd87e524660a2c13c443f8596017403e93430596431c7f88ecb258e02e48299217025e3eec210c1a125950ffe21083ff087e4a3c84e90991d8640947f68f55058201fc1bd80b9019a00bc147827b0fca1f8c3f488a3116621f43d687930f1a021c0c39051266a4d2e0dc90c0a66b02e402c82c1015a167c9a48112a51f0ccc99a8fdc887f1084947842100fa10fc84e90991d863fb47aa82c106f60164147827b0fca228c3d692a9269304dc85f443f80fa0174165843f1d9e431c7f98f6106f607ec06680af005e09fc3f287e3114622cc3b387ad0fb21e4c00e8119049602b49a3c40308964d1628e861308d243ca21fc2cb00ba01f421f934386f607ec99fc27f0fca228c3ec9204887f0b2c99f8ff0884342cc876902f219e3b947ff8f6f00ba0afc03e81fb01720334017828f04f2499c3f287e30fd2184c45188b310fa1d9c3be87930fee1e3400e806b015a0b740458421087e4ce62739337a25644c48c7913887ff4ce41ff928fa04a40a479c902700ba0b2c03d828f251d0ffe99c807d266e01f416583ff218e3fcc1bd81fb019a4d060b69263a53a09fa1ffc2cb24c603341ff933f9d9602e490b933d826e43621ffc2cb00ba01f41bd83fea4c70b2c02e807d1fe23ca41bd9205051e498c13d533b8d261d163a58744a6734ce481283331fb94ce603e9335266f427484c8fed1eaa0b041bd80cd051e05b413d929da53a1f0299ac07d00ba0b2c1998ff31d5a3fc479480b906f607ec017828f04fe1f943f188a311661df43c987f700d602b416e846b0d36139c27f900aa56b4924412c87d10490ffe902816d256a1f721fbc3ff0e420fda999d0a526630ccc7fc532f91621eea996c07b01660a4c01c8086a657228c45987d30fb21fdc10f8245265318fc16e5327818e04b40885325805210e2991c11f0a814c8622e8540a4ff49fc13f531f804201e28c4c04923114c7623584f6a4070a4c059920297cb2f8c5f2863f17c14c6e02e8244a633030426580aca62f1e5c05653158516482a989c18302cd4c4625b8d0ca577017495d523b80ba0ccc91d530f83ee090a986c02708711e9644887a4a6170f640ea530989f21afa983c3332409)) (q (ReplayFast.packedGroup 6 0x9143c988b30fc609e43e09104848b02b498c84d522721264898406f87fe091403784df20523b3c84e90c71ec201f402c82cb06f607ec057827f0fc61fa4459887d0f261f243e180ad036a41540c3816b038649a487d4799827e075a26fc2c1036a137c8128f39204e407403d828f03f64cda26fc79900ba137c7658f5d20a602e401783d9030e1e5c3ecd2af00cd137e02e807d05820dec0fd933f0fb24c3c13f87e50fc61fa445188b310fa1df43c987f70f1a4b5405c80ad25364bfc26f87dd000a019c936933489bf02e402e807d03064c4c99a802f051e061c03592ef05ba11ac26f869b09fe41aa99acf47027e3df2989c05d2592019c016802f01fe0c847a552ff9f5a3c741479262a5ab0b0475c93351d2949b614792d48f3301f416090991d8641447aa837b0172061c017828f0f3101be12283ff00de40a4767909d218e01f41bd8059059607ec13f87e30fd222cc43e87930f921f0c0da9055016e02b43c88fbf016e01f40e192cb21f6060c0b592698b2a075c09f90f88f2301f4064818502cd01be12283ff0f22409c84c8ecb00fa01740da806f20a549362fc802a80df01bc3cbc13f21b101be0e190db07b202e4037933903b901be05c82c10f961f3445188910efa1e5c3fd806f26324b0423592ff21ad226605c87f3a4da1e863bd88b30f4203ba3f0c299100e1ef644c87f28f2309141ff87910f791f660fd805d025601fc160837b267e09fc3f288a30efa1f640a4911d20b23b6405b849300dd1f6602e812b1d4602e403784931fa51ef63de81fb0fb23acc80e87e11f36012c1ec80b900fe0b04965818324d222cc3f1924ca4d31f240ea924f827e40ea3f0c3d9017207ec03f82c1027249b43bc877d1162228c3f087cb04f20754145828d030649a481047d983f6017403f82c106f609fc3f287e30fd2228c459887d0efa1f643c987f710421f0c99f931303864d0405c80ad249e184c9a183d920de4c6426a906b20ce463c8369061269b00d4244806aa687184c16083bb05b60b7c395868705161a6c8fc8699030645842d1816aa683070c02582c11d723bfc05e83d9015a0eec2d192e302d54cfe160807f03f60dec13f87e511461f643be876700ba03243ee81851d7202e4018924f003a01ac3098403088211ac995c46320cd4c4e160807f03f60dec13f87e3116620843fb87930fca228c3ec805d1d463eb405c83d9015a493c96083bb0c261a6c340872b0d323f5a3dec07f05823b0c812905101720dec1ec81c321824cac45987bd0fc609fc947801726254cae02c87930f92208405683bb0b3a0774901c13f217d1eb605c926c8f2306d41ff424587fe0914814909d218e0b2c0fd87911ec206d482a80b1030e4b54148907904ca43923c8d0c7059601f40fd837b04fe1f8c45987930fca228c3ec81b520aa4394021805d029a01e4927861d21e6126487b80bf015a132c0e190fa848b0ffc16087ad048a409c03e81b520a602f41ec87911eba061c995920321954cae016804720ea0a4c9235203829a3d74813807d00ba070c03c826521b641d499592028f23414c1ec82c12196010c82980bd204e01f402e814d00f2070c86d844303064cac056879111621f1c0ed93398b964362995c4cb09aa435c24c90d48e271bf438952a380ba1f9499587e2848b0b0403f81fb036a09149518f39203a0a3c99bc2790fc622cc3fb9262a54707ec16092a31ece416499ac0b3051e061c96a529ba5360a3c7b3530f818a03443ee9307a60e061c0c28f1ca60f3d1c0c58faca54707ec951828f051a4c161328f4aa5470534160807f06f609fc3f188b30fee1f9445187d324c63d1c05992d503164a8c0228faca5ab01fc1bd827f0fd221f43c687dd000a021a931c2c124c54a8e0c18f4703163eb406880ff061a0c84824803904390916951902b03f601fc160826520420a341228278a54707ec03f805d05820dec13f87e30fd222cc43e87930f921f0c96a816b25460b0482c80bd07b2076c05681c325e3165488f52a38fc622cc3e4879303f601fc02e82c1048a0a3413281c32092424c05e83d925454b560fd8183246e0a2c122929aa57b41640c28fc2a5371f8c45987f705824164931c0bd07b20b6a122c7e311661fdc3f288a30fb2010c02e82c1029a01e41229263018202f4835926589321874833526385820b6c16e83d90c3a1a8c833849920d54816147828d1e951f7603f837b24c6059a3d6d099204a06d482883d9017a0dec16087ad21491ebe03f87cd0f92224445987e70f7a4bc23d6c07f04ca41cc0fc828d236e09fa3ccd29b04f50ffe1ff8799216643b48678fff220a40bc3d7905d019a01f43e080bd0f5a04d489d47c1851a099484147ad83f60afc02e827924ce1f943f18613114622cc3d687930fee044c05682dd0a3a113c898846709321a8c89c47af80fa1ebc7b787c10fab420c13291048f830afc03e81fb051e09e43f188b30fee1f9445187d3016600e493292668f5f0afc021910504ca05543d7908300f20304146913924ce126430e91308f5f010c0fd82bf04ca05548418079051a499c30e827922621f8c24c88b322721fdc35182dc8f331e64814909d218e3fcc03e837b019a017416581fb066609fc93d87e50fc61fa445188b310fa1eb441087c32552046496a83bf02ce072c2d09055037243ea3ccc2c10f5e) (q (ReplayFast.packedGroup 6 0x4a7413f47d5864247e43ea82b305620e541f38728a6cf3f0c09e911ca6c34d849b2c12f027a40329b1d27500d54d867c781371fa54d7e92582789f9b02e43d692cd1f9a3f4c247847d1fa2463c7e74fcd81721eb403380351f994d7605c82bd051a4bb29adc6e10dba0dda9abd357051a3ecc06487ad00621e829acc82710014d5e05c81fb057a4bb413c8fb30fca49d43d652659fa2423c06492eea1db0af40379265036e3d1c75c828f016643b29aad35111054cd699a8078a6833dec979908ea4cb4d04095843f057a481c75c804300f211ac93280a3018241ac8c4849920c2419c202861d11424972932c12b20b207ec1329049051a220c92192650d4641aa9a9c61d22a14d4630e9112a6873f0c7fc813122394d06037934301664d040db8f46a4cb010c9328078a69b1a347805343857a01bc9a081b71e8e3ae414790eda1da4d3299ac1fb240a490c15e827911064cd497992a30d4601047bd91891ee54d060379343009606dc75c809726824b2c0d3934f8cea0ad29a1c43f240e4d0c75c5243857a490c13c53439f5a03249a1534da68241229a1c0432682412497192eea683099482c52ef83f60af414692ee8efb01fc1eb877d051648dc1d281aaa67f009406d832704754cde68a92190fe54cd6351861d211e126484653198fca1e8c01e80ee88971a8c30e8fd109323f3a21fd20720a202f4037843f1d86112c7aa828f030e00bc043878924ea019c09981c11fd94c4e93a92cca5f7061401887d88897112c7dc81c125f63fb297fc7750d894bee025924b25f510de2058436a4ab03340998779265e49540b452fb8266016405e82bd00fe062497d800704f21f9493092750fee4acc96682dd08d6139c34d84ff21794bee05e8133019a4be603387790efe4cbc3e687bb02d10f9e1f383770e920f52976c1f9006609e49768066889702f40c28139019200c43d08066887f481c82880bd057a01bc21f8f55051e061c979844a856f19d415b52f3807207e485cc087253209e221fd05121724294095814d02a63fb47dc80cd030a10fc15e828d03f24bbe01e82790fca4bae3d180eea173010c05e80792172429296ac07f051a07e43be50b9857a01fc13281c120e63fb414681f900b609e493087f725660b7435181c5217a430424c84d521714b062cf8112a55b4bb403550ed807207e413c92b70f1a43b294dc83107b949b6208840f0db549ae02682b3012d49a603392150fe546663a49198a4cf1d3438185b30e7d491e4068800a40f06dc03751b78ea2466a8d3c7d30fc946860c58352a33f02cc01c8293113d43b60c7808691730c8445ac051020922ce2c2808891631f9493c8d14915704cc3f9482184fe4984410435381921f721a5c34b0da60d4a451c2491143494c229477d857a1df244fc07b248d226e02e9206912b01140824769857e1da23b0c05f0ec114f629e853e8fbb0b1c3ee427780fe09da449c0bb25f1224616092c0911b0b2c979488b80f64ab2444c4c925d5221603d92ee91070b14933406b80b201aa033c05900cd01b602c806c80d30164034416780fa059a121c05d0485022e03d808a811f01ec047427d80fe09f213cc07f04f105a603e816882db01f40b6445580be1152229c05f08a5021e03d8086895b0204256445180be114222bc05f08ad05ae03e816a848f0174123424b80ba092a124c05d0491046602d81188227016c089411580b6045208bc05b022d12ae04084aa811301ec044408d80f6023213fc07f04fd12be04084ae84f701fc13d47138dba1c4a440c8ab113d21964558864902322ac40847b791561eda427c8b5109d1fbe45a87ee8a1f228c287476791461d9a428c8a311111f4e45187d28f47228c3d1484b916249aa3afc8b10ebd20ce458884a906320cc418481d90662072405c8331015030e44080c2904f22e442845e9904e17a243fc827112921f6413888c90f7209c43f486f904e21ba42dc82710b520f6413883c90e721f4449486d90fa222a42fc89110f52176448886c8f9b22443e6479d91661e723b6c8b30ed91d8e4598762906f22cc41b47d191661f42362c8a10d89214644d86c48bd322142f4479d910617a22c7c8730b1d143e42f850e8edb217428744db90a2136a061c79d018500763b6801c8ed71dac00e47678ece00723b1c76300391d7e3af801c8fb302dc02c87d89a2b017497d47f3819a044602d81108fd3013c04a471b8dba1c6a3f1c6dd233d1f560288d148f871b748d0460b8dbe182a194c6e106510cae370832a8c131b7c30446118dbe1842306c6df0c19183e36f860e864f1b84193432d8dc20cb2192c6e106491c6636e87188e2f1b7438b47c18df6479a3d4c6e1234d0ffe2098460848b010c0d08094815b1d34394406f87fe01bc85990ed205e433c15f807d03f606d482e80bd015a3dbc147818704f21fa443e878d010e00bc01c87d51dc902b687681b520ba40bc867807d048a3b9426f80ad1f911df68db8278815b012c05e81fb057e01740e1913d015a0a2c8fc81830efa1e4e09f913a8efb02f43d4877d11461f2c0eb85cb227502b60fd82bf00ba09e493387e50fc6184c45188b30efa1e4c056931909aa44e4898918f22564d3489d44df817a032409c818500621fca122c245029a4412122c04321da06d482e80bd205e433c0fd807d057e017403c81c3227a) (ReplayFast.packedGroup 6 0x3f7409992c726ba0cbc81087d50306069c1f3527183f60af409c80310f5a4d743bc877b2042489493e920f009a090c92e827904fe1bd4145927105e6024c1c08183103203b440880c70675423e87d938500de112c847804b009a070498c813902663e3a273c2bd00fe09e492187e524c249d495984e725994c669ae9357030a3eca847d319038202f40fd908f0266402c3519378a11f070405e935d26260a2c0498183034e0f9c8478fe524d7124492a92cc87cf02f419083e7259a1244249915887cf02f40fd82bd0ef21dfc912927d0f9a090c13f81d5065e0de41eb837707ce49ac36e8728a633072498c935f82724d5609f8fd2a6334c4c145809303064c649ab50fb80de43b487cc1b720393efe13f927101d90076037935f003a4274863902926aa054c7df80c9029a3fcc87c812b0086492c16281fb04f21f9491f81c50226148c87d5355808601e424c90f30c3a4dfa00ed35f008601bc00e9099204e0afc0db9053017a4d540958153029a3eec86c8ff1030a03249c0929f8b96148c0eb929f022546e68dc931aa6ab01e48c4826508d61264869907521aa010430181f70c3a101498d87d7106e10a200ed35f008601fc15e938500ba07ec9aa93890256054c0a68f9b26d640ec7ee80c704f21f9495b923f022614742929035230e09942019021007a00729c4c07904ca12648109035051a4e1e30e8882a70b10fc812535f80de4d7c84e90f7205201f48638043036e415405f924b058a07ec02e827924c24acc0e284cb21f54dfe9258882a6bf01bc9af9099204e435c02e82bf00fa03049c2937f025605540a990531f7643640c285d1243b212c90e538589964e029bfc0c1008601e413290750d46492c9bf5381838a436a9bfc1f7057e0b743fc87d324f24c6c30e90d5092e434c020937b8c06087a9afd355204a40e40fd935ea6d70a341329020a6bf0304132902122b71a8c8ad535580c2112a978c04300f207ec97f804324961df23c8c02504751df605e92430d46446a274c04321da02f40e4843f03f601bc3be84e90256492c05e81fb00ba0af403f888304f2490c3f287e724c249e491587cd25663f0c12187910d020614064832f06f244840eb816907aa1cf497844e9887e010c03c84e925ff1264977d24b26a913a602190ed017a10fc0fd805d057a01fc97f90ed00de49942748fcf82764472274d0ed00de49940c28043087e07ec92580bd057a09e492187e70f9a446c27481d6889701bc21f90ed089607047e78ead25de4d4e09a8efca5bb4b7497f52ef80de10fc876844b03823f3c75680cd009602f40fd805d057a01fc977818326fd4bbe037843f21da4b2c22552dd89964dea7e7c1c10096054c03c826525964bbc7e7849925ba220c146936aa5bb4d4c09a92dc9f9f02f40fd805d057a01fc97f935f017a3f3c9b5cfe5026a42427e7c1fb051a3f3c921535f8996402c09a91589f9f1a8c7e752ef8306099403c92ef09320af40fd935f030602f415e87e50fce49e43e6925d03ae170c9b581fb051a490c34d8500a5df02f49c281fb00ba4bbc9c0538583f60af400280cd1fca4e0e14692a304f14e0605e82bd00fe4bfe45f92b726bd4bbe0fd82bd25de09e4146908f0996071484952ef817a1f9c91587cd25fd456e14692429f9f07148ad444b889604ac05e81fb00ba0af403f8fcf1d46061406492ef1d7a01349bfd37d26bd16662cc85952573044c95c8168a6fb1f9c930922b0f9a4acc0b481d70b2a4dee0e28efe9f9f04ac0fd82bd008605349af80bd00ba0af403f87e50fce498491f927924561f34959925d0c264dec7e781850192075c0b4859525de071413290929f9f3f4c7c780cd022614742928fcf0932119a9bdd265030a032497fc1d702d216540e2915b0ba24572932cfd1099607147ea4341865e0d0499b8eac889707ec15e9265089609e4146937b04ca4bfa225c44b26f73a8c09d8efc88970eb4021807904ca112c97fcfb302764242225c2bd0fca49e492e81fb04861bd43f3922b0fa602f402e807f051a4b5492181cb089603240968791007a05a41be821f0ece0cec2f2850d25fd49960fd82bd24ca09e4146828b0392482c75e804d01264c660d58727075219b42f685fb0475499605e81fb00ba0af403f87e50fce498493c922b0f9a4acc121925d065e499498c8ea3030a03243c881d702d207541bc859507ae0f5477f873d0c363c0298cc2bd0fca49e492e804300f2099424c931926d718748465319857a1f9493c925d017a07ec1469243089606140649318a4cb07ec15e87e524f2090c197805d017a01fc93092b30fce1f3491592651d463bec0c28791099613340ea83791dfe3c041eb936aa4cb07ec05e804300f209949329379a496490a9b5c73d07a9499615e87e524f2497402e80bd00fe498495987e70f9a112c0c281d709d24992903c40b08d143b621f81fb057a43b405c936b240e3d1c147802f04f24adc3c688850b1a021a9bbc067005e3d9a9bac1371ef94c4e05c81fb057a220c13c92430fca191c98953738c2611a47ba4fcd83f60af444182790c261f9493a8fcca6d7481c03790ed26d607049b8cfe126df04dc836536d827a41b29b5d20721da10fc037935d2092013405c82bd03823f84066906d249607ec44182790c261f9493a923f259a044c235847d0a3a119c833536982ce)))) (q (q (ReplayFast.packedGroup 6 0x42fe1558096a173431c84c9025003a42e40d08fb9019243943ee90bea1cb07e41309072a1b30dec0b350c7830642e600e9025213201bc85c90bf836e42ca85ccec3252e41cc01982c706f64a3c3f2927500da124c85f406f80de429284ec1f904f2469c10f508f8306110a82ac1010212035419250298d3217cc336500d8ba213ca7f9c40508a101be133801d803a01bc8724fcd90fe1f7a7b0c05508653b3e162888324ba0a2c90480930f0200b4036478d8f0e1f22037c01d00de432a271c02f030e1f6226fd31b0036114a26dc2bf0c361a7c345443f8bda19b21f3d25308ad02363d1878880df0074815843f02560f9c0fd82bf00de0a3c13c92b70f1a02cc03f805d003a43b40c390f3117e136c046803b1db244348c4911b09c6490a21fc01d20560f9c0fd82bf00de0a3c13c92b70f1a1f9c3e680b300fe017400e90ed030e43cc0eb88bf09b6023401d85c309c2443476c911b093613f2037c01d205600747b390ed07ce0074037843f1db2137c39ec13f2239137e26f873c8fab49dc0eb44df89be012c806810b0fa9137e26f8fc2887f43b400e806f087e13a6274873c8efb457c26c915c8e7b07047fc4681a236126488944e9826a447221fc43f09d2001487683e7003a01bc3be8043017a447492581fb00fe0afc02e82792486220c3f292610d36184c91f92b302261a042919121223e1cf434c443fa1da0f9c00e84e90efa00741f390ed262a10fa274c01d09d11df697881471ff110fe02e80bd00fe0afc0fd827924c24acc3f2923f019a044c3b3851d0892100c88991870ef90076037801d087e427481490c71ec201f40db905501623f34767908f005e070486c8ff2a0f34cbc0b448b381621dec3c388b29f9b3d8484e82c5205241540c380b11ef6099483c4f7b85224bca26dc02f015e42e221fc01d00de0f9c15f8fcd017a10fc8138f3903f60a3c13c87e524ea07047ee84db1d6600bc099806689b702f481381fb057e3ce4147827904ca408401c92a2887f3dec26d8f5d229e04cc21f514f805e061c05e8fb380ce1dec3bf87870f9a3df6044858903ad37fe177837e89b70afc0fd84db005e43ca26dc1c11efa0afc05e8f29019a4b1c19883350266136c26e81891bfd113e09981fb00ba019c3bc9231244a212c3af92e724ba100c28e844f26e53dee05e8f7b1eba3b2c0c382651f6600e483a50fb897e02227d9c2bf04ca41d40fb8293010e1e243c687d324f21ff410f932926353dee05e82bf03f63dec87d802d000a453c7d990f6a29f43ec09a8efd000a00b40fd80bd057e3ece7d9828f030e09e43f392b724561e340b48585011943ee0fd82bf21e63a5487d81c11e5143ee15f81fb21e604b478e80451f674c1409580bd04224b540e593349ef70afc7bd8fb321ef07047564fb3817a0704794828f030e4bcc1328fe49ef707ec05e81c9057e017487b802d21f63dec7d9815304ca01e490293350932220c0c390f98c3a3dd27d9c2bf260e43e4982803704ca3eca87dc0cd00fa02f474a828f030e4df413c4f7b83f602f415f8265240a490c7bd81870d464d027bdcf7b22b63d2a87cc28d25e600f478e50f783f602f415f90f31d2a4c140fd82bf270543ce05e8187051e42e27e6c06f21f201bc8768899836e414a21fc1c11fe10f9e812843f21310076037801d07ce427481490c71d9e06dc82a908f11323f3487b50f1861e200c41583da9f9b423c05b807d21e23f3403e90d9819a4362878c2c503f60174016803521e2025c145827911061f94930861324ea4acc8c792cd088a43ca86cc2c503f60174033877924624894425875f02264d1c92e508f82663f3244cc0b711323f360e08ff29c8717440eb4899819a01f444c803521e2390c3bc84912599390e162805d24624894425811324ba132428e8613240e43ca44cc2c503f60174033877924624894425875f0226497426484032689112e08991a90ed50f9e00e806f07ce42648138ecb057e01f405c88991f7607047f880cd0842414c0998fcd20ea012c0e08ff101720afc84787790f0248c43fe8113012e4b94721828b0566112c16e869b0d3e437439c86990c4a19b2847d2cd092643627e6c13300ba07dc96480330ef21dec3b19231244a100c089931b0a3a1134309846921a9226681380c9006206dc829818502722262225c2b305621ca21f3c3e7270a007403783ad21f6112c75992711f36012c0e08fdd02664032225c3e721f64e14037844b1f9a07047df804b201b492c05e81fb057a09e492187e50d3649d4966846b09fd3f369af9319009a492c98944db80ba01fc24992cd0ef248c4912884b25ce497429185250a3e186c30b888109b53efe09f813320191eb6205843289cf00a421a43e787ce04ac9c281fb00ba007403783ad0f5a02f47df8eb3207249c47cd804b2076123c2e884e7259a0a2c3bf80930f9a4afa7dfc3e70f5a04ac9c2806f08963efc025804d26313efe09581c10fab492c3ea4dff817a49ac05e915924aa124c96647d5817a07ec02e82bd00fe09e444184e70fca4984309900b24ea48fc95980cd259a4b9c222846b0a3a119c8a747ad82564e140fd82bd003a01bc1d690ed1d6640749ae8151029640847cd8fdd1f9a013401887ad018e0a2c3bc877b012649f490781831f7d0f9e9c2801d00de0eb487d908f1bfe3acc9388f9b0382) (ReplayFast.packedGroup 6 0x434c301821f05160ba41eb87d925f6060c8fc8fba87cf1b3c38b424787ce091a227c2f90649111613e801d1d960df613390ca84fb09ec00e827d06fa111481583e504c24084162807f00ba4bb4964828b0ef20ba4425903f038a40f2222cf75036e11149bb877f0f9a1dec3c38f6720b200bc0c38f7c888b07040db826103f60b142228279089e01fc02e8f4b0ef21dfc42587cd038a41242708fe50b32424a227c2c500fe00cc1488f291e8e03342274f4ba592019c0178f4a9eeb06dc1628f750ef207ec93e827905163f5c82c91fb210e3f0a7ebcf750ef24894162925d03f649f413c828b00ba01fc425932f24620f940e082e9038a47ec7eb90e503064232872c0c902d2421c7f092c120dd16660eb80cd0b313f5e932861b0d5e3f5a7bad2c900ce4b340168f75217e41fa7bac261092642421bec27d06fa007413d8f751e720b140fd844504f20a44810826120553dd68178f75203a40ac16281fb21ca44fc3bc877f244a49f43e68d1525c209fa89fd2c904c24082872c2c503064a5c81092ed211b0a2c04c4f75a05e0b1497a8f73836a3f7271cc7030e9a16cc3a14681a5560222270cf4b030e4122224d0e51ecd0df600e827b04fa112416281fb00fe01741be844504fe0dec7b7802f00ce1de43bd877f244a212c3c387cd24ba06d482e81870112075c2e184e122721404357861b227d1116162807f00ba1f94930927524f24acc03392cd24ba00d4017846b088a184c7b9918d1ee90df600e827b04fa112471c91051c720b1434081b520ba042c16890871f92012c0498183211a453c16281fb25921de4912927d1a2a497413f86f506fa0cec8add1d907b542363ec82610066420a843c0c90062061497c4e39858a07ec03f805d06f638e413f81830fca498494b927524f24acc9648067259a497401a846b088a184c843918d211943968d08fc288930b140fd84491ffe0dec71c827f03061f9493a92c900ce3f9401790e488930b1490b8333220a0334224914f84c2420a224c2c5242e0ccc0fd807f00ba00cc964877924624894425875f02264974201851d0892443630984692261439694b8f288d030a2c15592ed210509f613d801d04fa1a0485c503f89b2132c81f86af20711a0634090f721ca3b62876c1871ef6098475e50e587ca033416281fb00fe01740db8eb921ca4df413c828b05d2071477f876509b2132c78086af1df543960db81891d711a0634081b7058a099c87690e4a1e717b430450ed830e4162872cf7b04c641fa340c1b703821a02860c6710d2619aa340d0c304ce0b140fd807f00ba423c3408fe1038a403c860925b117e4c5c93c92b710e61f3468a827f04f207540eb832f06f20a2c1eb85cd07aa0ba488d872b0d361abc3469010a183071480784d90996430487290108d03099c162807f0d0241640e2911f0eca1364265912121cb446c86cc6af09fd430626a84cb200e126488d4681858a01fc82c81c5223e1d9426584d50d0109f600e827d21731ebc75950b380ba4c9c3d892091a291ebe133902a84fb09ec16281fb003a09f4839909921663b9475c837b0fba1ce43d780050f0a3df2859c2c51ef6098c133907ea133020c16281fb0306061c9838eb920ba01141bd827f0fca48fc3e992a91fc24c3c0a3826301fe4124186803905220872839c2c5103f07ec84c90c1058a07ec1bd827f0fca49e40da82670b2b4ccc68a427d84f60b140fd807f00ba09f440f90731dca3ae41bd92bb0f5e09fc75681d70fce498491592b302d616540e18efea0e70074861827b003a430402182c503f601fc02e837b0fba4aec13f80c501921f949309279256641cc1338fc3028e01e468a925d065e4d4409484990a7242e2839c2671ff1207e13e827b103e3b9495d9072903f09f413d881f1ede4aec7d9481f84fa09ec00e8267103e06844dcd10503f61f740648fc284fb007413d82c503f601fc02e90b321b236dc7728e951d720dec13e818504fe0ab41578ea30fca1f9c9308393247e208c95992a91d5a070c77f84cb09b23bec78086af20521ca4395874d0776073c76c81491371436684790c384ce3d9a860c267220942f6162826720fe44343018041213942e6133911f0996446a859c18304f60b140fd881f21333b941bd827f0fca48fc9549073836a3ab240fc27b058a07ec00e881f1ede40961bd827f0fca48fc9548fb3836a3ca240fc2c503f648dc14582790fca48fc0da8267220a4aa47fc427d830648dc0498eb900960614751427ba04a01bc761827d1eaa09ec40f907320a202bc0178fb2a0e706dc13d46b18d661ac4394481f830e06dc828427b80de3b0c13e8f55015e426481290b31c72409484c806f1d8609f47aa80af005e0074033818720a242cc1bd82c7015e016403e877924fa207c425827b05163ee41749073217a1abc86184d9269541ce265934a9f730f5c1f992d7036a4cca13ec01d00de3b0c81290992172414405b827d1c7242cc7dc802d006642fc8394fb9816e019c3bc877f24624cbc3e681d703823fb406692e702d2164c0e290c09c731ce43bc8067000a001c3ee473986f60b1c997927d21b2005c13f427d816e060c0c292971f7241cc02581f90066024c033828b055a0abc3bc92ed246249f416382c904fa42cc861837905c207047f688ab244e38e439c8728a17342e485250c7809a)) (q (ReplayFast.packedGroup 6 0x6dc0da81b91dca3ab477f868d86f6033419986838d0649ea2f3c06f000a04ac00e918904c60b1412285951e724084819803905220d02224c4491d4606d42f344498f5e11240c18267036e26e2224c267036e110c22443e580de07ec02e868d1cda3acc1f28efa90430dec4108fb89cdb01bc162801d04c646b47369021048a3ce401c8291213a220c301861d2066125c81a4e6d803a165403749bb9ece3dec83f4595a35a099c13182450b2a06dc4dd4595858a07ec1bd827f0fca06d493c859493770b147b7908300720a4484e88830c061874895849722611a3600e800500de1a34459c1b526851a36346875f84ce3aca346c4e103f6017413383e48bcf3ab40988efc87cb06dc0dc8ee507ca3bfa270cefb04ce446a037c00500de3b0c270920320a1176620b84150db51386002806f1d8606d49a48fec87cb132c13d427d87520c9213dc07f058e0dec93f421da4c209fa002c01d04f609f40508005043a3b2c05b9053204e0f9483a826121950f960db83e48883484c98d43e583ee433c1988335836a3fc2198c33325524864121421d803a0df4002c27d04f60cd405b80af000a407479c821d08423e6a10ec1b7205e3dcc19980c71a2a4864088400584fa0cd405780b7014209ec0028f47043a07ec812421d836e3dba002c27d066a02ec05b809d014209ec00e8331000a10848359059009622c470881fb07ca07041308fe12092033499b8033065e13840c181a726d21ca41bc86b307aa1d3428040058662012c13e8335017602dc13d81fb01420074220905d1c2241ac1bd88b104fe1f9493a923f0fa649e4954925d1fc2034482c81490126060c0d387dd07261ca400286b300da191c4dd409380964a5c04980ff20920a2c1868033043911060fd923303420a2c15782ad04f21f9491f92791a2a0cbc0da8441089a4ccc882444d87e605440f9935b0bb1110689c92a920150cc613e833504f60cc405b809d014206dc7d68031019207047f084410ef201b4235848b08fe4184833804f0f5911060fd805d246248943af811324ba100c28e844d0c261102270c5e709c207047f045e789161fa483044e183f601740368ecf0ef2184c918875f0226100c28e844d088311a483343e3809e49b4219433184fa0cd405b827b03f60274050805d066241747d6837b019200c413f87e524ea49e43b3840300da497423584410c264caa198c27d066a09ec00e81b5014202ec1f1809d0662032401884e11ffe07ec04e80a100ba179c011804f2256122c0368779246248943af811324ba101428e910c8bcf39b44588095034a1ca42ec86b30a0113860fd805d06f609fc3f29275247e49e43b3806d25524974201846b0882184c231900686633f241988f8e87c707ec89c837b04fe1f9491f92a9036a402a19ac01d066a42e21a0c60321390cd613e827b003a0cd434684e107c63b6402581c11d5a06dc75c80bf1df603341f281fb01420d04971936906f2179a1f1c1c10142423c133804b11620f8c0e281fb1ff2447c066933726d20cbc1bc83d51e521f9413c828b246e0ba40d3874b11653ca691f81130a4644721f1c3e307d622ce730872891630abc04b44e189c21a363468e95016206dc75c468d84ce06dc346481f81623d9a346cf6701624162270c4e11d4606dc2228ed9014206dc75c80bf1df603240fd936906f20f940e08ead21660cbc2f3c3d5038a1cac77f85e7247e044c2918efc8bcf028c05087e5111e09e414582e90d361abc9a64599a0b202fc88d44e1836e099c0e0809d0146028482c80bf2236098c83f92bd1ff207ec066933726d23f0c1978379007a13843f2888f04f20a2c91b81ab07c60f54174872b0d361abc346912089c307ec02e92790ece4974201861323164d4219ac27d04f6007419a85e7103e13842cc88b11d2a02c475c48b1808a099c45844e1903e179c19a827b04fa028c050801d11663ae405f8efb1db207ec772837b04fe1f9c42f87e524f2138406881491a2a4974197812903863bfc28e86130c363c0435786990e563bf42e585aa9167012c1339105116307ec050837b0fba09fc06287e524f2028468a925d065e4cc4309814720b201e409480bf26a211648c5911a903f007413d827d0142207a44cc32f1161179e13d827d0142007440f90990bce430c74a45e7866a060c96545999ede02c482e433584f6007419a85991371112688281fb0891166613d81fb003a0cd413383539dca0d4c75144e183f63b94756837b2552477413f4335866a41cc95e4335866a099c222cea3030a3ae219ac1b504ce3b94756833186664cda13ec27b003a09f422284e12196409c2cc81c11fe203341988f5d005e019c3bc932f066a05a44598898866b061c44c43319f7607047f880cd00fa0174130804b20ea07dc01992c924d21de43bd877f066a0cc4918932f0ebe1f443e681130a12179c0b481c5036e436c82987bb8b26075a2f3c18301260a2c10e821f0622179c9ac4599a04e166401880670efe1f343bc932f019205a40db87bb20a516660c2889889c309f4865827d04f6111400e9027219e13847ae802f00ce1dfc3e682cb25ea3fc40da90530386061c0eb933921b51386867902705964bd47f8807d00ba098483a81f700664b243bc877b244a212c3e8931b0c26186c30e90dd21aa06d40e1905321b6132c86b86af231e) (q (ReplayFast.packedGroup 6 0xfea359c1790af51a363ac82e708011a0e2f885ef0055179e1ce87288b33078c2f04595a52a0f7214bc2d7052d14d6142866889d317b430544e1850a0e3a1c2c2ef0709134e17083f8889b1cec1c8444991521c421c3c2f3076e0e1a222c05d108e495c904925b00264c6a21fc08109a6212a1fac78710810efe204847f0777114c1dcd30300d50df60c8808686a70b041ec83b8866b00d405c848b00d50abe2f98666855b02cc25d803b011509ee9818068848b021c3c681d6843b0f643ec416b86660442049c40b0a721182031c673087d007614681f92485001600e800500c60df476580930f2e414a049c33506fa4cf4765406f809e025a031c005003a01bc0b580a3043a019405b80bb00c602bc122906b1e8e4164708901d058a07ec095827b009622c49b78fe10382034482e837b04fe1f9492b87d324f2024c68a925d0306069c19786130fba1ca4094801907ea1acc28e845105d20984833828b2092463c84e860320c109ee9b68fac848b091413d812b055e3d9c91981a100960ab434642afa6ce09ee13d82af26ea3eca157c2c503f648cc0d0828b055e0ab413c8899089909ee0da9360848b06d4805813722b1087600e90b9048a05ac0378005003a087413d83531db205ac037800502560074131804500f212641dd881f1d850eee002812b008a01e424c92ef00dd0d4e16281fb04ce3ae405881d11d2a012c45883531d5a0704772837b04fe1f9c41183bb0e56070c77f872f1e021abc814435384ce4d4a13dc1fb06a6099c736421d848a05ac00e8599043a099c05f8efa848b05ac1df827b1d6609142f38f39016a40e213dc01d00de0efc13d8448877f09ec45980048683431c137427b803a1d7c0da834100de001400e827b0bce3ab40db80cd03720efa1a0c16b003a0d0405f84e0877f0b140fd8ee51dfe0dec199827f24f61f943f3923f104604642d083be868305ac0378005003a0d04222821d20b1111622284498b2a3b62222c2c503f6099c7568efb1dfa033405a8e95246606dc1458ee504f206e419987e51dfe48fc1f2c52302310d069a1827b84f60d0409882671df90d061338eac84f7099c751421d84ce3ae20b5c005043a0d040b5924f203905ae1a0821d000a1a0c00e800500de08741a084e910d204fc89d812b088a0f940e380d110d204fc0fd805d06f609ec0b5832f025207ec162827f0fce208c3f2927924ea4574224877d09aa1abc8a885350b021e4c174828b04c249748488033213a190c0354869858a07ec82e837b04fe41643f2927520da09842499049104300cc035479387ae0fd41f683bb072616742d185df186905ae16281fb06f609fc3f287e724f2208c12592d7077e184c0e5872b02d61abc34c44e98682001410e81c309d11cf62fd924c888b1114341c1c109d1112639e9058888b11240e1868303f6017413d8445027e4564265915c889307ec02e82d10892071c13d85911f7e1e4a3d7c02701aa035c23486258c4a18ac36d479383f60b141bd827f0fce208c3f2923f20d63f8426480cd026e0ccc93d811925ae0efc37785070a560f8441888688d071e4c82e44e99f7e4dc2224d05d02663ffa1f2c3e502724db2222d06b099641ba1f2d3551f590d0610e8005068206d47ee813720750d060db801d000a01bc10e8449088a0d040da81b9220a0b140fd805d00fe0dec999911f09d23fe21a0c1b503720d048d28ffe86830b140fd805d06f609ec13f87e524f20f9480784d909aa4044803925d0d5e184c174918f051609848018fe5006a0d021f2c1fb058a0dec13f87e524f20f920b5c2c503f601741bd827b04fe1f943f392792456208c125816b077e168c343916088930b140fd83e90f5d111600e800500de087434181b708920b140fd805d00fe06d40dc8445227244f426588bf256e09e414592331ede09841489082888b0b140fd805d06f609ec13f87e524f20f9422247af87e62084882468d85564152341c1b7036a06e49b282c503f6017403f8fc91f1e1a347ea44e9819a1a0a224d105058a07ec02e837b04f609fc3f2927907ca06d40dc8445a016132c80743e58666345210ec06f03f6001400e83e5043a3acc75c83531db23acc2228ee503824d4c756444588920b1427481fb00ba04ac1bd827b088a09fc75687e50fce49e441189b9058a03446db88b103863bfc26c8f010d5e40a439583bb07ae0ba415687af0e521d3428147af91620b140fd8d1526360cbc30e81291de2116401585fb0cd9112676c8efb08923b9416284e90f5e26e68768e948f5f0b140fd805d00fe4b72274c04b00a23a544dd8ebc889307ec02e827b09963bfc22281c31d5911160fd82c506f609fc3f38823019a0ccc3ee81cb25ad0d4e75c8ea3088a04b487b8352843b01bc002801d08921ebc09589b9008a099c03c849909d20872761cf472092419c148938689d3099c274421d858a07ec9a8910524ba0dec10e87d69373098c1628267137204ac02192ff00f139b67e18fcf20b1112600e826720560074037826704c639b400e800500de099c22484e989d24162224c4490256011403c826704c607ec02e8ec3092e492c85e4ec3a20a446c88984c904f539b61628f6720b241fc4ddc1871ef511263d78267089207049a149b9a60e26ea224d2bd13710f960378005003a0f9422485e71d660b140fd805d00fe) (ReplayFast.packedGroup 6 0x2f4448488b805e222a255c4c709553b2e1d48ecaa4d700dc9355319876a4782434c36710d146f61cc91bc8f2b1d3c3ca475f8ce61d7a98ac753204d1a563a586948f731d243dc531391be24fe2c6893ea61f013411d530da5f6249a983c1790af94c160bc92ff8af61b641ca52fb80fa01fc1c252f984320a62979c6750ce623e2978c30106994bbe1ba919aa5db1bbc39850e5878a1d023cac3c921c909ee3ca8003002a09ea972c6d70c714b8e2f686730c154b8609991daa5bb485403452d785f60e6c1c851fb851a498a3b0c3bb0ec1407e2dc81089f4f1d343a14f4980a2041a79dcfa72061367e79d8f49203d1bce37986e90dde367a8ddc9ed0b0e25ea6cbc64d0c8e19446cb4cdba37611fc8fd4cd38c7e19343258cda99a333546698cd0a583486408b52bd808a03440a381008bef17dc01544ab880e12d4255520587561d5c9024f8f80623e3a95dc20104a54ade14282b4a553152c2a88d3ea21b188c88647778eee1cc2951c19303ad0e261c491bea52f02f44214f3b8322061479d528f8e961ca293fc4ff200e207a93dc52902250f8616b83e0a4e306943945255816e4952935c19101620222932c037031603ba92ec7a30f7d3d1601b80b11e89495609987d500cd494e2d3924f90f61eca926c1f70485492e0cd8094a48b19fc1da8fdca487490c76b84892215490e23e846f1da949063748710a46711ec2438eea87df1d6c39483ef0bbd489e24584932291485e0fd889aa40f0b1492e52058cf21ca2901c17906020e428fec8a71006474a8fdc4910926454a0fec1ff03fa209a8fbc5eb0c15477636a86cf0a81476e16592f48d571aac394501b8eb2427231dc803062518de31d86cf0c6d3d160c8808c9e6f3cdc80d818b1e893cde0c881851e6d47260998f90a3671b94398512186660b2c7804eb183ee4482748c3b123e93a3e7478e9103163ac2747c191030a3a3a046c089011a03ba8d8c77125210eee00d80070775469e33b8608a34b00d40348427234320dc3bd43f587ea02228b6c67b2365458633d8728a1e30bb4878515da5a60b728acc3ad06a93ece37c8fb2a2af3b7409a8ea8a18b04b47544fa59f4a04cc09c8f8a9f4b3e940978fde8233092c90c8118a177455c85d86192189455e30e861b22ad453e1da91e1229b0f6c89fc831118144f61cf8179035544e61cd8728a2630e641fe512b8bd618e2332c6630cca18ca890c2bf11351d863b0931aa23f037c06a81aaa23710142378450a22707dc886c2cd263543de279936310ad43b60218078a1cb1c143a050dd873e1ca286dc56f02d9435e0668118a1ab016c45f50d38a26433e20d86da8d7b15d468946b98d721c7c35e50bda18642f437185110b6604242d990cb837614fa861cd330b0a33b285ec6e91a4d42e60b183809dcb0e6477250b396da2a2c07489f0a13b0e6439446958d2a4266380873ea1271c2c36d50918eb646c2846c4690941421e37f83630e2d420e385853e9e831c141e48f40a0ff1c9c8fe5075a37e018a839c5eb0c1141be305860900aa3a52836c42d085e00aa835c01f2619419e1da83dca0cb1bec8085063845a0cb2220c44100d5204e3808812a0c30e84192505d83e2100282cc6770e51414e33e8732a0a31a4435b504985da03a4188503f8e0e4c8281ec68f10e622fa81dc8a710064a2a7c2cf851e0e061c7c350398dee47427a0c74f0e850efe26783be9e673d04799500f8dd640e27d3cfcb03163dc27a0d00f1f4e062c7a05017a39222f2799cf33202d40d681a833aa0730cec38890358eea22ba3cbc6e10f2d40ce818905f030e3dc2442c02f00d24aac442502f8dd60bcc1889247067540ae37582f3075e476a813c6fd0e2d409644088bca04316cc2ef501d8dfa40463aa87169e673e540c88f32a01f06140c38f169e93062c7a4500ba42a0442105c20b041a1b6a803c09707560252801c62308ad3ffe06688429ff30204268884a9fe30b2c92d4fed81f60cb22d5c5c90b553f967f285c90ba241927f2d14d0b9a418a7f0c2a1012d3f7637687329faf44442429122853b0a747eac20305113f3e1ee882b105a200c454916c9f93011c03c4cd98c9e192c66c4cd38c8a19243208cd2916f22dc4524fc3896e12d478c45958b2a45ba13dc27b08a13efe79081371e0d1b06259866e867f157c4378782866f0cdc360833e9f7715bc25547eb90fe1faa7dcc62f04a53ece3a491cc9f3700fc0774f8f8172019a3d0c4890f4201a27bec0c7019a3c22421c05b10853dee02a802a9eeb1d3439f4f738dfa3dbe3a991cc9ebb17d438486da9e970af40fc828d04f13d1e26b861908a53ca692282dc9e03490408b4eff85f20ea41934efba38e20b2772c3c106020e3a76cc3b723ed3b3e1b987c29d9703e41934ec3845a0c9275ec7550e510426288857a8207042400f81029d7319c43944eb38826118a756c5df038a0fea751c7510e5110ee33b86be886310c4011843a9d2b10342194e6da39a1b3c3054d158392177a2b8c5a10ae130d61d8838293770da419649b982f206ba459c70b069d22663ac82e70d6d21a61d082350659211e3ad85da904706e42ed481f8eae1ca23f3c07702c11f963ab84f90bc51f7617683b506751f6636a860b0c12015420784328f2f0e84394479387420c9a3c6c28523691df62c8857a8ebf17b4333473b83de))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbaa43d3c11a6952161cf83d122b1520e2ab89f0a9031524691547f8b122f12a3ec1eb28d917de38386db0bea17daa3dc39f22b305c41c8452d90c245d428385a10a5a1cd40859158a8f305e41c8486790ce14b245bc6e5116d4a361ad83f98eb20fe2224d28d089222f2a3bc54915d5505e1769416a8eb0894119802aa8e71c2412885f528e3116c31c546f8b1233c2a36c3710d1951ae22e849ca8d31fbc41554678a263d72a32c1c50d29218e18888630a59518e98b885f0b4d51860b181aa8f2301443c8506586e64192a2fc36f0e3151760e98a1a9ab7165c2cd8d5aa8b74c648eb939ea82f0864a0b535184324d4414c436586ca1c5aa2ccefb06211ed640187b4a8af0ba41364ce98b1233a2a01c179280551561b79198a8a72f544f8810f1a4551462ec8468a89f06ac0d6804b020945e68bc8710a89b155465d544b81ba04a2a24c7010e81511e1b68eca8c1b08d430654458a261b6aa21d20f1081510602781aea87f41b4304543d86c61c62a1dc2570c7150e616a82d3262d50de2c48b5ca86b34fc2c48ceea867162467154318a224fa2a10c707284150be22e84a2a85b18e412c84a0a85711749c1542985da0ceaa13c7092841509633b91f6a84719dc308542188ba18e29fac70327e9507e04b81aea83b00840148432a837327c2c48cb2a83308dc30854178fc20c3aa0ac6f10e65504e11e940b85da1bac19c540998da154c628534ba8164d2ca045411a7fa0e3aa07c1eb281b06ac0dd815aa817348469f854d1965502669485471975501e37286eb0dce2fd2307c5f1044e183aa02c3fb04c20ff2a01c39f072206dc0d55401a7fa0e424e8c5570a92154c4e853ffa7fe15442ac8cbea7ff27542a689fca7fb0c1c184802aa70f4e1c9fa53fb85ae0f6a9fcc71f0e814fde077921103ad4fd63a783c50e854fce36c86d1079e0d3a947c6df0cee4a3a9f8c6e523e14fbe36f83070be21b6a9f6c70904a217ac31a53eb8cee3a8a8a6d14d0e654bb62d092eca7d3118431c53e7a6c60ed48a65351a6a21fc29f2c301079e0e42431c80310c54f8e16b821921e14f863f788a68ae3058c2b853df8cf2179a9bec59726f94f762c4858319f94d5e07481cb26ad34269ee85850b0634229eecd770b1234029edc5a10b2e359a5e6c589179931fe9ed8c630b0a31fa9edc5830b123182839c48d090e11ec8a34d618b42358221ac053086934462f882270c152aae33b907295472aac2c68d1095034f6c540858915454f6e2c6858b1a113ac605e8eb08b8b0ed49ed85cf0b8a0f7489f91e0a7b70ed48b79371114a171c8ba91e0954b2a942c4858b14f52d865b08c630b1a296a5b0c5890b16295a552cd030b1a2a7a541ca831a1616345524a838b12162c5414b5f945a2d7c2c68a32945b16242c58a2c946b2d842c68a34a7b319dc20d4a758b0a29d29ebcbc50b0a2f429ead3d50b06161c54453d59a5a162c54353c3a78634da9e9cc6b0b0a31729e8cd310b0a33aa9e7cd37279b161467853cb9a5e161467453c984324f1e1da90f0a6d74dac29d53c18b0a33ba673d3c10b0a160c67353c599d6162469d53c38b0635029e0cce50b1234b29dfcd2f0b0634e29decb690b0a2d72978c25125e126365678b01021e26329ddc6c70d9218ca9dcc5291e454ede5ae858d145d4ed60be83d10af61b443a143f985ce0fe29d9c70906a14ec637e91e6a75f08648f7d1ef22dd4e6e1cf817927354eb63a89086a7571c1c22e853aa753163467453a785ce4c229d2c67d26c54e8e0f885dea74308649cfc2ed061d4c161cf9304a19f10648674ebd87323af29cec4f90d694e6e2bd86cb0e514e660428298a72f0e6418083c107214bc638492f0a72b4e5453a858915114e562c5858d19cd4e4e548858d19dd4e4662e858d14b14e3e16882b4a6af0ed49ab538d901a0ce27d8c27308860aea7cfcf9f1f62061c792538b82c604229c4c51902fe15ea9c3c6d323794e161e787050e854e0e3838632a5374a6c460533f881a4cfa9c0d1b5037a0e3a8f7c2ed23dd4dfe0da8542839f073c0e58a0aa6870e8c9a1463b8c761c42537c64b0c9e29ba0e6c1cd14b94df62cd8d56a6f32064224c6e508914dde1ad834aa6eb06cc2ef5373875e16529b8c3b50b294dbe013802302094db636e87530e514dae36a8632a6d3144c01552b1a5621c429b3c7570bb54d9617182baa6c71bc41da8732a6c305c40d651d5a3aa37fa20dc41b081a18229afc20d0406182a9acd35923a54d768eb8732a6af1dc48e9533785c24cda9aac6ed0cfe1cc29a9c6fb0c654d468e38312a69b165c2cd8d1ea69715242a98cae8c7718ec453534980560c249a3c5150db5358e2d08d629faf3f5c76e4ea38dba3a8a9a2c7570bc13af636e8ebc870b0e148ea928a916f22dc388534385c20aea8fed1fd22dd4d0633f8fdc9e03016c780533f8462183a99ec81722d54ce6118860aa66f08c415d41cd839a271299ac07702b1326e0e78c9aa66715244f55331876e4a1c995d2a10e6543de05d90f69db31bc476c424581620912993c0d1267d227e059889e9fe301747f84799816e1e622d5c4cb0b550cc61658330a56f19d495b526581924992913c47f244d4c860f685dea007135c8014cd98c82336287dc0b521f540863a6902086fb00dc1be45718a0e15c2984c757261109de16382769123) (ReplayFast.packedGroup 6 0x1c24ad5c251250956a611a85eb064a1c9c30555a78bea117c31c55a589f21292ad1c677046a34448ca860b0652104402980f3005540968128734ab431b64369853eab3f26142ab8aeea96752cc57a4f5d8dc23d7243bc5a702d2488c43b559d84a21c24acdc5f30c6956661e383f6ab1f0e84ac75597874208d4ac75595896215e2ac9c62f094156468b4826a86af0d5c8f4558f86ae113aac6c055239154063789500ab1715bc81150178de2405c8f0476b880e01043b552e980b24ba2ac4c71b23361d442815587806203240c280b702d254c403455858a46545288dc4d52235560e264852522355606267840908a155fe24a8092aafb03240b4420d85120834333557b8b961e62abcc099012a013495b47a180621e82abbc095004612caabac5ed0cd155ce34986b6aac3558441555718d2619a2ab7d0a90666441aab6c0b900d555ae05783be8a6b17cc29a55698db20e42ab3d1d72521559689f950c889b1b4c36881790d660e7c22650b985e642e2ab1c39f0721558640b955f85de0e02aaec55723e1556e1b8815eaab304b41ee555785de209aa90c2f3075e0ce2270c39d09c114d633a8534a66f0e8c99b5517825a5452a71c6712a4152661d494e2a5d70e84a4c52b7873a4ada1bec0b106f908a633d8228a4730e6ca8b43658dfe1d4c1b2512182624baa886c05d2241228602d92388ecb01f43b246238c4622848865555890a00d40344fff80fa3ffaaa9c2e3045a09caaa8c04500f13b0e1d38ec2aa9f1d342ef5465a8ca204aaa6c6091a2241b2aa5c07709fd55261d38728aa8f014c219554585de47c607491f0a8b35164a8655439f8a3b740978ffaaa830ec48a65505a44e54147775155a2aa11fc782553f869e095c1aa54f7a9b653daa9ec11b06a154ee2b391f4aa7309641a845f18f7e48fc86b43e38cee1b7c2f883ab04620b8c308860b05761b5c36783e2aa6f1c2412893e8aa6b0d2c12a860b2a671b5c367834eaa63488c3bd45f18be213a2a97c62d0db554b62c885deaa570ed41d88b98aa53070c2ef49a1876226826bbc67723ee17ac1288d77046e1eb2a93d2a7035d528e67393db8af206fc2bf4d778e1218e22f8c6df0cee54942f6906f0fb2528c67342298be208a430548b5836206b406988b49abb014c0824c9da7b635746bb4c4d989a3272a7ec1b703515116015817528011bce38594448dcf1bcc37343dfa52a0f7a11cc23929f93d7617c8f5ca6bb0ec49ae928aa18b16b40844fa59f4a3adc8628e9eaa4b0e7c40f5523851a0f6aa90c6910cd1547e1468dfea68f1c1c9a3546f84124cfa864c721036141ee33b860aa0ef03dc02b4d41a8de35027b1c1c507213d7e39086b69e9b3d348648f63052241ea7a6cf4d051a0a4c7af4f4d9e9a0a3c83b4ac1876a0ec4560551d87620e02a88c58918b92cb61d78b2ca8631b44a18533f8c6e52bc1ff417782ee4cfa849c511212513a6a8884e8aa37015430455198cee414287dc03b21f5545e17d8326aa2319dc2f6906f2a154726206802a89d319dc2744ea5aa223ebc8e48ea4aa2b031c0895513a7b212caa88cebb1d5e04e47f14ebb825a04bc75d4419883212ca3b8c771061d543e40b889d0ada0e02a7ec3a929f905be0b781ab036a03823eec6f10fb9313662683af17f154361d883dcaa1717b433b95098cda080ca7a550789621d7aa82c4711de9540e0669296aa034e7c92387dca9ff05cc2bd50358dca40d48f254d9a9b23f2aa7ec22b29e253f2a6ac70929b61b6a5dcd4d5177153f607a8326972f0ec45cb54fb881653c29ffc67729e927464e893fea9f30d4406e86da9daf11dc2488ed6a9ef1c2c9a354f5851219b2a79c0f5005553c617e82ff0055536e18194daa9df070c0af54db860a00aa8bcc9cf0aae32ca604c6e522f11dde3728776977330241db8bb89abb166c6ae534da69a536aa26c9f7289a34fa942d285069953b60db81bd035553ae1d8873525420e0aa74c5c102e6077c0d554b5a96a31d2a73c70b0a2a0c1436d54e583be06c2a71c0f906594cae1d8932b07052e6e1d883b517355026a048c74a9a74d8ca698732a9b3536480054e1a20e43a41ec905aa9bf0ec41bf54dd875e26f2a6dcd210b4234b2a6cc12f1dd109ee02f827aa9af2ff41db8baca9ab0ed4a69c3b1174d53460e1834a8e6f0ec41bf92a10e6d533e40888bc81ab035406b86daa99b0c141a654cb837206aaa64d28b07624752a63c5ed267319d499c54c5a3ae1cc2a61c0db0a8153061d89340a67f14642bd46e78dce35aa597cb1f076e2cba97fc28525fe0a142f686750cda4cfc25952ff875605e497f94bf838a0e4a848c6752121357e5bc8b5b0a9e267a666cd5f199a153c50454bd9a5627e42a78cbca97731a4628854f138152e62c289dca96f15444fa54b598d215444e04d1f93da154468f49eb8ab227aaa59caeb0aa22612a58cd1f0a9a32c2a57c7070c6952b669489f70a9e32ea29dc541038614ea571cadf0b0a2b8aa55cb530b0a2d3aa54c6e50dd235b2a53c6e50dd62fdaa52c6410c962e32a51c1790afd2d962c28b64a9431d4c843549f83da178a232c40b08c952761388fc904d536763218d9c8a5b1bbc296549b8c962dc2a4cc3670d19525e0878ffaa92b51d41925493876a0f6aa48c64b18e5523e2c28ce2a91b44fc399548b876a4a6c9b154898df6)) (q (ReplayFast.packedGroup 6 0x14c44c0873113262d6c59e898314551cc6189880710021ef48ba873114e62b94aef829893032f0c59094c5062514c64c0898d0a620c4c4c78b29163e28a42a78447039641a2298c80710021ef443094c517d214c45fa498d978e16345214981930226344ba8a31168626644c1c1cb291525d64f48995130626444cd8975076a111c0428f6c93d3043c2a78eaf08fe40224c6c99f1abe2de45a68a39021e072c7f149818626201c40087bd22ea21843988981131a111c2988a09199a472a4c6caaf162a4e6468b45319302111c298498199f62a649cc8b008a63141c8f585310a9e26344f49399130159ee7998c0f076e2efab3bc1b92cee5744a0d56778ea219c435a86912cee59e62338537239959de33887510d7e336c133919aaceb120c8a95673a0de10c2b38c58d19d5517e24a8608a8b30b9c13951cf84a209c27cbd16f239e45aa6cfcd9f1f2d4cde33d93369e873d0c98c50158df6517a7e0c2e30d6d18ce36986d70c65196601786591f4621f43c14fa1825e3f027ccc2ef28b13cfe79f901503163e8277cc61d1df13cde79b8f98acdf097c31c52e58da64b92b36cf0d0c063c62b35c18703ad134e1d184d2ac071c042f99602acd308b4a4c54018cf23a8a610cc210b0e293a0bfc02b02fe5002b33c5890b1a29428dac027050a0c2403191b502fe12cab32c285073a598e04a82b8a91b0e9c11682b485e30ec4a46950c81cf0bc40738310aac30ec4ab0950cacc316b42ed565f8e3a1c8c35f4b87a94a2e143228b86acbb02ec05c8e52822b031c08a486b907e21aab2dc179272d4c0e9819580acb307bc2ef56578d3219a2b2ac58d13b9594e2068438aca312242478e74ac9f0afc98d564d88623972b25c5c30a0159263f484a087eb02d4ac084b707e909a61298268ac8f48c4a8a555581765552b20c5b71f4d58ce38e87230d6d50ce0e285de8a731b7c2184071a86614e403896332c82506ab22c641196d590e40b9286ac831b7c32785531a7158ceb1994330e3a58fe0f39630ac6750cc29c80712c66038c39286e1139e2d4409d813d01d22994b1a81b121da369ab1dc71d2c6f176c0dc85e2ac671b7cb1b40718dba58ec23d848700e25134991d6352c6538d6024843680e3038c36386dd0d964c8c038963f2c825914b21853f02b637dc1b0825f17b638d419981c51cd159160aa8e5cac87053472e56418dbe10dab1fc6c70d9615040a68e5eac7b10c46d9563b8dba32eab1bc5590c9e27c2b10ccb50c9632e229cd4330a725884b1696372c731b7c36e9624ac6f5884b1686dd2c2250d296dc7250e3a4b6ab1ac6c70d9606e40da853eac671c74b18c5b50bbd58be3228a16ac5b1b7cb0c96112c5758a43209483a90634e2b14cd3b0aae27cab13cb7313ee03a454856259a8e3544b11c63f1a99588636386cb08ba14eab0fc58919d558766748d38ac331b7cb0c961b8c8a192c6a156198dbe585e6a296158c82352ab09c11f02b14c8e36386cb023e584c29f4539a8661b1c3658539023e14fa29cd32300ee038c29c961383720562991c6c70d964c8aa19c6dd1a521b7c691864b0c9e349c657961128663482b08c71d104713e441187e4ac1f14942918e7eac1b1c241aa560b8cea58262f98668a70f06e40d99386a71f0ebc8b583db04ea4e3ab03c0d5005558160df8578a70717cc22e869727050a0614091b4ac071a5c31944e78042139a3cac6970f2953dea7b802a8b7f1c0c2df8742ac0309ac136807706ed3d8e0df8f62abff1c0434b8634abfb144420c55fb80b2016c02f8eaaabf3016405c82bd262d57de1cf8395062a0c2408255f58e4e06b2969d2d3259157ce2cb91b290cf1bbc4338734a7ef031c9fb55f1876e0bcc1bf54e38be6538a227c359089d478e34882aea27f06a480381aaa0331c940d54c0585960922451c61d0596228a5dacc99180a0edc5da4faf8a4a545a7d5c29109762b9a7d1c0af00d53e7e8b583af23c52196408886506761b0c2974f43a27e419a79acf35031606147a14f359e6a064480c4f999f323c6a7c9cf931e1d188e7cf86231f2f3c847ce81871f5d188eaf88f9303ee3e643118f97030e3ea27cccfab030e3e62311c4d70c453e4e7c981871f4557c678c8f0f1e36135c0fb8623880a11bc31155ef88de2992af6c03300d11fee0ed87cd0ff5455e8ab813f02663feaaf5d22302d157a60668112abcf03340b455e5874a06b2105c20b05114b4e96982da9d6b11ec23f8eb48ec318743b055e3892a4b42229c409099e114aaf0c02f00d1577e572808519590e061798380abbb488c3e455db8c0a56ea96acf131e1a4b5478852fda5fa0442aecd1890bc5575e41e878eabab19ec304543d8dfe50f2ae9c3ab0cea4db2ae8c7530bc5390e05f8e42a227104c23444458c36444c3ef887d0ca500562228453002a006c44d55cf821a21da806c4752019573633b8898aaeb19ccaba55cb80b6017419e55c9a47e1d9c2849514ab8f16bc2bd55c581a204a28aec0b922ba01aaae1c055264a08eaae0c1eb074a51b2adfc1e702bd530e28a94c30db556f68d994cf067956ee02a823a87cf0dbc11a95bb064a1c9c39083e70c1556ee36986d70e2e1c7c30555a386da568a224c549089156e6a78802b01e60c9aadbc40b087156d61d092eb06ce06dc1fc55b387360caaad8c591229d56be1ac95ad85f2) (q (ReplayFast.packedGroup 6 0x3e1c7dc459f836a06cc0db87f31e0e3c247be8f1707660ebc089807d02da167c92d5069838206f40e28f071efa49ec791504b8ef23f344555005858648b27e6c82501724b3471ec4931e410f9671e83e49e6f019c03680bb091611fc78f8f19231e3c6a1f2cf0d07ca20923f9c1b503663c1c3f98f0887cb0f947468033065e02e4033877924620d4c78a83431e0e49a413d8f371e110d4e0db81c1037a3c2c1a98f069f7f070c0e281b91e0e09ec78541db9e421a3c7468fe71e1604d42e58f071e2a06ec12f82671e123c3c789807d00ba0f6405e8fcd0f8e06240ed468f9e423efc09f81b51e150ef634781b71e160ef409988ab87ca3a32347c3e51d1a1a3c03e8f0903663c2c099827a8d1f3a3478b82cf115604cc78a8f0b04b6095c0dc8f131e1a3c8c05c869f0066136439790d525d221cc23f848b09221a3c78d8f191e3e184c8c748ab9d1a3c5c167827b1e1606cc0dc8f091e46136445580331e1a095480280b91e2522ae0dc8f2309b20b3c02d922f017220968348f12877b0f940e28f2309b206f47848e8d016e412c7ff427ba0d209ea1a9c8ab1e1109ee8418f251d1a02dc78b8f1305820f6485b832f077a492439588250ffa0d4c93182df06f20a2c34d82090d323c44317837b1e364b54784827b037e3c8a85bce8d1e2e0f6416080b71c7a3c3401992d3051a3c448bd91691e36184c33183bf1e39420e74680b71e2e41a4789869f11221fe471e927525923c32834c25b1e290ef605b83d9256a0ef213dc0b708fe14a426a827b05820954789500580fa4014962504b9d1a028416782c31e2e3c4c0db81c1037a07147858f071efa3c8c09982551e1a00cc03387792462411e7c992e69fff3ffc7c9c5231e413e1e7c3862f1f263c6a7c3c51d005211a47c38f1aa00b00cc8025045898e101c2564fe784960f9612f8f1484973c3c0db8f17036a0b2c0dc81b31e0e3c8c1998f7d04961ec4904924d1fcd092e1f28f208233016c199811924b649cc93c80170495046600880130231214e2658852a00b3c5412b8f0c822f1f6c8d4811702260ccc7be81bd1e2d3f9e7998f0c9fc7006400d811324324c6a7efc04908653f46089801726353f36160884a9f6b484c1244fad8826461a7bdd26d1ef53ea60198f849f2707149dc4f89802e090a7c3c5251e413e1605d806a9edb3c4c27bc2671e29030606086a309ed3cfe14682dc8fd70b2413c87eb0d153cde0d98f0a9e6b01fc90b4991851a220a220c61b08822642799c2651e291106001801308813ade7838fbf25e93a3e3458e819f9a4c6a71ec2571e2938de93187fb87b21fea67ec2ab00dd321e6438eef08f2452a643c46d08e63c0a2a9d44d22f215642a989ee989b01440804c038b0e33f2530cc870b0e29825dcc5571a712ed633c82e329192b7604b81a895ab31bc1d88c2495872b0c5688ad50c82313256acbb518920ebc5fa4ad197e6325c1d78c4695872ee45618641159f2b3c5d983b718052b3e1da83b117412b0e5da83b507622e8a560cac115862b441db8adc95832b0456783af15a937e60848d12863b0c745cb94dd1395367e95d8272863b0c744d94d5fa0b63adc09b8fde999b2ee46264c33a2de2fca5cbd52b29ad2d0e09b813d027e3e1a58fcdad07b236c258ad59f15e92c0608f815c950b049c8414a45948a3f4425d8f1e948b12fc25a8f1c94630dec13f4a09817204dc93449e9880a3d1a4d1c525022d268602a8438910b02bc442499b809e266636f9652932b014c08349938dbe00849924991859a48f23ddd1a924561f3408987bb02d1263e6fc8e7d1bc2583c03847318e62186c30e8e808e6338f430c8e368c471a44acd453183ce17721f6c1e70bbd0c764d089a2853f1b743a886710e521d448e696771f6619c43a886d30d9e1bec37f86fd09fa59e42ea919b038607140df85b1053e19b41cb91910966009c0119007063a0c7c1ba8104863b06a41ba80790a623cdc6cf94bd08f659ea14fc7512cee3ecc27e919b0d9e16c40df81c50386175437d96790dfa1bfc338916913220c7435783ed053e199c8c884b306ea0dbc13382610052009c0118289020a0e7c2988d9f1e6652f4a5d83b5134e263c4ca86228a63264c752950512f10c76b3b875109fa264437f86fb22d206fc0e281c30baa59e437e86710d6e198c398898d03520c7410892e30a62264c2188a651516180c32190b7200a44bc1998a44932725ec542854f14c914c62188d9f1e6e3ccc29889931f0a3e4c29283331351264e79a846f139d14c621885311e6a11bc4bac603196914c67c28f93026a14941998fad1e163ea425d8bc6863b59dc7d984fd0ea206fc39885d5132206a44c686710d6e19f413a919b0b6207140e186fb2cf21bf437f86e30b221b744c9898f1f920c748df82a312ea3a9480d8531132b04f4747498fa5c610c44c78fe71f6a04b4825498f931e04d409d8f8892eb3f2418e91bf05463a9480d94bd29762904a2d8a2b12ea28c24c9d67709fa06fc39885d5132226342d881a92375264680382a700420a241cf8098931f06a482290471e7e57ba4c6c75125dd260e1da8b9693032f7461683af18ed201e6198bdf075e31f2398c75123360c7c39883ab06ea040a398c7510ce259dc27e919b0d6e1bfc37d91690d9e1b741ba831f0cc619c40819525237e53d498f826c8a63) (ReplayFast.packedGroup 6 0x9e2003c33325823012001c27b1e1e001c78f8249000604647468fe71e16005479181c3038a06fc7838f171e123df4165833300fa076c45084e50145076e00a8f2303863c1c08c8e8d1fce0cc4785401582323a34001846b000e3c7c00a812b00f201242418f18802b001c78f81191d1a3f9c78585cd0996092413d8f0f00ba005478381c103763c5c78482cb00fa4c5c3e683bd03b900560038f1f0996000c2358249002a3c6c13d8f0f03b606f478b82cb06660d4c30984671d66147478e80811e01076e08c8e8d04f63c3c0ed82bf1ed9076e78480071e3e132c1248ffe823338f4001c0071e3e092400184cb1e4604642cf8e8c82333c8413d8f0f000e3c7c00184cb1e46071478b81c31e0e0ccc0dc8f0b037e3df412485d1026a028e1de92fc8007001c78f824b1e16000c78b81c1037a07147838f7d1e4617341988f210a46028c0894003800e3c7c124824300063a3408c824b1e1609ec787805d05964c5c3e683531e0e070c79185cd077a076c0ee43bd87b23db20edc1c303b63c8a1a9c27b1e1e001c78f824902320b2c91d4331826a3c8208cc0071e3e092413d8f0f00fa029478481bb037a06fc7838f171e463e4c08c400384963c2c0038f1f049209ec787833100fa000c0088f09037606f47838f1702664b740b5433184963c2c0038f1f0492090c13d8f0f0b3e48f479182cb1e2e07040de8eb71e0e3c247be92cd0efe06243dd424b800e3c7c124824304f63c3c12581b3036e3a347848f1700fa0b2c91e4249817602fc1de42438c26005478d80071e3e09ec78782491d1a3f9c7858331092e3c64790861b0ba23c9412180151e3609ec787805d06a6444c28e83e5262e217c68985630b76169c79143e584f628c47874353800e3c7c78e8a45080e13cc42a884d09590cc600a8f1b000e3c7c13d8f0f08c6119c75980230816105428e8f1d00f202047e1812b023e3c1c8868f17037a071478485811e4615bc6504249849209ec78782cb04823c5c75b8f1506a50926790868f0882000c455424380fe02041f28f10802b090c00a411788da3fca00ac0071e3e005478381b51e16070c79185cd1e42177408b84750a42275408f8cbe8487001c78f84c9002a3c1c0dd8f0900fa09ec787805d036a3c2c05f81c11e2e0b2c98b885f24b6495c0e18f2308d6214c34d8f210a4216ac22b90030e56184c34c8f24822f005478381c31e46070478b80071e3e13240ed40159e42001c78f84c904f63c3c29280151e16092c0d981b71d1a3c2478b80bb1119005629280071e3e11d42e88135002a028e3d9886f0ab5005609a827b1e1e268c8348824800f0054789800709ee3a3200ac0071d1a3f9c785827b1e1e0afc05e80a308d6126424d8f211e363c6430e8405002a092426a87df1e4621240e184550a4a3c1a051c4ff000e3a347f38f0b017a09ec78782bf00ba1a6c7998f0d014607dc08b918900f259b4a118023126e275c12187f90fea49e4425931b0492184c8c58f1a84873c2c05e827b1e1e0afc44882df1e2e072c0de81a914d5045e13d8f0f000e3a347998f0d03ee0b441358fe71e1602f415f805d025605347908f0704861fe44488f17037a07147848f2300fa148c92d81170492134498d8f1b1e3a184c759424384f63c3c15f923f24f2090c98d83330c26187478b8f1b037a119c7be851d0225028e0038e8d01460cc4a128f21231e11ec78d433180923c8423d84371e35028e78c84871e41001e13d8f0f014602dc78581b5036606dc7838f091e2e0ccc34787f306621ec48d4800724121dfc79b86131809091e357850281570ccc30e847f0a52228c00d82468147028c13d8f0f01563c6c30e847f002a0b2c78b8eb720d23c5690a92cc81571a3c0554eb7836e070478581331e0d02ae0558f1d0102028c790844184f63c3c2cf8f2309264b343bc927524623fc478b81c1037a3c1c2918f7d022502ae13d8f0f014602ac23584951e3200d42208f25115628c616286631e2122ae347827b1e1e0174917807d1e1206ec0de88aa88830b3422040ab882609ec7878eb3235e184c0558f19006a122c0358779244a481c78881fb8be6198c31a40ab9d6613fc33885f32ce5028e05180ab1e4a167c79184d509a23c6c78e81fb08d63acc34884fe83f702ac79280a30b3e3c8c26a8f1b03f61de434792cc8b3f09ec78781c3038a06e4783859f1e2d02ae05180ab04f63c3c26c8f2303860714455ceb71e2d0926055827b1e1e187426a82491e46070c0e28f07104b0ccc78b41fba44a48c4055827b1e1e07ec3099207263609247888017104a3c1c1998f17036e071478590471e4520960e18f2309a20f963318f1c83f748c493e80a304f63c3c1f28f1703f63c8c0e181b91e0e167e9708f0a87cb06dc0e081bd038a3c2c7838f7d1e464b9c268851d22263c720fdc0a3015609ec78784d11e3a3adc0dd8f090cc63c440fd8a3084f722ac347882504f602f405c83bd9e163f9c746427ba0963c5412f82571d1a3c3402c8fcd1f7e1e0479187fd1f0e3c5c1608ff91e3a09ec78381b51e160f648fd90051e22198c792427b9e2a097c7c38f1705823a347e687810ffa3efc791927500b20f9412b8f0d20964cbc91883bd04f63c9478581b30b3e3df416d927b051a3c6c8bd8f109f0f412c91883e5038206f48348f071efa3c6c1de81131e4a)))) (q (q (ReplayFast.packedGroup 6 0xb2c163909699371b94aa24ab19b1e326c558453d8a2204240dd853ca56b559c748501f876222da568c5b9203e1c0c0de8742959f2b3c56852a9a18a16b49ba529f8762557a537ca6f155148661c0837f2bd248649034885896e2212295c5070b4214aa94ec3b723c12f7e37586e517bd4a563278d869b0b32746c250038be6400a8e5c1d323953c5601a8f14a4fb01fcafc527381724b32909c6d52425411625a90449f5312447d452698eb64e8a931c75b2cb1045e26481169c7b1d2c71e525386da59a2926c5f32bfd081e10395daa4935864b1c523d815e57827d1c02f1f4548ee38395a6a45f04c4ac2511b8a42446a916c1852af948ae33895708dcf1c3c37350f38ce643ca8f1c67123c544860639120a4530e7ca225221860a53e290ac67129e9484e28b9430a42302e41df5209803e4c9a75dc1311d751b9e37286e693d727aca5651fb8b7a4ed28f8d2532a29367e6cf8270a3d7125427e51d9816259aa8a3c4991e5140f60f283f69f13008c013812908b201e2794c1532aa105ae91f92791f1205aa779c135253d3bae0598f29010d27a623889e8990f1cbc81e4937926e321c23e847508de3bb249bc9371dd612242408ef29dd7451c2478eea926f24dc8a451d7881648a28e5d50d252a3df28dfc3af22ad46864088338a30f0d6c799c74f1e65416636f9058a2f70dd43f15179875650028b0c7530e2d455e1799038a2a7071439d510d81c6518285bc70708ba4daa45ac25126ed225e45a82ba8d4b1ccc44b86a4a10719fca45506986ea1c6a825c6df22c138e62a894969aef06dc71c4aab9aee2aaa823d521110645aa81dd2952a191fee05e87fa926f24dc8a9503589fe176a802cd8502ca2aca801c697055e19bc33a82089fff1c141e9834c9ff30e7c7f8c179283d3a8e1cf8ea28d1b0e8c1fc81b70d193f9e34c866693d73f9c2a689ea9fcf273c2a88cae867b043c19e4fcd850e083a3dcc6970f713f0e3aa83a106d63f061928fbf8da61c5a799cf330e853eee8ec83389f2719cc3084f8b85e622727c3c03b084a575c0444f7d8aae47927b6c3b10dca3db439a88b71182173c418950c9edb16442e3810902c65582670d03b23c916ae2d586349123152492047fb8ff622424e9c64d0c963382356c9d30b0a2732354c6ad0d521ca27a3c13b1f353cfe09c95869e6f1b5c182830320da469a79ac7511f813cce3a781b907f53c96b0281809e47008401281009e432a344f980e916dd3c7e3ad909c9e3b0da48304f1b89aa172c290845110d6156a78cc7010e852e6e5cd8c6898b70ebc1db8c5a9e2f180c03691a108513c56244957b24ee028a789c13b1c8648447cd47a181921e82788c4d11f753c3e0d6804b03553c36028804d035d0ee61dc95809e17035c9b44f09873a3c1e14293808f6b03a40a087b523a53c063ab8eb89b3b19c433a82e89b2f32746c9445588aa365c6ce864f0c9236526cecd971b3a366277ac5b129fd3ade03b82729b3b17f46cb8d9c9d530db4a4c4e9f8cea0a141ce82b89d1b19e411793649c7b1a4c3a04d838ce2478ca718d130cc935d6aa68d110d0641b4a0c4d6da73e475c9b14d5f8d2214d26acc3a729e20caa4ddc3a1137534b61d581aa9a431c84b1f4cd9874e08b42274cd3879238e2668ca8f01d22dc265fca8701d22da2602d2a9180a155c6904c05a55234a2522c5931ad928c66ac859b1ae527566ba8d5b1b05252e4a589f69347550c4d18f8b027a3aa24d1c13702623a7a4a5d33313dd1cee3ad83a50e7524de64384851de9228e03d82bd051e4802450c67909fd0b161628f348fe7455c6af47bb85da47c23bec6e12a911a3e18087ba8ae31fcc34786d30da215c44508ce70f7634e461182f3076e214c4f7877d1146478445d8803288e2dac18788ab84224b8a451c3b705e61b8c36885910a4615ec19d81632c86203a3bed1e5114e205c3be47bb873e1eea450c7071a4121c6339828720da43ca2b8c7f30d1e1c1c3718571101e229c45d87110c9645c44388d20911b02f490048718dc61c44369917313de511c5b582ed104a0edc1da8c2318da0e7ca3e48258676148c8f045718fe61a3c3838701104a15c213cd5f1250e09e494e816890df033495c457190e2200c6908aef075621bc696934d0a0e223461183ab0d9e1b4c3258d3d0cf20a142b8488d8dc61b4c17983b710a640944f786012516511c5b5486f9a42205c40186d30da21eec61183b710a627bc4378b6b2522557c071816329d215ea437c6d3288d214e1db82f3021e154481a477da50e0edc0b1877d116d20963f9880327421a3c38386d30c26192c690894b1a7a2daca2389ef021e15448b98627114a22bc6369175101a20c41da931920ce0f6c80783370b4a02f416982f511351fce3848bd28f773d8c359468f8e023502313c1e125d516ee33a82850cd915c63368395094e15c22d5c6d70d9e0d322cfc67b046247da27bc12b02063e921a9c0bd06a513961d283fc89bf102caa344ad837a53f222bc6af05d10d5e1d0835688ab334466c8cd319b9110617d95b287cb00d42428f84877b0af479f43538586496a060c2bf099211dc30e80c110ae495c93c84de86630d841fb427b8cea0aea125c47f1e8d092678a81128487436c268922083bb18a431886da83b7189ca9741198e7e1b3c33340a3816e04fc03440158592) (q (ReplayFast.packedGroup 6 0x18d2516c72110452826141820e902b0a0c2fd820e8f633eec1ee45f18b0e2dea2dfc3af102a4b9a2d9c983183116a634b82ae805b00b451683ab27a904562c48a7c805b28b428e83ab074e1c842e1811514763dcc38185a90be20ebc01685b30f6228245148817070216fc54383af1452205c1c080c910064e7c01e82f3145e159c7a14a2f8e42072409d85df01de16443cf90172462545a2edc7210bb6178c2c88a8494131c8438185b31526147439087030f62348452647b196ea0ebc2e18a29102e0e0451785bf8dd605940c28cbf05e23d0c966902a8b671c84381851d146e3554b13812b0b6655847a18a090ace2a722d9c3af05e6170c0e485df0b224c648a79017117602f4a8b8817247e0e043e58a0903ad00b62d48a3b0be20ebc1798721073a045401687031ee628b428e83ab074e16cc51b83111002200c8ba880d24de20ac8b5838125f640143788f9929a64c643ee92a509b20b2409a95028b6716a451d85f1075e0bcc5168721022a1c0c7b9851d07560e9c393828b0dd616fc3d88a392c620724a8682f10b6640ac4168591021620442ed854323460ce427c845d28be186ca528b8494531c8441588bb07ba2cb474847b18516147408a8a3b0b5217c42df87b10dd60ebc17987210e060e9c51485590c9e291c5688e910b22177c0e4950d205620ac41688171022486419c4ad19716167c5c84a4785e622ec45e881710220ce490c833a94530a2c28e8115147616a42f885bf145a0eac1d38a2b0b0e2d4a3d8c3a70c821924a638b568b7f0ebc179902f06222004401880d24de20aca05838107ba0f6c15f80cd026a02f408992190f62191492845a994760e9c016839d075628b47b985bf0e421c0c2d48b1d0b2228a456892b5148e161c5f34ad1945229045688bdb030a4a7a58ec7210bbe07245148a4115a32f440b2956094532c942c38a28950b07247a14a838b6a2a1252dc1351d3500b6690802c9413059469a45b387623e641ee882922ea47d451b402d945a0eac390802d0b66177c6bb93ce8b6716cc5688a92916727e454980e916e900b61d383ab022a28ec2f88a83005a589c4598591076247d446088312a1a04ec0c9897a91670eac1d396270e161c842ef8127036e56848d1835504a24ce47908641216500b62f88a3b07620e9c1d58a2d022a2a0c081870b065e1c8458e85910bbe296c09381b7150a56844598f951f1a0d5428a851304be096c126802b1d423ef40168a08963b2ccc4cb8b1d145d28de5c08587146d2cce95a89f7256a3e640e58a90963b0ec40e58587170255948fa4a39967628e2541c721204d298613a960a9493009c011810694770e8c1d58a2d14b2161c2c68c608ed7118c8ee472d836a177a153c2a70f95045669081148be328b41ce83ab184116fe5ce8587147516a65f4858714910dee03e856f09a2518a158c223045e00aa153d23f2bd105b68e08994822b16d41d383ab020616a458e8a2d0a3a0e741d187250e42296c2ed85df036a06dc0b685f100fa04548008f3b00b60334af49577054e0ac43f491a922764344842912f03f21daa08ac72507460e742d48a5b0e42176c1d585df036a06dc1d38a2d163a05b42f891a32b42150c081872b0e4e0c74197870b06aa1bcc2df81151fb2062c7c095770ccd0456516851d07561cbc7ed90130316031c08a8f830f5655dc153922322be43841bd90da8be3468cad085430e564104818872f063a410c38583550de616fe317846309f21a620b6c7210bbe06dc0e4810302da41048188f9d0e5a1cbc0748a6105e22d020b6c7210bbe06d42a181b7020614740b68165197e3f2c1d883b7175e409c541416d94c23f2c7c885bf019a2ffc0b683b50be129860748b328b7f3f642b78d131fa516a658e85c3145a14741d583a7073a0e8c3908b5f0b6a296c2ef81b5036e16fc4fc80e9020629847ce8fcb1f223f6461083af02ca435c92785a896bf2c7451683a716be16cc59d4b5f963a28b41d387210bbe06dc2df8b3b8b0e2e0a58ec3ab074e28bc1ce8a2d07561c841d183a7167625ec52c8b1d1ee62a4259dcb3b0b662a4a59dc5df036e16fc54947038e0616cc3a181b720412cb60e4952c963b30843728711114e200c94892d3203e159c65f4ad18b0e34da544c5871a6929d653a8a86950729644e08b4117fa326c63a4a5b8e424dd2516c721255228b252bc3b507622c72519cb2d167528b696e83a3073a0eac1d38a3315a22a0c516858b1502293c7b68a58946728cc96e87070d9e34fc69d93390c8234e2526c0e913f128ce97492ef14660e8c1d58b60946728cc1d583a716bd28ce1ce83ab1466162c5264a338a2228cc2bd85910756295c74883b105de4a7c45d88c1100620c418883dd030a2a2252bc3ab073a599c60e4a3382c64bf42c892ef14664ba2528cc290c8a309a519c3a3073a0eac1d38a330b16163452b8a5118d9295e1d38b6a94a34a7c60e4a3394ae28cc5288a5b253f3a44950929e94af162452b8a2f149b16247b68a4ca5fb06ec97ac5110a7d4bbe96e83ab15014ba61d58ad115052a862c4858d15414b9e1d78380a5bb4b74970c6fd2197144486285ad21954b761d59394a5ab1b5c182943ea04f0d8c81352d3a6f24a7a568c72115a14b3626c91f0a07740ec8f252c98cfa4b1616886b6a583324c62191cb1b354ae612f8354858f) (ReplayFast.packedGroup 6 0x51144528c2f186e2184296852b087a4b921efcd23288e15441ef54479a4630942a89444a71750c465a50e186024e2cab143df873e43840bc83ad116e0f7c2c881c92712513aa22c3b1281151061ad943f878e1ceaa18c36103da01dc08e815ea7cb0c041cf93e5079e4e2e0dd8354a6e70d64ad545ab8e1211249b9867d075a16aa1aec35d2715509e38785891a19506644888ad0ee61ba4a39825103a64ac4168826d00c201d40a194db02165832a06c2510e120d34a66947329b601d48e7826f05630ac41745409a3ca22bc4188c0927ef1a7c1ed43df9812479434f83dea5e30f041ad92f0a5eb0be41ab92f501a20d429f7c251284d4e2e12883c7023a0d2a9b9c59b0a921dda97ad4752b1d17de28985f6a5df0dc45fd525f86e2417289bc12d27ed42e633e8ed9842235b272dc7651975337e3488898996707c492f4c578b5a4bd2607c7570bbd1d96532941b0eca43045df8cdf181e570462b89eb196316d49314c57a26e3b62629c4b10ccd1d965df86eb25d216cc66f8c0f1cb61d94a048c571db21c4422485910b2e229c6298c55102e42e40844765830632cc8e584490eca32bc65885cf1e854ad607c92b4996316442e585970b7e4e2c65852b586da056a72dcc0f21824ba41ea85b3177e337c65a8c5125de1d5c2e182f303062d4472d812b03da177c2c89017229e3d0c95a945b017a086c9fb4e5b96a20ddc4e78e5b240a2b8410c93af2a0204d43b8476585e645bc76c8be92076403c45388af09b2205c41895f12a3a4a9415e8764a5df1d5c9995153821e168480b4a6194c237fa3b2c0bd0ec913963ad81ef09c941763ad905ca183588465d4cdfa5d232f2162c3b705e61b945f4916f26e6229c45288af1db2205c406883109b257c419c92a5017a0b1262dc1b1241605825fdd15324c52f0e33e8c9a9753033443b49d3a5d2335c4e98cde930707b4a0645b38b662ea42d98c5b17f516ce2d983af13062f0a3dac1cb0f6908363498671041938f671e933b0da606fc1c84adf8b0a2b7a5aac58b16a9299e2db83ec939b4bbc533497992f216344e6420d841a43028fdc74d23f5299e533858514c53036606858d0b16328a550c64b15413036534858914c5292e525858d181932a62c68ca89fa732ac2c68a709ac31c0434b874699ab06f4b204c15874a3052660ccd513ae15446604c119fa63042431c6f710c51be637c8d60a7732d542c48b4ea76b077c0b053a380f209ba60bc04900f1304e6098c16a73b3c8c195539b8b6e3d029ccc1e109c94e062db9262a6f30a148605375873e3c02532ca650b1a327a992c5af0f194ba67d9932525d232d465d941b0b5e1a54b22473f8d261d2c99d873f0da24dae0de857aa6d30f4c7d353658a223bd2999c6e107523ae2993c6930b5e3dd499d86d1037a571a8d8c1cb01d246c260ac70518294c96974941b0b5e1d3481a531f8dae0bf4983c28924554bf63a59026a30f0ebc8784c158792461a609cc130c96305220cc25124990836106841904153cd633c8f34a183430451b922a823319c4349874b0232199c0e286cf1c79400eb01924d1a26400a663c589198d4bbe2c6858719414ba664f92dd8b0a32c2802c39d20094b4e1b687a88f1b0e6c0bc878d0d6603f480f52cd8a325654015478d88820bec1cd81791e1a1e34a0f52a9a60e4e6c32e930493730e7c4dc52a18b5e358294fc0f329294a6e34b85349eeb16bc7ba5299844a51d42fc8efe946f17e4259454b8a9628da526c6711499426634b9098a4bf0dc41fb52598b5e553a928c6750e51493e2f986970cd21c7c84c427780720a440fc8087253209da901c0fd29e547a63ab939ca3bb0da41d091778eb607c41fd51638eb210ea8afc75b074a497a89bc59124c543fe33a86688537021414d4863821e0bb443150fd8eae4162870c39f2405436e2648450a1af0bb437883b526c622ec45e948b10062044949833aa0c708d497140ab89aa02aa821c3af2a4645aa820c3ab0cf64db2818c74d289140beab78ffaa0571d5c813c6790ef940862a891e4a03f1b6428c8395850e0e52809c0532881401614294be9e670f2c7994fdb841619b27e9c58918193ef636f93ef269139b633b87511cd93eeea3b8aee9f431a7435190fe9f3b57f41ff4f99810a000a7cac4971e7301243d64ab388e259d254ec07b01023ce22b9c57308312a5e5598a9d0b422a5a5efc6e917bd3e4633c93089f1b1bcca7b494b980a252a7c1cf830a52148c89a4f83a26e14948a14f6d88b618ca7adc05f09ae4962214c03f08513bfe36d85198a323bfa79dc1ed1a593bfe28b802a9d4316346764e9b86d20fda6bbc72d0a7d35863a68fa71a7f06dc2ef4d378bda5752690d1711aa13316916953115a1330e33a85fb050619a2124c137049132fe7d08ed2856f0e7414282b6994b0e9c8314aa1954229fc2c58d0681c314640704c9ba34652ba630c07d1095308629195e8983b35846c44c198b2e164c6624be9a2de45dc9b14baf808a581a5c1c58d14c92e06652858d14d52d7e024843896a748e48f483d4967716346784b33934e2f3c2a88bda963b458c34f90fc96272c4c58b863f161d2b4601880b70272019a2a5c51d13a2333c2a589d8950b01fc03d8f5a949b1d2cab94a47850a55d251dc3591dfd28e694d9340946f27445018cc30aaa359a517c6d30dae))) (q (ReplayFast.packedGroup 6 0x2aac2f78fff068e1afc12a826304c20d2487984e902da0f347ae834a86933ffc0728677022a1d5c1a386bf04c209543858a6f09d10d1e38780e507c604545558fff046e19dc2f787d91a2213dc3b585ed21e613a483791c102da0c041e68f5f06920d84132834713d625e475285d51e6d0d267b0811d069252727b0c34b04b23d844d1897889ef039411b86770bde095413182610ed6416c8d3816d1eba3d841a58979036e13da82dc6d70d9e1a0c09183508ed7049c3b54fffa5c6039279bc5791e6d3e460da95289ebb1c3c0da811d12f227ac7ae4f6183ce055a79bca650c924f423b5c70b0ed5045607294c702291dde03b836104e5045607281150cee35d40918fff0e1e416c4a58f6101ca19dc68881151aea009c9ca801f1e6e3e4487092e32a1619dc6888d41232205dc2c887770cfa4232870c3cd245142361449574a0b7039408a86771aea40ee36f85ed29cd3ffe9ca80e5022a19dc6ba807706c2046c078815c9f23508c84682650cee1824a11908d0d9e54e27b0c11501ca19dc6ba801f1a223cdc36f87090bd63bfc6734d39892e096489545ef86b20be411a91950c160ca42f795468ed719dc3ec876b0a82469c2058f60822b03941f18c0d1a7203941f18649022a34ea7b0c677234e3d84305497992f219244f94f5f8dbe1a0c7bd91a69ebb3b747e2813920b51dae2f7876a9b170b9c8b14d399556039268ac1b702b10f4e38283d30b6e1d0a686d1e5115e20c4453881707623384a8f92a49983503469142eba7522a2a072c2eb01ca33a46604cf59a4a15444f94ce989f233263ab9636951b59c454642eb99920bac3248cb485d70bac6a18cc98c9e0bacb224cc1998234e466082eb0c8234ea660cce905d61904b0f4ca980a610e208ac58b0229319e1cc83c1251930f60f887e4983b30746b84c3183c20e940b98c139e1e025caf24b8183c20fea5abc04f03612a9e33886910d692a86a408d3894f71c9c7af4a6f86024a12502d4b913d9280668a83dc93af31443278c6e92f74794457883107ba171c45b4951824e0d2a456c2e31f211d9eb2a897a8dd334ac2a889f88d1f06dc2f8c1c102bd166e2c48c66869b0f1c1a642eb81ca0ac612887090c4503ae3fc82dc81cb0bac07589d70be203920a2cd3d0b1233b2072c0e505d603ae325961481cb03ac175864b1a4e051407282eb0c96166c34782b101d21ba20c0c0d303011ba697885510c9647cc61442b185620bac1aec64b13e90ac61ae814585d61ba4175864b0c9e039415894b705d6166c072864f0c960ac43478c73248227d445688af01d2072c3b988310c764ac41ee814504360864160915c85630ac465440e581ca0bac325859b28822a3a072c2eb01ca1ba63258d268d1f42f4a5440e585d62804072864b151d039607280eb85d656bca4d40e58b360bac32594b72b5e09443258c730dd21c243259241114e22944578803106203941ee83ad21c230a481d8a051aa50396325870912a625444fa9241114e200c45286e9039228146a980e518520c041cf90e10a5a0eb469988b702f216440bb944e81cb49044578831114a45d445388030dd247cc9458e9107624a9434780eb01ca08542d2873306a614243b34a058e124f9467a8c291a66141c3474a0194020bac32582b114dd28062cd943113af0bac32796208d1f4a2c30095568b370bac320864b0b36509c6c5459b85d6166c325864f197116ae18083c125124e5a2cdc59b05d6192c2c58d3c8b370bac502859b0c960d6c1288d270b5634f22cdca0505d6192c4eb8a8f04a20bac3258c7305d6192c384859b0cfa18d436a8d3d140229ec870868f075a356c45b4a7b93ea472c614459b940230243bb83ad0762438461e859b186128164eb82eb15420bac3258a05182a354a500ca011aca15445074a018aae15245004a058e1e0bac3258d212b5e094438489f51a7a354c6938b7118e645cc9f288a7115e30a440188312516477c10883ad2831275e1ae82b085d73514a2286512c420bac2f8c5f327dd14ae2d086e922ea21848d986190a550f7e03b8361288e09bc7bd802b0bb21282175cd450c8a0bac1ef8aa70e1e163468642ebac3a0bac9cd82eb2c3a0f7c9c585f117022a522f8c9d705d658741ef938b04a229ec535944d140a17c417c83591ffd28163748a0494f71d342db9384940b2814aa28587186d29ae54d858514f5275e32882eb05624ba2175c2eb1a45274e2d885de85d71ba417587090ca20f7c387825106b64bc4a04944913a629ac60989d7198255145ab82f925ea3d749f88cc89ebb484c7ae544d8aa22812a24c35b0e120944a3992f515162db4a0692f10dd227c4aa28c24a81b15444f8540986ba0bae1758d229703161c6ab42eb87be0bac3288b80a7e31684283834d06a20eb40858866940b161c50242eb84a21c241ef82b1281a2db463789f121662a2c6a481cb0aa245cc9f89409115a0bac1d6877306aa042c0a0540d84a21c2417c835906a20704a0642b1a8e60944384836100ee473c13782b1288f0c14a9e4efba5163bec95243df87be3514a22c6451a854e2e38492a087bf3514b0e83df26d3078c3a685b70bbd33d62d7936894cf1d3453343dfac3a5104637961d0ca24e2c4f895af04a21c246a483df288a43841d68cf528115116128944519eb15446ab858519e95116372870923ca) (q (ReplayFast.packedGroup 6 0x27523e1d44d22210dae1b587c295132a245484d9187420da482e875b1f82098c6014d1989d634626b2c3690f85356e27d912293ab35946c885a113a929166ad8a4513a93136192832700a2467228ac45d0e0e43842a08325064e1454626544d9dba11cc88b4edb9db6122c887540da81a0cb26b9c6fb06de1c5a67fcd7319fe160c68254498ab215344ff4cd799ae156450d4a5d94ba05946405447a5d22d6a636c9c10aae31b2a22c211053151061db9340a5a708d4969539d8bd64e72a1bc3a9272950c6611858918352dae5b3854916d533866708cb496ab2d545155427ab4608d436b907a93f7544463649df85ae4bc2356c6ad0a9a277c2c289fa947b064c8e948e392ca162c471445f88be14ea0e7c1cf14792eae66889f495bb4a4c3ee44598da6438422c94f092fb19dc8ca4349837657140da8adc82df1b841a440db8252036c0b741cf8b1a2eaa0e6c97d039e0734644529f85f64a7a3b2c70f0ec92a7e05f8a9ea84716d42984cd7a5d2335a54ec07d153920963778824a833033cae44f1780663c5a451c0b31145219637b8864a24300c4890476188fe1d8210ec03304391eee37587ba8f4304f43d04e37817a38daa07c6752cc9403667a8d4c953f13248064239847242324beca5d12fa074c54f53df8eae4f7a434c3670bd608d43068869281b014c82a4793ab8a04a417f8792983f26dc2a88c1ea813107436886389ec33d84ae353f183c606aa536c42313b91a56174827287f3013ca934351a5d60db41d083f914da06e434a412585f21c241ac825106a21b84092946728e94fbe1d0836d272a03e4a0753ed8466014c19653e988be43829b9c70926e54f962f1894aa7a30b5c9524f1987a23d8c78c538586da53c49c253b58a0212727d0c23105c209ca58ecfa1163930ee5058c89237e30ea9d4c64b2c391f9e1b687e6a73b1c0477f539b8bbe06fc83f538b93ba15446715385ab720094a4a537d89b2518a94fc36d07364a7c91c4c0383e247740e0955a937708cc07d89ba94d729ac2c68c02a5eb14442d693aaa5e352dc693528d8e024a825e9cbd30aae269a53aca750b1a161c672525f87460b8492f4ba582c203440af4b3985da2e92595ca1b135e0ed44e2499d972a26745bb8b3910a62caa944cff7026e3b4a942c2eb2483192c547521381ca2f643258bd4a3e70334af587d6a3bf180c2224c1da6fa30728e5d28b273e2e828e0c56f198946ce18e91069d1b0eac0488e8c9ac7128c252845b087128c643686528b2f28c42cb8d62a2c719049e24c7d85ce367a605d43716d52eee03b836d01f24ed24e5cbbb18fa302c8ab89caa2bf51fc5e9505ba11a08cc112905aa25730c46735115873e4ff4a3c50e18db214ea846c3a904fa0cb407e94f0a0b70ea490194f1064d408622d92029fff1d6494083f89ff32cec5494c8789b2321a7f8c2fd27393f3e5e2858d148135ce2c285891ae53e9e324864f1a853d862d78f609ef742f4a534f61837a3e9a754c2351d513b5e23d8ee297d73b5c76d847f22292ece5d98beb17e626bc8e58ba09d431b943994a8f9d422a3a7afc36717f53d7608180029a77200440691c29a732f4c2c58a409a470f8c5324d1f8a324f6a670c54d1a452d163ab86b6967f45bc457883117d213649b8888d29252bb63288d4494df03945ea4a6d87aa07949754a518ab227c2502c52b0bdf025c0d84115968a162459f40e5822a1c1407286df0bda19cc97190f32672344411b85ef004e0c1436d8eff01ba54fc1e782890c7517be33985ed0dbe17ba3b5c58515d91b9e90581b08c7712cc031452d81aa0402295c04d00a206c21efc5eb2256102c9f443d394de0512189c74d07a5048e2c68a6c822b0454072876b06260f7c971823516e22dd45b386450aa22dbc07292e3046e43cc339870904a24fb4895867d081630241e694db075a048cb0643df86260394971823507be19145b7899706c243cc33985ed0dbe1c24128912b2442102c1e643df81ca4b8c11a811516e20c4e3b5811501ca0c34295864507be04ac2f692e32672084411b852d0dce33d438888a71a9e200c670831314a2038c790839f1fe24f42296c0e525c608dc10886731a2217b487983df0ed61b7c384825127da44ac33e840b079a536ca9b94d50f5e488477f8d3901ba0d6cb0683ad0a5a3a9460481c91f9e31da296c12b0aa2523c68f43df8a561944322876b01ca19cc1ef89f3196e0d8403b8d75023633ac2c495bf1a750f7e97182370ce634442f690f30dbe1c24128912b0816536ca9b83df1dfe2812295c30d0ed6045407286df295217b433992e32672344410882371eba354c6938551204218ec67088a501c6334461483010a5a352c2958ff91a6514b638482511dfe14b46994f5d81ca19cc08a8f5d1a9627d43248361197235d403b811b19da05140af81ed0b1a2a3a7aec0e521e64b8c11b86731a2217b43b581150dbe1c24128912b0816536ca9b83df13e93cde3ad917e9a7b14642bc4aab85c2457a3b5c76b01c929be32293c492f334f42ab89f48ed71c2c36f85ed0ce64b8c879903b267234442f7c4f72b1a3dec20783011fb513de11b822700550f368fb8d11046e00aa1a3c0d71ab904560728677022a0d1c98484f91aea1d5c971826104aa048c1a581b7038a17821a4c3a9103d0d1e07294c701ca04541f187570cee) (ReplayFast.packedGroup 6 0x2a3c31f8a8c824b04941d0836703d226ca4d4d02f22bd24de04b95268a8b17042a246c18e7a3e322f0c0e528690496092822d22564e522cbc5f90cdd164e22d926d2859151637391268a2717cc36043e98b2e36042c98d6a83d7165c6c64125ab6a0d9c1d090610da63ccc092836707420cb483086d305fa563c289800500ea404417f854504d607ac33a9343056a06848b483f70382071428092cd07d2252c2f046e7993a365c6c285931add1786891912721d21a8c4ea4545824a07ac2898367074207841fb81bd241606b2092c367074241843698f33000a0d9c83085130dc20e8419686d30dae0bf45d785450f520b841448075024a178434c866e8bc3444c20693b483d70d9c002851300ea07aa2a2c45b08c9144e1b39459000a4e541b3958f211a291422d845f8a02128a1f4c6d30db215120f5c3a11da9049622c800583d6049400283a106ce08e482e826317f60cb483092bd06af16d4ad042399f9201e4022832c83d70d9c9ca8125074208e40f580f924a61b9a11cd05b004601e4092c36707d22fec1f4823906ce0be4002870b0dc204941ab905b25d6144c8698199080315fc67341258472565c11c80052b1e04941af845484730fa41b38bfb07d20d9c2008239074200148c18367000a117c11a8a4488bf1c1c22f440186ce0e842008fff07d20d9c00285e103d603e408f81568bc30d9c002901d0a07154c4d4440185ce10041f483a106ce0c9c07e80f5000a1b8482d85f7203a1152200c4010a05151e65f8ff688030c6c17d86d307d20d9c00283a10466404420081eb217e06c2281c2e706ce0fa413e86d307420014a4c87a92022100636986d91cb6154c29d8503141e24da1f4d3950a8e4e543ad836707420fa40f4840087d300141b3939513a20fa43ad85e093a31d6c1d089d0962f2c3c3268b168bc313fc2da85e095ff1d6c4e8c1e907f518a6370827300a20c6c11289d10c5209c2522d061142309bc17e8252941f4fb4a7d4a078bc61ac427f4a0399b61eb423cc9370926121c2468eec88e75414913923288db11e42368473090a44ca23cd12d1dc211e489449e18be627424d4c4fb086226a24e8d3470bee00aa313d1911fcd0dae7e4919c800b189c1b3836b000a0e84196826313a210041fb90c9038227660ad90ec93a307ac7e4462786d6001407c80fd00f10dae1b58627086208d43138869a5c610c2313d0f310d21d6c9a5862690d300147af800510d227ac313c62709f626a686089379dde120c2458f0289df337465584ef199d189e313800490d307ac07c8a108f27310c6cd8a1717e2214c6b4446d9dc611b477344ed8a463c9a1a6c34d141e13b44f0454ba8c23afa2a3c1e925d514b667c8d1d0b423402278ca210c9a2862275caff16350da65018a070b422892134c2690a950d3627584f113c909a64e88546800b0e84370836704d20d3483087a9065a1b4c36b82ff05fa01148d6852d28da35941b480050f263ccc144944c8f2719cc22a400584d20d9c1d0834d065a1b8483086d7008a1b4c296800507fe51cc232c25d25c900161348369246e0d9c1d0834d065a1b8483086d7008a1b4c2968d652b1e1ea48d6946d05fa0bfc36c8fdb0e3e19cc20093db1e4a396c218825d05123ab480185c109f600149a5846528ce120c7f286512529119684a914b1efe3eac86f4369869a09a433a844326850d361348fc904d2098c1b383a120ba30346b28369046a11541d0826306ce41746b2934b06d208b4112823509f610c41a683ff22210d362f9903d07860a24336871f250109a61d086e108ca0d341b38273046a10c41348a648c6342a409b8fe884d30d9c134846724861f0a134c34d06ce09cc1349065074221a42188fd309fe08cc134906513d617cc1a683670f261b8449b82710c6226a429689a2935324dc3178b1d13e90d361b3826907420d34ac78ff1281a1ea41968f9320aa008c23089a91377094c13749a9a0ca27aca828e5a869b09a41b5834d046a0b9c1b389a907d207a44f584fb03664b5c72d8cdb08c2102c7eb49a984d20dac17383670f260e844d489b38eb63ab24d4c2350fe626ac27d89a8935758844ec49a993d608d42188fd68aab155430d861d22311556851861921590fae77c8ec10c323b221a8c9a9136616844d5434d84aa08d4173836706be0d3422a426986ce0facac78f1d0f520bf42aa82e706a209a22aac3eb06ce09cc4dd83eb2b1e3c7417e82ff0dae0d9c3d482e105121554218826f1f86094c72d8c0309f624dc1ff862f0cdd15567c991c900c50fae1d086e107d611963ac8eb887d70fac0f28e9a87d707942328255045a08d44dd83672ab605845d2831b0aaa1c7c3ad83eb148a06ec39e850325ae396c7ea8cdb07fe19b2522c235148a11522aac367074217c41fd44659b2230346c884fb06ce41942aa846517d551ce82e9394a223448c88b846d2221519e8b28d50a8c3428c23c90a6a8bf19d433196629fa758847e9544d8d324c0639e8668a33b46b41964eefa2961244777436986d21d641d0826303ca1002508c369074228441fd4ef98c363be27fed1091ffa0ccc8554edb804e008c0804ed5a0aa0cb274dc3690be23a6a3c9c3a10f260be46264a458e124c021a6c2f90e120d32508c1c102ad155676d849109063b522a3ca110aaa151c5014a119422153c6b349d5948a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260a0efc18103be14c682d8ce709f705e428b84b10afd11962fc8667037a57d20efc18103be416a22fc289260110460a284018c7e4f121f4c61b0c3242c21a4c2391375077e01481df0bf20fa433385970cea0a220efc18120b606041a484010052105c7dc81df242a08b4171826a83bf1aac1a4840b03be0d3611a8f9283bf06041a680f90046494ca0f81bb03be4ad21a6c349069a116c34c434d869200a47dc8415004604943708e5b274627547c4836b08aa0d3418d86248803104c82d43498d1e0d2420087150da2528a200c34907ce1a3c0c0840127da10e4208845f08ca466c38f8fe688cb08b46b986fb0c721c7c104902888bf0d2419286d30e31100620e827d064e08cc07a873d08021b4438b871f1d86116622c86391fcd1166104866c883b1b6436b840086931a3c0c083491d963aa436c86d7177610c4200c41d20b50d261a4822d08020b8c5da86912b2110060c083491d861b64652822d0d1e13ec22f845904f60674200445988ca1a621a4c12503021a3c1a48459100e01d4298853b044a08d450184388d530f544ef90ef1ee20a3c868453b900e04940c083490d1e1164298849b24161b84354853a8a6304940c0834908b21b84298849c940717e490a49a98bea5022403c12503020d2422c86e10a62128a22cc55307c61164218823908e50d26092868f09f6117c03a920b276a126c174853b046a096421c8349129648ec4034349824a0f541a48ac3227645049888f70869304940c083d524760d244d4453b824a0c9436c86d30a76252c4ef826b04123d324efc3d5158244ec8a08f71096e2b9a27dc1250aa613ec22c823919b5201eb1594348d571f8c34c46a79736201a347c18107d2416a23bc49d08ee396a298c6a70d5511661ea8a4487d312c467343578de21ccc8d088bc83d70fa40f5418186ae0604298807708b1176631b845704e114c69ca835703024a7c17d86e10d1e104c2ec871b0a62277c8f1870c93bf1d5c29b83ec8a630d5c0c0939505f613fc29849d589fe280a347c35703024b4c9ca868f0eae1c6c4ea82eb151a19049c949d58f521a4431b82550ce21ada298cf630a611a3e1ab818125a610c49ca868f0e363f4a347c4ff08ef41cc559914b08ee452222cc68f13a9060622c8ec30dae4ce422c822d030218ac9ca467984ba28ba0c0c459045a060417186791f6106060c083a0910b3dc48a0913b110a3ba20c0c12506ae1164761822d03022f1c9c28baf00ee0f543098f6d08b60254a2f8f651da641f48819105007255aa0c0c12506ae11641168ca5272a3b0c17e8bc7181a060462b8e5b175e10c41ea8aa313be440262bc0951cb62ebc21885c305160f5409584ff03ce508c62b864f19c1315e8978f71210a40cc82f8041048931364ef8d4697bf2b3c5ef873317e6325c7cf8c46983f4214301912e88b311643e1c7c32729307633889d1172f1a448f4453d8b5a14f222cc357178e1b845cb8235065a0c9407986d90da61b5c17e8458972f0bac5cb83a0981b281c9c24c03ac2e35425cbc7e324824e4a4c0cb9713012fae1748eb6978f08cc7f64b538d9e4852503c4b11a3d277e2118cee89df459427744599f2619cc8e48fda86af0d5c17d8f6308b126ae978864b198111663d48233247204049c48a7486af0d5c9ca871b024a1164761822d194a22b476a8edb009626ac9c9867505720aec4ef827505a2281ca5a8b3314433e7c60f4a07934e2a3c7fc93910c8a0b144db49ab86ae4e5438d8459045a329476a80751db63b0c456812507aa19d44ef95c5175e26aa4efc6d70da6438422e8fe7219612ca22cd39508b21f0e3708f0088b31f0c11a845906bb27dc1ae89f088b31f0c09283d508b22ebc11a86e9024a26ac1319393220e438ca5989df29691ba69048128818343bc85a9141018244d228ad4b516660ed437444598f8608d4119835708b214541d049aba512441a3e1c12506ae3b5403a86948c5318fc5104459989a482422c81288be3415c09a8ff689e330746bf85831b110d5e11c8356886b2d4c278436799f62f1c1da8c5e86af4e541ab82fb0f5248e411983670ea6040406983911ec634fa1b3c35705f648e41b387a9046608d49ca86e102023b6c21a80d307223d8c0db8a070fe6118478089eb0f8626aa1abc12507aa4e542f88ec3045a554c3158629175e441c1ab89ea8c5306d40e184ff0bb917c69ca8629064e1b4c8b081250c520cb4193823329e21b4c11283d5272a2fac2f889a3063a300c62b45f1864e0bfc2f8812897d7049411a83d517d6268c18e8c0d18af27ac8834c0d963611525f5c2ff024a04a41748b1b1b3d18a63148235281a3e4a314cedb272a10d438d8e5b1db618a40da81b9140e11842394a078dc2281a314ce5b1db64e543148bea940f56848d18543292a4d1c23146298eae1b84503847308c618a42304c0398ae46ea5f5c4ff08f2396a5d7d39113020ed47e74b538ca2193c50b462b8ea63f020eec6db082618ac0ee866f053a09c258dc6d327d129162d99106941f55443e149d1a9c617cc8f1869128dd17c601385f902020c9c91c86d3242a104c870434da4722d4c2f8831d069917c611c8fa486cf06ec0e08390869b13ec72d8553069a4502092c12506ce27448ee800500ee07c42f849d585f60e440dd81b302bd27469f7812493670a24b2b43a185d6) (ReplayFast.packedGroup 6 0x97c90581df228e126c31c93b50e0e57142f986390e0e1b440f18ef5035a06fc107832d9356521a107c3d513023dc4800908521de307c7c1829315f5077e90580f501fa1b840ef8439092e103401485f70c6e0a24814871f2c6e252c4c086a883bf11ac24e946b08b617cc3709203041e077c312865b0a361ca40b9875d064f078c0d641df8be618d436881df129658dc77a871f064d077e1ea8b1d13020d420e6c0f501fa1b846b181cd049e4084250843903be49b20e6c125039a116c196920286370c8c07e80d7063e0c5419080f90dc20c6c901845b09f60d7412f84a1012e464420781db22b206dc232435d81f20c8c06b8321062a0c6c901845b01fa0c7c092836d0c6e0d740e6849b135205c433195f686bb13ec0b88f63072206dc2ee8ce681830f544c080c086a3451484290b5183e1112196c24f28ad0c9e28d8d130c4a0aba18dc5f306350c8e06b836f250a4e4a07cc0d706de03e422a41f38cea523207cc0f901ae0db419190ed03e60ea4aa8827b83c606c20f9c0d706460994092836f06da03e4133825f21da07cc105c3a704f507ce3709551088207cc36c86d325ca082c71a90ed0c26396c1ea8baf064e0cb485741f3888243b4370832b0e420d4472d83d5175e27ac8778f71210a07cc1498b1686a317cc38386db0c7214cc81a434d8c9e5122191c43106450d262f9824f14110c8e27f80d706de11e4860431b849e3f3211cc2fb1e1107ce328864f0f2507360e6826c83bf17cc12782090c5a472433741cd88ae18da0aecd6f144a043c5fc40f981ae0dbc22a80d706da0dbc092815d04ca097c0e683a90636396c2a98f2906564b948c28431047203e20e6c12501ae0dbc1b6815d04ca0c6c0f98e5b07aa154c5d7905f039a08e40ef431baaa2110211cc4350ca2193c9608d86846b0ea41fc893683bf1934558415d81ae0dbc1b6850281f3519c626914a81af03e40ae80d7145a0c6a0aec15d01ae509c09280f907360c6c38d835082bb035c0ef815d046a41ec36b832882bb08e483580d701f20e9c1cd815d16be00a42068a0282bb03e411c81df02ba035c1cd83a706460894a3a958d14050c8e50883288473035c11c80f9075233a49ca423981ae25f48db8238862f3e9c6264239824a03e41cd83a90691077e06b831b19d203e41d48f2306460574aa889ba82bb03e406b81df074e0e6c34894e302ba29ec14e82fd0651077e07c80d7074e0ea41cd8f2302bb0a24a7140d783be035c03b812501f20e9c18d8beb0646079c0b040d7824a03e439083a901ae0c6c0ae871b074e0e6c34a8323046a08e20aed1892c6d035e07c80d70e42466a06bc0f907521c9c8ca83a103be03e4092839b07aa0e9c1d486e102ba01d403b82e901ae089418b89e1175e441ca5994b521c60b5c18cd2f11aa1035e07c81df0e4e46541d4815d00ea035c19482fd29e2281c29d939282bb03e439381df0636035c8ca83a90736049411c87e7036a057211cc721175e3e441ea854706b9035e2f98727074e0ea41cd81250dc20c64191869500ea01dc08082e90472035c0ed826a84730ba4334820904d5077e07c81df075229920efc0f903be0da41d482350741077e1a681df07ce10c20efc34d01f21c8411c831b069a0da409280f907360ea40ef84ff235a57420efc3d5262a2ebc27f81de869b21a41b4834d08a90da607c839b20c6049418d868f06a30ea421883499cb60f541938baf22010cb61a4888321990c9e626864f05d50c6ea1b80f884733efc19441df88ce11b207cc6e103be3c0407c41dda54e507a0c0c5190af503e60ef871b030203e419381dd047203d4386827d046a08cc3709299063508e60c080f9064e03d413e8233046a08940ee81df0472521cb0d9616847316b496640f983be060482d80230472494c07c81ed0bdd08e60c0905b004608e40ef862b06590d26866908105223daa196c18103ba1b5c82d832d1f2619cc2068fe6865b0cb40c081dd0dae416c17e86d903be0d244dd831b096215fc0cc8fe70e3e576420e84990bc50c6e29d948684730c6c116893683bb07743d4823305f6060476181df03c6025c9b041dd8302416c2fa8181047217e4761827d2b523b2c37481df0d1e04943708351082a116c0ee89eb06d50d462fa8181047217e4761827d2b523b2c374812507aa077c347847304b2098c31c86d103c6482c0d68ef5037e0d4459985150be23ff44d583688a77430c23bc64b279511ce0c0823904fa56a476181df0d1e04943708477041214ec72d843108e514ee2fa8593094218b429d44778bb211dc25184308a7710342cb423983be060429d82388c1b03e40f68c5a8473060411c905a86d7098c1b58350847308e465281df0302008c0f185ee8473008c17f85f902520bf436b81df0d1e0604092831b0472102c22d860d1cb627ac9d184351f72078c1a886790fe508e6972831b03020bfc2fc8129024a0f540ef868f25c6078c11c825d06a214542f889ab13ed145628a8ccc86a30f54a7091b307aa441c6668acf0d4e192c71c8bb6847304942fc86d905fe060418d81df0d1e18cc0f1823902520f54370827305a212843f984a3081a0c746ce8ef5232e40a413a910906d20d448838a2129691a3e3a98d7284734b8c0948e5b086a08e43f945f983021b842fc827d044a08cc4f045f983022c6c82d453b81f2)) (q (ReplayFast.packedGroup 6 0xd6402b81290ce24c9c0b78a7482530d64092812900ae0db40c7874d039f073c0ee8c2505d64f2c9b2945317aa31bc0efc2f3075e403a0eec7031981073e0e7874d0e1e1c0c3258318839f4a140e781db8c9630a20e7d4910c9642f4861871126ca22944068bd91a4e46fc4fa41c7949e163460d418fa7520512094c6e1073603047808057018204a4992853a82cb16bc9c492cc8253015c06091fb14e903e62188a0e81834e54298805701f2110406082fb272a500c9df864119fd03e69ca80570dc20e6c17d80fd01ea1cf4673844d02f2407c36d40c184ae493202bd063024a030407c805703ba19c40b78bae818305940e380d702ca03041b78bda8183015c06b81dd039e0dbc0b28183031e03042e181db05e6077c0e48129181e16442d69017021e34a20efc2f30de20f742df8f4305e220b42b384d91022455cae7833a83b7035c07c836f02ca30aa0e7c0d702ca076a0c7c0d706da0dbc4fb816580ae07743ab902700ae0774338816f018203e406b836d183a063c0b28bf30c822fd20b2c1cf03be07ec0b28641155d05960e585950b7e19042a8816302ca35ac8628d8083f72ab40e5859519d2335a0efc1fb1435073e6248641188d063e02b81dd0ce205bc7e780d706de0db402b80f903ba0304338816f183a063ca0381cf0472214c1c081df04f61904162855919d2396a13dc163152a431453541df8ce2072c2ca81df05e1073e4f8864113e5063e0c78ba10c822e8a0c7c18f039e190461341cf8ce2294c0e5859503be522a0c7c9770b1a26d2060c18f024a030406b418f824a31dc02b81dd2056015c0ee81250ce205bc0e7812501ae0dbc02b80f903ba0db4338816f183a2ff44e0823910a60e0413d818f0c82297a0c7c12501ae0db402b80f903ba19c45fe836f02de270411c83810dc206340c78f01063e0264001427b82c631ec8628a5c84731b943388819103a22a446087110e66077e2ac867d23d2396a0eec12501f2260402b81df176a09d414580d706de049407c869b047207746c98c3f17da259c64689690de245ac7cf8819103a205c40888c1105654848f0936307ba0b3426c888c83bb08e402b81df176a09d406b812501f20db40ee827b1882284c5f786eb06463e5a13dc12501ae0db407c805703be2ed413a823903ba0a2c34d86e504f60bf417f8bd3064745ac1798819102e2044415833b063704d41ee42ff8dca282c4d6916b05e6206440e881111821904a90833b23ea4d8c4128a0d047a042c2c8867d193627f217ec0f9184509ee45b8c0923ca136445388af102e20c41ee83db017a0b0c16e87f504f63e5c1c1891318c109ee5cf8923124a2cfa0eecc89191e30045d889c30dca214c17995f118f2206440e88a910222304320833b067247d439981dd021608f42c88bc28473035c1b7943503be015c5da828304ea035c09280f906da08e42ab827b13f217145e9427b81ae0db40928c6c847308e44bd8bcd0b2a3e5c0e989bc8473166c45b859116c231fc746823582ee4b320efc12501f2260406b836f286a035c1b7805706da077c2a9894b2c56083e34881f38be650aa0efc0d7024a03e41b681df22c607ca0fdc641143d07cea038711115e20c4452880d176631bc1ee83db017a07cc61d8b0b12c2258c6c48d0305a622dc604858526f907ce2e2945c83bf4e541d480d7024a03e402b836d29c6478c34885f313a208240fd942b0c6e1b8c2b88711114a22bc406883103be0f741ed81c905a21ae424c826d064228120efc9cb0892162462f41dd9916271c7be8c9881f31b840ee839b00ae19c440f80f883bb0e6c3e1805683b70dbc9c940f981f2339a0e3c0d706de3552060c36f18e9015e83181c700ae049406b836f03b608b40608d4d1aaa333433a83a71aa24d0445d88c1102e20c463a8c2b271e2f6a0edc0d706de071c02b8125018235546668d4d1aa24d0446088310c7e311458793d119290736546867f151d071e19180c101f204a606b836f290d03e617d839b1ec61e32060c05701ae0dbcb0d8c0280af073409282391302035c1b68323075203040e6822d06560bfc07c815d0252049411c83d50db21b4c1b781830be6015c6ac845b0c72097c6b185010b86078c77a832d210a3f2c8008ee920be00f492a4057875208b419586750da60a2c235836d06de024403a805704160ae412d81fb25ca578c0e3827b129507360e6823306460ea4060923503b9073619183a901820cac07c80d7039a01d412f94f108b64b920e6c0f906460ea4060832b039a076ca78845b046a12820edc3a906560bf409281db046a12842528fb908ae09b20edc0230da61b642f986350412144c0ed81732025076e2528ef50a010736060844106460ea417d9235095a45620e3d4d911090576369845d21c1030607c8323039a035c18a83210692480c22d836d0dc203f433a89e12b8a049411c83d506de17cc0ae826704be082c0f986370c7206740d086630da215fc0e3877d0b82174c2e1832d0181057607c8323039a035c18a83210692480c22d836d0dc203f433a89e12b8a08e42f9812506de358c25084dd081e49b420686e30cda199c13a867d03b609b416885011dea0cb41ea81df199a354480086a502b9077e38888a522ea2f7c3258c7317b23e5c61441cd8646035c18f8315064217cc07c836d06de049418d81cd04ce) (q (ReplayFast.packedGroup 6 0x3060608aee88bf0b9c3ac9398869b0a1ca0842558bfa015c256864b19da048c10884ad069a4edc12a86410c9e34e49cf880123de0bb4675946508be162c6318ca31a16083c1da83ef19e5117e53c8a630a92083c53b434d84aa4edc256812304221c3c32586410c9e0d346878d07179629fcb1086eb05da55748f789e50a92117c67b434d831e113c28a94071a0a29f465382ed2aba0f2c4f14255895a048c325834d19da193c320846504aa11b21a6d3b7095a048c9428641042214541a691ee8a2b113c5e4445f80ee1404a17436b8ce2117a12ac75708b20dac8f186910be6095499f451385de2ce2273c4e72b75140e33893a6895b193c320928517062a34094939488f31dec03643efa2ea2034412412387de039409143a78cfa582a091d39502460e9a239c64b19d90e9e971928482470e9c97186410c9e048c232846d02525194656446d8ce2345c22f8ca688cb193c32086710eae015c232812929c611643b28c4f177a2d3c14282d127922b9a232c05718ca2d8c5e48ca7115a47a4573867d043235b222fc69323d1048e327812302522992091c7571046193c320812288b319c4828444f8ce2337a1d3c3a727290fbe97182ea87a707c41b8807729de49a21a6c75b05ce0f4c3ad81e928660b9c33881e926121c3c96d844f07ee0e641f78e5b0b6a0d32227c75b03d20ff21d3c3a714e911365b691d317a90e9e3ad83a686671d6c0f485de82d70ccc0b543698eae0da2220c2f3243110d61d88a28883b015cb00440f80b650621fcc2cf190d0c0e18192d482d70b2c0b543e789163c5a1e9ccb303e250ca1e5c37100ee31f21d4c1c51a7d0e9e0f489d287430314779418f8e9e293434982e507961d0499d86d30d8e06fc2de91bd031d0e6e34b90308707205c6ff436f896616ea1b6c4d917510dae27c8aa686d313e4b30435da39234f21acc09120ed0d461cf81e302e201bc0d64343868609ca07bc0f716ad08961128f92866307bc1d28c12865b07c4198417f87320f04772828702fd07860f09598865710bc21692288653507430743258ed62ba217ec39f02f2404c80f8ef485f716e49fa42f981c6201213ec6970e0216a47ba91908467012424d8432845b015c9db4225a81e013c74f41cf8eb61ca20b2c08515e904a63388b96824b13e42ed40fd8cee4c2207ac6972ae903062c48ae6815b116c2894057818203d417d937300ae515407a805705f65214056805701fa2a0494680c081fb02b407e8d0881eb030480a832501ea0304ad680fd8182015c3a685b7213103d607e822d01e903f6060835903ba015a07ac0c106b204a402b40d7982e09b2060c125018209f4a2a80c18182035c09280ad039e521a06bc0c107520494370823302ca035c17c8a3b089e03f407a82250d8105960929199015a50d411980c107520494056931505fa035c51d844f0e1603f407a8165290d0bf6060812504664c5405682fd290d08ce0608125015a1b84119832901ae336417c8a3b01fa03d439e905b06564eb4a1a432ba86a1bfc84390cf28a21c7c22c4329846602b4a2a9434846703041d48125015a08cc06b8a3b089e03f4112831f290e146477a431f8dfe4582119c0c1024a0bf4119427da87a035a060c12504fa035ca1e80c0862b09344d942b18c761034031427d824a46640604233a33209f2106caf519de0214548412586de02b4a1a8125041a0d6402b82b124b216bc3a68199063e0c52106c0ad06de50d409283a9041a08b4195835900ae0dbc0568233290d0836106836f064b02b4a1a42338db21b4c7b0420d824a0ea41068233126d083609283a906b2015c3a6832b0da633540d581b90629063e08c820d031e1b3c91543238042094a11cd2a10472496218fc6d12b8d0c560db874285ff1c842ef42b186de09f60569486841719a451b866a824b0dbc060d393015b03041d3822d04160c9436c8cd900ae02b494d81252005082e0608cd900ae02b494d822d02534934801812904b6082a094c697198617cc38086e102520c540258efe82530e9c19586d9024b16f49b58d6081f700ac78580d10a7d02b60608cd900ae4bf40608cd900ae1b8433a83a7015a0f4a060d0630252049406094650562035a07cc29d0d6d030607280c081e71cf4629802a81830494094870f00ae1a4c33880f301f648e4060926723d227ac974846701f103ee09280fb04fa089402b86e105fd09f613d805681f703cc092805702521b843d4931f065209f4791827b05fd03ce07d81250ce2015c3a586930dc21ad4079839b0182465c1e8874481e7015c11286e101e60bfe10682ff0d9e280c0c7922a81e7089407984b1140503ce99386930ce21d2c35a947501e61cfc0dc87e709f90bfe10684b316a503ee09280570ce21a4c09480fb005217ec33384b304f716f439f40fb8f52015c338869304f60ca407d80f308bd09ee36b930683f727342ac86ac839f13ec82d416585f21b8494c412581ca015c09281290f5208940fd823302ca14ea092c05703f61d340928129250a09ec0e742fd8b5e05dc82d802900464b3213dc3a90c1908e636881b32b8d077638086970be6077431a41fb825203049ca83d300ae1c0434b85f303ba416c31e802908260a242cb41dd8be61a5c3808209249e19a40e293f8831f0a2401484b282530d6402b8129031e1d2c9999394831f) (ReplayFast.packedGroup 6 0x3ecc6a0428381aa27ec6739395075a0ebca18839f02f213ec9718f0d069908be02b8c0b01aa27ec070915f115643c2079c6f5076a19fc8a640e181ca14ea06acce7272a03041458c3081830354060939501c245e40a283a50eaa412cb0e906508010386a1a80e505ca03ca06ac0d501c20302111c179050a14c20d7c05716d90386a1a89fb19ce0384079d4c72c390386072915f0cea4e541d586410c96193c9e281452836357c34894651d1a083ca188cc31a820b14079823502e606e40e1894b223e03c407040d581aa030206fc8bb0392117a06acce70a8e50f402b939507561b7433a94c724a21d2420886fb0be606bc06f866d038a06fc2b983930db6035401281b922f6513a06fc05707560a1414180d504463bfa06ac30b01be0354a654223875602440dc81bf035906be208867500ae4e541d58177044653fc28286d902e658740a2915f18163504280857d06924b340489013057206bc33180e3045e18042ff908b0d3a4222117c2ed0de24d62111c22f044608d2208c4112c39151e06091792729151616b93c68a634014982452b856243ca28cc6df0ae113a68c4815b09a7013c8c4849b0fd201bc07884310d064ce2216c0431162401c8cb43df89fa0cb690284fe8653151c5c443158e1e03941728376860b02dc95792ce860710f4181825d0aa90c0e30c8ede8237531c33985ed06b6015c1e08315085a4b8c6ba817b060615141138305023614c44d94315865a0c543398328865b19cc1ad8594862b0d6c27483df0ce617b41e089b286270324093c56f10ed04761e3875b06b6134c093851922ee0cb439382e70626047418a451980ae05ea093c1e906b61d6c269859319a60fec3938127062b0d6c1e093772a6622d418a43c187320f0402b835b0a3245dc0bd870b0b5514669cb8171272913c6023907a89df47549484465821e40e480b88110b2220b45004225a5fe0892217c6f10672533c8f043f186e61a321e8c5f323c60ffc9a94111818e04421e4c6770eae1ad432f91a70c16464402a83c90aea06cc9a243c98b6215ec113851886bf42d4774913522861da487742058db6081406f958c86970394217432ba6723f520bac1b1035a034c44a404d8dce0b94278404782ea09ec0238055051256940ba827b00a201341a58fd482eb0a2410190f320da48d47ea839f065605d40db81ac85130a243ab8fd5073e416413d81e30a550a26101828907c609ec0268051069726e4673427b8406015c11d411984f6046433880570d2612cc105802900464f64144823b07a2048c1cf8e3c80c73f5403142b3809a401c91a82b3232d0bfe05c82bf0ec109a626384b51125093601883be83c33a945a181e11d7604ec75341e19686296c74e41818396420a0bfc9db134a522c4df417b85fe07840c0817b049a03940bf424d86b62aac2cd417f86b60d2c1f8417b86b609340bf868d02f505fe1ad835f01ca531c0bf418181ca0d6c17f835f030227ac5fd81032c4e3f120c0c35f06b609a41e4868d03010f261af835b08c909361e494d11e81078617f81e104b24b8a0f0c2ff06b609340f08fa1020603941ad835f0b6e3054277854586b605ea0f0c24d05fe0d7c1ad89eb020630541f181e101ca13be1ad8bfb04a20d7c2a2965b0bda19cc18a446589de356a126c2ff06b609347d080e507e30d7c1ad855706be0d6c4a58fc52c4e30540c0817e849b0bfc1af835b13d63f14072835f13d60944126835b2c4e30545fd83e30ba6596c2f6867303c226ca1a5cbfb02050bfe2ed8553078e11941ad834b15fe070c1f882fe8aa7176c3ad835b0bc2154c08145e1878e03941ad873b04a20d7cb138fc5201a11941738d510c7e351a232c35b08c9174e2e085d3224d176e1af85e08bb33fec76e832f13463f147c780c72015174e9a693c2803f009400f823a8b7b428c26a90aa8b732eac459867f1e4116de5fd894a8b5f0eac44b459ba66e1fa469b41e185c20782217c42f131515c63398f36885f279c081962701323e644bf418189d205ee33b8d75003e3444ae682e718ce166c1e383f7037243cc158817b030110b687992e3207610b427b43038dbe1c1487992e30bda19cc21782271aea0c0c77f811b0db60ac49f9828882ff1b7c87992e30bda19cc217842d044e35d40bf89b30e120944910417f92964e5c0bf81750b8215c22cbc6771a221b7c2f685970cee3444971903b2a16563487944e998ce13a22b8d627020615c22cdc6610cc64ffa2cacf41079206e40e195352b310f7e38482510b2a0f7c87945978602182430580551f1916561e389508b270b9c23245719e821b9c7ec455797f64e4a2a9c3a5078e2e022a3cb930c7e2e3a29dd43d286914ce6058219018113be2778d8f1a323372298c25127651456028823a88cb07a4acc4121824245f4541445f9006205c28a42e580ae095422f846505ca117c12a846521221b2c32785fd2c42497c17084e5038214c4b16903f135514c612a845f08ca192c92f82e109ca0eb42988f7b074a07bc65883c3133a1c444538803102e1454614446588ca117a298c2552702117e32082550a62063cae086711132113c33e9629089e117c1d68c091a9d14c632581448a370344a274515a5224434aaf44ad82f21acc787901e869b0d34914446d8612513a232c255066206fc93142e585ca1d640f7943309c9)))) (q (q (ReplayFast.packedGroup 6 0x170c01c8e31213602f40eb87cb24ae1f4c88d90ab0566465c83882a90082425c0fc937a833303547a881a1209a012c0c180c103320d1c0cf84d31d7d067e85185c3007202dc0eb87cb0f9a49d40cf90712bda11f4854419f80de38c467e82a50566426c84b85bd24f9066606a8f51034241340c180c10b8600e485380bf03ae1f2c93a8199033e3afc2a592ce833f429c0cc90a3099203547a881a1209a03042e18039030602fc85484750985066606a8f510342012c060840b03323afc24b85e300f21c7c23180f1079a10da0ccc0d51ea2068482680c10b8600e40c190a7017e075c3e59275259e0ae485340d58182060c2e1819f1d7e066482680d5214e0ae4057803907c503560cc904d033e3afc06a90a100a6030485480af0306170c01c8347214611f41f1c7d524790d1e24a91d707c613fa0ccc19f01aa42840c180c10332408c1a3804687cb0f94853434780720d1c2ea90ab215230843d592232bce158c2b7919121490d1e75f90a7048b00bc01c84910b3648f425b8779214a4cbcaf381eb8ac646420cfc0c1048a067c85380c101aa42841a390a90306170c01c81eb214611d426484c3828e11460828fe8828f075c29281470f8d07ae24b84de833f0354850849b033e137c851419f81aa42840f58fe9030600e406085c3068e126c8d6904d03ae1f2c91f90a90a4a57a4811819f086243f427f4347816a02c4853904d03da462206ac0c101aa02c4122c1e32099035685480d51fd20d1c12290230182170c01c8489247a1dfc3e691d90a750d1e06a827783763fa2122c1051d7d035601d81830182170c01c82450a4a148c85190ab04ee066482681d70f921e1c04484bb01a909de81180cd0076060c26180890f0a4cbc0b485631a2615ac852424581822fec01d818300720d1c422878b048a43ec04490a3214e12ec8528d130ac609dc437902284ef060c0608e310d7a06640cf90ab209a3c0478a827709fd0d1e0c180c10b8600e48d487cd2bd2075c811819920990916202846f0076170c01c958322361144ac090a72156135c85285d5215a4134122828b08ae426c14783468b3748f405786808b2b2dac5b9459380ae3d222b9cebf007201b20a3c83f2462114400c8112820b03440228147020915c625f855da5963d422abc2ed1a76474a19fc5cb067e028a2aac0571329154e28e846087eb00e4aaa878310b61dfc42e855b04d214741fa45478b92100482645438a42149485581c31fd10fe61fc962f14310fe6320862887eb0ffc852427789323afa117c86b0ab907ae0a3918881c311f4981923c8073038482680391d7e06d431841a385160a3c1499097051241c201cc22f0072429c070904d03d6175485590a90256462485081a308d6126427c871b2146101488d8841106e015c09581031f6e3344214864b2c4d068e85480e1209a04acaa881a2845f038482681e303d700e4853812b01c241341178fb72aa2126402b8103112a03440f581b902ed07ae070904d037242a48558543180a466c8cc87510fc607ac34c8554845f151c7f48131215100e601c80e1209a42a421081a39f6e04c4023c1b51fd100e62a380390c623afa01cc0e1209a06dc84f81b9215606cc81185471fd2016c023822f21423d4405a807b0256012413180792152015c838846b092e04c429190a303463edc0818039016a060c1fa8277214a0d1e3319096834742b42aa869d07f1011e84d812b00ae09c4854949d04d6151c7f481311f6e040c070904d045e428485481311f6e125c85184c900be04ac35180571ea238c4451909726de2d7c0d18057068e181c30293390e52011c2a989791aa206e4a7f87e32332189a2a9c71b0bae4dfc18c454781c214ee0da904c885725e46a843e59d7e0ae624790a8845f120c7a8822f1d7e12fc01d80e1209a10441f290f70ef61e1c2c590fa845f038482682b908223d4413190710c0612fc01d822f107210aa117c4bf016a1e2442b822f21f514ce0d9904c8573015c7a880e1209a426c15c85318366408a27ac6bd21550ae635184bf016a0384826812b057213d4208c4cb080306e485542b990aa1e1c87d81830316040c7db40e181c20ae21fbc4bf1f0d03860708fb7027642a2070c0e11d7e04ac068805711290e8602b8102820b015c082434d819a3fa21a4d09b209a427c1fb92f686173cfc81142b9a15204d47f4428380ae041a117c58b09e5083e29090a8828b124c85440e1827e42a206ac6bd2149030602b8c0b01aa27ec070915f05da339c2b180c1051608bcb0e93a10a6620044019175101a20ac1418145057250d437586410c9e4ebc08c95cb278a506c6a0820f29260ed48f08d6d0b8a0fbc16982d509b2251ca3142b981c2457c02b8c0b018203544fd822f2c3a4e84400926f05060514338880d22ea0a2c29982ed272a3ecc7518d4128620ed49e391e11ada470ca6492fb05a60b5426c861b242d0a0e070915f00ae302c06080d513f608bcb0e828b0a660b5c32593e30c7e4f1ca1a83ad278a1ee46a0422f80ae302c06a89fb01c2457c17680c105164e540c18283045e0b5c16a81450cee344415c943525c6046487982111a820f8c83691ef2a02516c1d087708573030406a89fb01c2457c141822f05ae051473680c101aa27ec070915f050608bc16b81450cee0b443a886b70cfa015c60582111ada) (q (ReplayFast.packedGroup 6 0x425c33190a500a6079c84f904d0ff61a6caa540eda1b209aa046c1450032009c7db803700aa023475f849b04c6426c07690ad05861a7c7758cb905160a3c53d81a3212e09ecae690fd251e4fac52a8a6914e629c407285c5147d03b60468ebf0032098c84d80b32312126c0138fb7006e03b43c2808705160a3c84b954b09fa198c14485c3214a014c0f3834881db00640468ebf04c6126c07684fd213602cc0138fb7006e170c0d981bb209a44dc7f440ed811a3afc131909b0166009c7db803701da0a2c088808681db20fc00c808d1d7e020c0764111804e3edc81180390f121e8c93240ed80ae081c131918909360154013954b09ce19dc2199673081642948519581041e42ac0dc81c503520d22046c019004e3edc01b803900c202bc91e888b0ef21dec3bf828b107e48c4997920f0f9a4a0c84d808d20460324076830d2b86044435782e90a020f5c0f481d5209904460138fb7019255d414e837902cd023684d828b00aa023408890ad2aea475c851824b08062682088c0390d5e0ba428081b307ae170c0ec904c811b08440138fb7007209d404680ed052a1fc48e3939f022209da046c0271f6e031c13b4019804e3edc00c80c71fd2022606480448033006485380271f6e00dc01c90a9011a066404482331d7d022600c808d0092022405ac4971d29022685384c1214e428c2648019215202340cc80b5004e3edc01b80890f1e216c2798a9f0a8d066623a81992145023685380b5004e3edc01b8039214a12dc0464019a14e428424190a7214200e40138fb721f61e243d180b51f3600641fb424583724132119c4c10b350816037804f081a531c21c419d881a3f7a0ccc19d033242a475f814f091a429a0cec46b033a11ac20691af1d6638c47ce85f3040a08cc85384ff284a10c2119c4dd08d63f7c1f2422b804e3edc01c95150f5606cc3c3926b209906766fc83fe833311ac1ff90a9091e429c8c88575218a13f20c3c0271f6e545c3d58787097a49aa0b4c02715a23eda0a7c40d0465041e0138fb701923fa40838ebf016e44843d087bf214207ac0b441078392009c0ad8fe91f6e032401c918921423e6c3cf92311f5e57a4851851d1f59038605e930a81ab009c7db80c909aa00e429088770ac6464485080c5a236510c7cd4053838a42ac0138fb7007206dc82681bd017a408c0c2856f03ae5774916404baaaa4b7c1344027818a009c7f48053214242a402592bd1d7e12240cc40c5809603049658f510efe1f340138fe90b8600e40da904d23b201160dd9022804f014c85090a9009603042e18039008a034c8118107004e3afc01a80c5214e15cc3bc877f24621f3461090ab0baa4b2c82691d91ea103160138ebf008a034c81180e12146014c85080391c620354aaa84cd0ef242b491887af0a3a57a2013c04500960e8403b80e12146012c01380c50ab9041e0298101a14203fe24390a8808b014c85090a9009601142448106808b012c0809023008a03fc083c19d1d7d03fe8268053214242a402580c10b8600e40838116808b014c850804b018208ac85585d5214e15c40228ebf030e1572022c045029e015c07f422b8202408c854804b007230848d4877f03323afc0a783a08333012c01c8198820306cc0df90ab2152148c08580532142012c01c904d033a3afc0af8035067e04040288122833b01141414117806a028a083c77f0f9a47642ae40e180964b2c7a880e1214e10f485480c10b8600e408b8fe90a4a041c2de85d5209a06740cfc1bf2045067615391d8822f42a402990a108de012c01c92bd1d7e48f43bc883f2236070c8554107809642a402990a108de03042e180390a4a3fcc42291a910ba57a42af90230246034c2c940e1a152014c850846f009603042e184c90ae202d406a84f31d7e215c08292572b063fa2029d0a9009600e408b90a30fd23d4402990a5033e3afc2a180e080a706748538117214642a41228ebf08fa067485382451d7e103402587e91ea2045c8518053215200e491e8779246210e4971810701a2034c7f490230a4a57a2083c22b020d0916206849b2a8d067608b819d09ba067c2519546833f067402583a100ee551a0cec04b00ae29220ccd23d0ab9045e08b804b0aa9061e01c90a9091e48f43c1885b0efe1f3405780c10b8613cc26590ab037e408c8ec84112099045e025855d01a23fa40699023081642a401c80c508d6125c24a8ebf214e48f41228779030e48c48268c21080103160688fe901a6408c06290a90182170c01c8553022648fc8d487cb0efe476482691ad1d7e124c91e40d5809603042e180390ae2555496f8892809742a406080d51ea200e40cc90a10096429c0d0904d033a408c2e18183017e075c3e587cf10b6495c3e384810bba0aa40cf90a30a86045a0cfc19f1a2613cc25a90a4855300e40cc90a10096429c06a8f51034241340ce90230182170c0c180bf03ae1f2c93a95551d7e1f2491185632bce11420cfc4cd098e42b485281c50cc6427c39c90968097066485080d51ea2068482680c10306170c01c804b1d7e02dc0eb87cb24ea4b0a025c0d51ea2012c0608e31033e12641968096833f428c0cc90a1080a42a402f80d51ea20684826819d204601f40d3804b030603047188097033e22c41558fe1232e41c484b90ab008207e488d88410ec604141a6419f8516) (ReplayFast.packedGroup 6 0x428200ac0992311002e85490ab0392002c2498ebf002a429c00c80b51ea10056854800b09263afc23590ab0392009c00a81a32141005685484870017005485680d5213e42a4855802d214a02040138fb700163afc01880b7014606943bd877f05820b1c3c387cd213600dc0df8f5120460a840c287a100de4282005c015215a035484f90a92156072401690a5004e3edc0ce800b022e0b0484d8263037e070c838902302b603240c2805f2312428430184071e8e10a441e87a680bf009c7db90ab002a42b40ce81bf2046061406481c31fd242a40e48039214e00642e88f131ea2051c85080ff2145002e85581c9005a4294013805b0016017c7f490a30332429c00c8f5101fe428425a81948333017c0cc90a2833b42ac71880bf016202f48538f5121361abc2168500822f42ac00a90ad01aa427c85480271f6e045c0c2819e822f00b4852808125661e1c42587c7006e3d4492d8839007248740708e430b86426c85382470936045c8504037804e3edc01c819100320df407081d50516426c1eb8456802b035484f90a92156072401690a50102009c7db80390cfa0b3c00a90a1033a3d4401b80b1032200640ec81a51d7e46240ad957f2146017c2048f5b087e0c0c3e380e12135069602c81a483b3009c7db819d1ea2064405880152142035484f82cf215242ac01690a5010211ac0ec8ebf00b211f492d90a32242024c7f441d988d606747a88019004e005485090a9215607240d1c04900f2056cabf847b2145067600a90a1215242ac0e48e31033a11ac0ec8ebf016a429c03781a30fd10766027848f08fa429c85183470fd1067606a909f059e42a401690a50102009c7db819d1d7e016401880b7034b47fc051419d802a428406a909f059e42a485581c9004e38c407f90a300be0674853806f0fd2126c0d1c3ab1142465c27e419d805a42940408039017e17440c5921c81ff125c04989d8802b035484f82cf215200b48528081020e3afc00a805b0016017c7f490a301fe065425a90a70333126449a4195805a429420380271f6e00fc01c842510761e940778167830a01120a7c4bb1e8900568548487005a429404090a901aa427c16781071d7e107c00a80bf016202f48538f512136010c4588117106a20fc4f490a30932098c838861112e9045e01690a5080e009c7db84290c06431c8384015805a429404082cf020e3afc20380271f6e00fc01c925b256610fc3d1883924c21f1c21284bb1ea2010c221920b03060a2c0708f9b2136005c7f08015212d041e02c8489016e47fc08b40d5838a42aa062c0c9204502d6854802708d6120423a90ed2142428c04cc09302b502567f090968033009c7db81910031019e41b884d096a12ac21385630bfa4ba42e0402d820e3d44016804300ce025405a90a0812b02540c180670826053c81180271f6e032401c819c812b041c7a884430059019e0838f51005a010c04a8099215642a485180271f6e053c81180c9020e3d4401c8183018a0814850402d813242ac0a79023020e3d4485484a71c623afc0338167017202dc853909b209a00b486390a308fa06540c181a501aa1ac4b2541958a4200e43f48123214208bc88d4099804e3edc0a790230192041c7a88039032a42840cc8099012e060c011819d9f3612cc3cf856320f106660138fb7032a42840a79023020e3d4485481990046010c2598ebf0ac6122479f82448333053c0838f51012a009c0dc8d2c832b041c1028f508317060c3f441679d7e02ec033414f820e3d4425381bf2156053c0c184431d7e019c05b8532829f053c2bb81071ea206fc85590a929fe06cc22187e9209a3afc78a90a0829f041c7a881bf215642a401c95772322344c259819b2142428c201904d08de3c6a083c14f209a068c855819f029e41340d190ab004e3edc0c880192152070c083414f894e053c0cc8400829f053c0b3814f032a428485480271f6e429c00c84bf0316408c0da8fe909ea148c1154195892e06720a7d0a32152009c7db8039032a053c85081d91fd206e4855911b1082483c932804483b3428c0138fb7080248bc8d5911a832b009c7db81950031068e2538199004e3edc8548039016206442e5801903ae053c3e590a124ae446c85181678932059a0cccebf015e019a0b3c41307fe344c29e84fc805b059c8268e31005a126475f80b90682426a016c3ff09fe13f43ab8671103e49c4016809882cf104c05b8ebf0932462c27f91af0c45019e85490a5004e3edc75f80310072019c853848f0b9201a43bc883f02ce428488d90a3094a0fd20b3d0a900ce429c75f848f0072009c7db803100d21de4918922f1fd246442b180ec82233afc85490a7091e009c7db8039006201a43bc9231245e3fa4076c0271f6e06d40dd830b2099019e85480271f6e3afc018803900ce13f423580690ef248c49178fe92152009c01c81b5209a05842e589ee80cf170c2c890a9004e3edc75f80310072019c3bc877f107e48c443a885d245e3fa407690a10912446c2ad856121461474689856301ca06ec811857b198a512c0f3904c81db170c85480ed09f219c4b3985ed086103b68c885630b2213fc24a90a30b7a14842d3408d81da3afc046826e81db006424d88690032126c8c480ed00920a2c131909b051e425c13d8607168a13fa076c5c3003203b4131909b051e))) (q (ReplayFast.packedGroup 6 0x1bcc849836f0b2d01862f691a70bda41ec04a85ed012e16b42888060812f17b419582b0812b17b497180fd234e0da414e82b0812719c407c9574811b1ca4366838e81131b8489c40698cee1b7c80d4067ab8a512c06d40618af2017e33b906e80a7589c7ae404f81d22c8a025c057133d011e8768174808b19cc13e90f2807f522406040298bd619cc07a8fd50c15008e0148023047500e65c38328806f095c7b4402d81723d2c01992ac804f491c9454019876a453200ac74f21c9002e00580392155002e01f90a1002a006424a90a7005a429401384b71ea2013c005904d2496408c01b8ebf017615bc088403980160912013c039006e3afc00c846b004e3edc0188015007e428424a90a7017601a43c1885b005a429426390a90016413427985c9080100fe00c846b004e3edc01b8ebf006200e423c80271f6e00e401b8ebf005a42942038019006211ac1f390710016413441b920f084a12ec7a892d90306066c0628f9a803300dc75f80192142011401f8039004e273c01b8b00807f002c8268047007e1002023c0190201011624490a8807f009c7db80371d7e00c401c806d005a429401f80192142101c005904d0ef220cc7888530807f00fc853801508c2008c00c90a1005a429471884bb008a3d4201fc02d214a00648508407004e3edc01b8ebf006200e405d84852aaa012c25a91a50ef21dec2e185fd1066019c97484ab183242aa00cc0150816154c01b8ebf1c6200fc85380191fd2024c7a88145004e3edc06380371d7e00e491e87792462044a01fc00b209a011c01c80371d7e12440138fb7006202ec03496470ef100de00a8f95215200dc853802d214a009c7db90a1007e101c24084b5084a20d44199044806f005424c8f39006e42a48508015093256242438cbb01ca43cc12a8cb4806f005424c800b209a00dc0f684fc806f428400a8499005a429401c90ed1ea212ec4ee4015801641340da80148033002c29d40159fd2428c8548525004e3edc01690a5007254543d9884908f65602005c01500323d4402990a1009e00dc02f8fe900161eb400a90a72146018423a90a880c300b4852840924ae0054853808921b5002e00a800b214e173405f80271f6e00e43e5816703ad017e00a800b214e173405f80271f6e00e402f923f0f964a8a02fc0271f6e031c02990a1006e002c01c951724f6147496890a280a7005400c8f510016429c2e6802d214a134401c84b500963afc24180bf09e621643e6908f03ad00de0058015214e173405f802d214a13440138fb708d600dc850803f080e12d427988571072109201bc053214611ac00a80191ea2002c85385cd004e3edc24b90a91d7e062c01b405388d6005400c8f510016429c01690a50072102402990a12152148486d88450f9a062c7214053805a4294204800b002a429c2e680bf09a212d427988570112495c86d4045808a49fc27e40459142025a00ad0a9002a428401690a5004e3edc00580532046018404084d1008a041c75f81bb00bd018601690a501020054850800b09a201140838ebf080e00e423584991e36428a029c0c9030a15bc7a3925d2459011600a90a10016164401690a500a614740228ebf00c20224851846108ce1054854805f0fc606ec81185810ade52c469a4089841e002a030c49901190116005804501120182046c20f2145022623580271f6e42a491780891fd1018600a80610119022601690a50376562c0764053814200540298ebf0112023675f90a10392009c01c90a902c212244e74089804e3edc00a90a1007e002c01c846b00d21dfc42e90a90b96156a029c02d214a00548508407001600e4029846b0932428c78d90a880a7014c7f480271f6e02240298fe9012a426c04c90ad059e023204cc02d214a002c26880271f6e091c0dd85c3204606140934095858202360e0909e80a702a401690a5002a428420380271f6e00fc0408039018e545c22580451d7e061c7a8808d00a6426a046c04304c641c40fc809480a7002c01690a50582427c02985cb215101168d4877f02d100560228fe9004e3edc00580992a2e48fc3e58015007202c405081d70b86023423584fc8163002c0228fe90132009c7db80c7005a429426881c9010200e442180b1016e3d442748ebe813314742948098808b02d40228ebf004e3edc01690a52382002a05ac015005a429400584d1004e3edc85485cb016a0354189902281ab0124046846b01b20354851840b283a00aa06ad0a908f6023205ac51d0a420266af190a2811b42a400a800b004e3edc01c8e310b9600dc75f849b011a075c0588f510127024c3f4408d8f921e1c04687e91c62009c7db800b002a172c01b8ebf0936024e1ef806e811b07240138fb7001600542e580371d7e46240ad8f5106fa02340dd81a8811b126c0468a68806f00c405192770f3100560138fb7030606443f48f508017072401690a5004e3edc85590a90016133c26390a3214e00dc00a8ebf0062028c3bc92310132428424a809308163fa42a9951681330724855802d214a002c26790a3098e429c01b90a9004e3edc00a8ebf0062028c3bd8837080e10942548f3f033d00560e490ab005a429400584cf2146131c85380270932005485081c300bf009c7db81c9005a429401c8fe902b6031c876814f1ea100de854802708d6124c75f8015090e) (q (ReplayFast.packedGroup 6 0x1ccc9a08204840f01f403f8386840b19f4b05894e83bf531c0d241a980f601fc14c41a5812a0b940d288f925e623a497188a7100608440d488f303be1d6c2c188f483bf1e5c9cf88e683531b7c453881700fe23bc2c488f50eb608e484e88ff2be223aa0d2c1a900ae06920d4c09505ca229c3f7807b00fe0a6410881a903be1fbc03f807b0532084440b92fb012a0b94401812325c60e9448b89271282474c0bc858901c606ac0f7896283bf4b8c4ae41a98b0a4b8c4a041a5812a0b9445387ef00f601fc484944525c5066e072809481d308a49714095834a0254102819a812b02540d480e9032f015c47340e9835202540cd80e90b1623d2074c1a9033602544aa807d00f6077c46181cb01d2065c3e291c72092528447441dfa0d225520d4c0c112aa06a483481df294223120efc95500f6066403f81a903be0a5c8349489129e1fb48ba92451f66234a0efc207041e41a40ef420f80f601fca0b4207840e24644c688c4840f4eb41b288d0835306640cd895500fa01ec03f81cb01d206a49a881970f8a471c8248207275a00dc48b4207a94224620d3c7e1273d066e0d388dc812b02540d388dd0b0e163449e40958336162c04a8239127e066a04ac095033616344a1419b812a069c47282390336237a0fdc2390181066602b8906820f015c4864095812a162c0d38199012b069c0d282070cea25540d38095073a4db49894095834e025411788d4812b069c1d88095262601f403f8c35103a2304a60894f2912255204ac67512aa083c083823301822554970902b19d208ac04a81fb120908ce3be890a820f254c4aa81a7020e237c01b92e119d2238404a81fb11b1041e8d894c7129a2554083898d1199041e145895519d22634083422f8b1a247a115c90b01122422114c2110709083e3a8875312c9081e46b82058b1a24b20d3c955034e03020f4c2d701e5076626d861b1d0106a603d807f03b1069eae981a500ae08140d381e9120e07242ea86f900fa06a449789572ac224820f4c7532735069e3a9936d03c6177c0df87530bbe0e7ca448207034e482c0e1815903c207a44cb4207929e01f403d807f1e622a7410486631e5e186c79e42058ea658da0fdc643129d07a603d807f1192230c46392fb10361ef497c829703bf233c01b88d083b30a5ca3483e083531d4c49c8585255225220d2cecf12a9068e84886cd09c1067e4a7807b00fe067c7a78f530cc618647ac419f80f6186c30e8f790cc62a120cec08100f643e47aa419b8b1606662c488da832b162c472418b8aa2043c0ef41878c9605820bfcde51bb61a846f4416b820605aa0bec12b01820474281844f05ce31f47e48079064609aa0b6c02b27fa0a020b5c0b102d33774394404f934e013c52041678c7e190c65c416180ae2dc20adcc032c3658920a7c3f9143a28543258d4c828f2b241728acc828b0eac928412780ae0dda08fd1c7022f22ac9cf41118b860302083c9850dba481418683f1275a3cd47b985fd0862273c53681030dba4f7c349831d07aa3f1c32180951e41040629a90b9256d03fe1db941481fb1baca144007800e110207cc6df273903d65dc8d4681db1fbcaba827522cd036e45593c681b32efc06ad43d019b039465d4029845200a2062d157195d02fe40b8a608127024c97140298bda16ec8da958c802b1a5c3808015005102d636f916c816713dc97140b1ac4e095485940ab8c8a192465c40a98422048a050cf73018102663a980c0812b1a441e84089806e0302042c3c105c901861908f4880bf1bb48a640378142017c3ab803703d2026497186df0eae3ae404a9074806f017c33b8757149a17b497180fd2a32018423386df0bfa3ae480380950cda41d4151838906f254941c5838d01521f6436d8089006e421c8b48757210e1c3c54e86770d6e19f407e85fd0d36170c38d898d0e5a177c13281c9015602c44e684932bf602d405f8ed7010a11ec755408581660b0492d80850a9e148c0b58ec6810b02141b340bf88f63b32042c2c10166435490087fd010a0b7c521948b153102d623d8ef709a23bc2058c0b5195e05fc0588e99026e3cb205ac47b09263a4a058c52109d902ae54e835f01623cac0558f80816302c405a8f04816357ec05880bf09aa14a47f78eaf05fe3fd205fd0f52012454481b82c10166033412140b1995e02c487a915101aa40da058ceb508fe3b1477e8ed10596031201bc0a9149a119c3ab869b0b861c342ef81b503ce01e4afd80bf01620d1401b9127222e441c874911d205a3fec29480d585820316059837a817f07ec54440b1953a0d7c07280b11e0a3e0405ad1550cb102c62758a970a5a021479580ab9d2e3ddc0558f5681131b7c2f687571d7219dc04a866d25c641d41c5805f01fa546452687d90db61afc15180892a4a182403085d5053e070c386816d01620d8413281e1069502c60ad89eb2bb2176487440a98b6215f204ac05f0cee17b430480fd2ce5017e04a805f09f20f2202fc0950bda017a050c5ed0cee025ea8d92e2812b1d7c3578cc880c30254030875f0d5e16d49b3406180c2544c0be90c4812b1d5ca8c80fd012a1b7c33b80612a4a015c7b985ed012e18243ec816d0152367c05081e903ce0dda050c099014102a62da9189023e464a050cd9f2c260dda04cc3c32261025e3ab843a812b1b7c03085ed0602) (ReplayFast.packedGroup 6 0x4492034c69d0d3e439a022c0c104aa170c95f40298a6e4d2200ac6f12661004e06f82f0802302540728069114e025403e8011122245bc3228651129e004c01480152536580c476845d008a3eea00ac0150052004ca6388fe802b0054488806900524b8c1088013002201f445d83b526c619f434f8a4721e2065a014c0130022025400a891100d219144a7864b00fa22ec47c929b0a6a4e944b840138022025400a891100d2229c322894f0ca2192c41582d729260f6c1d6801312e232d41cd938312c622444ad4013812a0054034882b1222004416b83db075a229ca49805700f601fc14b87f10c8a253c328916f0e1e047c083890507364e0c2ca4011922201a445d88a71056203c04a801507ae1c3c00880a722de00a41da9363263219f400986130c36020419b90f30ebe55d429191690016049c09581130f6621ec83385cb03d6169a009c069114e005404a916f1056203c0098011014e0294345888f247e49e498d83370a460c6c0894081812a01a440786410c36502c0464029812a02044a78641012600a44b88a4d05c60462014c07d25c643cc01480950136021408c88fe8137025408c8106810b02149714093812a02044a7864100ae25bc5b894c725c623f4042c2110109020604a806900fa203c040897300ae4a6c34b924d16e223f411e824f041e502c4b783ad0ce64b8c11b875f08360e6c91488e2810317cc03e8d5f29c6519447f8107041e25c401b84f1032a25aa03ec095002a026c03e8069125620ac04083db075a0274494874b0d26204c049894f0c82249a04ec095013601f4495864b0c8a249c4a7859f03b9020600a809505a2293449482d70c9623aca63892680fb01a44078095002a01fc07486eb2a423e7c11e82d100fa041c02b8a4d249a0204485407d80fe0054074916b1032471c04a8f9f00d21bac4079521013a004c052807d0c82192c9d091b880fb01fc04a801501d201f41c2821122d6206408f80690dd63e7c168880f2a4208f41eb870f12e22934926841d08a903a648d80c104724f5a04dc09b01d201f403f8015012a1b94995867d00d222ec74888a710564794952950d05a21a7c2e58919122a19c45a240e980fa01fc00a80950dca4cac034880f0026029c052952103b23e7a04dc095013619cc33889270c9624a204dc0c100d222ec00a890f263216449b1867d012a03a404d89270c96193c49491e91239026e2f6875f2aea43cc04b935f013503a60348095002a243c45d936310560954493803729261a7c494409b846a4642034c057012a039408d82110136069495b8225012a1c3c091822301d201a494d937902b501a600a82d100d219f4488801912ad046e401819b120e4e7c48840e9812a1bac488409b8fde015c04d8057042223c4483821925c6253204dc1a910060254473939f01ca23a2034c675050a088c105401581360254497819b05ca00544b8818f00d1005649780690136005402b811b1176066c04a82e512ba19c4227894f0c9232d444c85030cfa57cc4b1406980d20254497809b12de02d607282e4813701a404d80571216025407292e312320844118808511f9026e00a892f012a362ca6392e301ca43cc2279191231e01bc4a792bb0339023602b890880d3025449780e505ca01a44a6408580f601fc0d34069812a1944322894f00ae241c03d807f25c608442cf806901b202d44764069812a19144a786730dbe17cc6ba80690e0e1174a614069802a01a44ac8585127501a60428095125e45cc46583d3018100560348953012a0054040c645129d005604a8199002a24bc0cd82e500d2023417d85110e0e03a42cf92e30bd608dc7de923b04ae020403d84fb0962026c7b340e9812a245c4b886eb05da19442f99621207e4eac0f994210216164433e823d2b79023604a892f03360b940348085011a256c8b986511122233cb1083d312c50236497801507321b7c0608673039d005604a892f03360b940348057002a24244808903011a07ec486408d96e201ec03f8207103620743de88c12882253c2cf92e3288a239a00ac095125e066c172894d00ae01a40cd8095125e0b94042808d298e03a400a892925f6047c40c4015925e02543228015129d03a603e807f01d2243a046c09500fa01fc046894f0c8a25bc0748928811b025404686e523ca17cc0bd81df124e245c4b78819103a0bcc1db86511022230439988252c4219f4a15895a82f701f403d807f0b3e4b8c1088385121e23ac05ac11f0fe20a62046c07d00fe25c4074892a80d3066c497808d00d2531c97190f3089e4aec8c6806f129e067c0ce408d812a24bc1728069196a19243388cdf129d01a602b892f00d203041b48c3d02f501a6042892f012a0b9403489170a06113c4b183cb2302233a034c7590dbe19dc01b92e322fe4b64a638d8b044e43cc2f6844f00d247ac90a92bb033d021649788a7011a02d402b8817129a068c04280948237046c0d241dfa61a24220d2c8170347248497d8906823702544a68c6705c902d602b80b5114e200c08d80691216045c48c40b5816a022449440b580ae229c40b92fb01122dc2046c8a7102e24bc04a819b05ca06940d180b50e9e015c14592f30746242497d8927078a0a1404641a3914e069404a82e5114a45d440b81df122e25c43758207124e0a1410283ad0346258c2c48940840b))))) (q (q (q (ReplayFast.packedGroup 6 0x43c33e833b299e3f72050c0a10199032606280cd01b2090c06480890ea232d44c689cf031a1c4c657418d8bca0edc17686ed22ae454c40787751006205c7c588c1273e41246ff850b1fba085416482788193036412183b705da03143768cb90cfe510400a88bb117a200c40b8811273e4a446ff8339031a03240fc8241018207742b1827883bb27340ee8ae2848703145708237019a090c1ce936d0181090e5258c1103bb574c06640138cfe1bb400940c5818a03620bec2d72a8103561228b20818b031406a8cb502fa18fc65c417d80ae0cbc14580cd131a273c0be81dd1679031606a8cb500ae08dc06686dd076a18fc65c898d139e090c9b1948b117622f40e5880310224e840608a2b2a4a3dcc0628b308487015c06680d5196a18fc65c898d139e1d441da86ed046e1b7433e861b0d6e0b441ed882b105a200c40893a12a420cdc598810f1d720e7c6578f7316a903563768089197219fc06a82d70031035606680891972015c11b80d50eea2304a20824301aa203c401811681ab08dc0668d11048e035413189cf04d20284657426985da0cbc39590390b66022465c82370bda43cc971809704220c3c400917526aa16442d081f318a9098e04d80cc848f033402b8ecf1679090e59e8ebd166108de11b8671197108de02b8237048609160668363063e4ee2121c0d5046e2cf4121871f164219d43398ab7288e2d3c16b914f295616342c892a91455090e121867b046e015c39380cd280232d465c863f16b252249dc4243848619cc974823700ae2cc455b8b5b0ce2035411b8057167a0ec40668cb905ae0f6c4149175298252245ac424380ae4ee411bc2370ce632d211ccfb3019908de2fe92e9046e32f2009c3b10026530211bc67501aa033411b8cb9275a26344e781dd819a2b8406081dd177e08647b99501021e32ba11bc2370e3e0334843867515c20b5c10c93c7177d08de06a8c50846b0ed423240d59d9e033665d80d52c42035465a8cbb0ce203340608255046a1b2c64f8ef525b9035606a8d23046e32e411c82d700ae2efc9718211048643c45a8424384560ed465e41a3a48a068a11cc057046e2efc65c92e3042208e41188ab715ca35b434f93c684734b8c060872b047200a41188ade846f32ec0558a65018214640ec8c58846b32d43b280c12a4a0952119c23725c508ae11580c0845f0c1c1ca422ba6d208e453a422990024e7a107d30f0a2a000a0fdc1fb041e089628c80c083f707ec53a420f844a0b9410781fb277d083e9c0820e844b3054107c20f03f604749ea420f83f60b94535420b85ca2a92103c37109ee01dc5d2420589e214aa0f9d38906b9068e9b1931909b20ed4176883110161dd41ed83dd273e068c8e1417d86e605f20eed43d01f1073e07c81dd039d077e63a81dd81ca03e20e7d43d18e903e607c8c51039e31cc0ec864718e1076601f8c75039e31cc07c865118a103e607c8c7503be073c63980570e562d040ec80f918ea1b7c5d6867325c6084462e939f0b1a200452c80c122ea1d4ca4490dd18e226049a040f983b22eb40e78c730ce64b8c1088057298e43cc6ba8237044e2d041768c5d23de047c2c2939f0c8a22f4635880118e2203407c8c7701824e4497a82fd18d2260441240f983ba0c2407c41d983b231d463781eb839e52420ecc1d9007e31c20efcfb318ed07660e78c730c7e31ba0e7c0c1006e31bc0e78c710c8633a462841cf818204a43e08c75018200dc4eb40f7a0864e7a070c2c101c21f3408c407380e6048c07b83588353015c55f41a7818208e4a4340118022112a0d2c0112439068e0088eb0833f00441a9419d8022518a0cdc011081d0666008921e832f0044a1c419580224a5a0c7c01121a905ee0088842823700443cd411980224c5a07ac011117d03a6008889a81bf004490040938126399206ed6091a9902b62d69268814f2d442118b5c81073ecc9e74029a79e00a4861808306d60302052c67123d1020e9748ca1006e331a014c029298e020c3258d2e81074f3c7d98d3480534f3c7d99487279e029c06f80a5064a00a404180ad0c961a5c3228d78815b4b8c10880ad21e61a5c158827501d102b63828301079e54fc05681bb072d02b636f86610db60374438408381ca192c07a8c8117c20b5c3228d792706580c9268d57015a08f413a8107075a40c40418d71052e4f844484107a2b6502a041c0831aae1c043758d6120621d040df8d7103721c842a481ad23fa4ac40c88a9a81eb4b8c3af95750422344c13a960301d303a43228be281d3047c3f8864522ce320a014c0a50d364ba462a86df05ae039405592e3178219cc2f68ccb0422089c11b90f10e021a5c2d49603075a1d1c20d802907fd037e7d980a501be02c45848d7d1872321410c82d7230e18fc5f384191a99037e0588476814f4f3c7d980a7139a4ba436f874f074a19cc39440a7a79e029c06f83c507321d3c97193872809037e05380b1a5c643cc33985ed23225422053d3cf1a5e029c172863f1a9a1c043a78697249a580c3a080ad078a0822053c64b0c7e1e546a640a580ae2da204ec39f26d9026e83480c0812b025414882931c7d025670b828f1c31024e0388ddc811b1c7439283fd26b50216a278102810322e4190879080ff053c215962b2c4603d203ed62701ca02c203dc6c310cd01a603490eb0d46) (ReplayFast.packedGroup 6 0x3346d980411b51007e09c801f04ae1b1c364805502ce18e44cc822b006900ee2358430806b1b243918fe6803f0144115803b02720d841b88035075a007c07186df0d9a1c940688391159e03049f8825481a306ec0d9815880a300ec09c836106e200d436f86cd0e4a1c7436e815b03b22f6c1d781dd1e3230aa01ac01f007604e401a8051029601340dd81c11c9639a47378e0b1bfa02e40c287a080a307046d84035803e00ec02880351be9014600f803b025605a4235804d00a2392c6d892730ef248c40718e6f02b248bc0dc8e7080a3007c01d803581c6345200fd249007604ac0b4846b0272013436f871d0dba070c22e8257006a05240a8801f1b5a39546f88e071c5e02dc8ed8e4b038a177c0688e56803f00ec09c816908d6070c12b803502a2052422e86df0e3a1b7400f8dbb1b4a369c02881c50bbe36f4068cd2100e6172c291864b1acd01466d3804d0e4a1c741fe8b1f039d007e01d813902d211ac0e1845b04ae00d40a8814900a21b2436386350c2604ac36580b924e61de43bf8781244a1f343fe801f01a204bc101802b01e2034c331857f14e9018638e8060825f02e47228e2d1bde593c8ed80171c8209240e285231c8d0346145871d057a481c16d8e0507b238cc0e280618bbe030200fc0b902a2014409586df0dc2007c11d806103ea060cb278e3b1c0a173c0eb40358d921b1c31a8613009a1b7c3708da31bb6377c6eb8335006a0afc3bc877b244a1e1c41b9207263637640fa801b01a2083c3318de309761092068c04d1bb60a2c1528003055a198c6f1403b80760752040c61d1a99019e6f0861d1bad00ee01d81690272013436f86dd0dc236ec72a8e77017200d419a877b0f021e1c3fe80671bce095c45c8081020638ec068828b03060afc6fd82db010e0f5c6e6812708420cbc9638e1280cf013472a83350ef6483c01a846b0dbe1b74370815b00fa184c22e818300ce37ec09780c701dd019e0268e550e4a095c0338e3b065e055a01dc169027212840a7813f1b6600ec6d18131027636940da8da6807701346d686df0d8e1b3436e86e104ae22e404081031b5603441458183057e369409a8da70342368401d889f036e0f5c1aa8126827f053c235804d0dbe04dc09f825711720204068828b1be237b415f81e4827f053c09f813d026e37440da8dd2829f1b7c36e86e1029e27dc22e8315198107960f287f924ea49cc19a81371bed079605c86c70d9a1b7416d83d7024e03941aa89f7026e04fc0db8dea83ab12840b441c38d921b1ca1d416982d200fc0dec48b090e36ea0b4c03f1b66124c73b4139827236bc0b481ad8c2649220b4ce5d00aa059c72f847f009a392405c86df0e4a1c7439186e113421034730824d08a605a4424936f0f0604ac93941678dbe475a0abc2bf1f6a55b209cc139009a1b7c392871d0dba1c8c3708e491b5e399c161803504e2080434f848b22ba0a2c987851502d2399409e815b1a8a35444fa91cf29ca095209cc139083e128427f4139809a09c43179248819b00d40198e1e809b013401f86df02ae04e42188167035603346d941ab891605ae2418db882cf1b7c0268157027210c401f8267046104e6026803f0dbe1b2436386dd02ce04e4739848b1b6a097431c831682cf013406a83ff08ce478c27f415f886239d20abc04d007e11ec2388e770273013429c40739542351a026c6df0dba1b84026807302ae099c0af8139020601f46e98da3027e379a09cc04d00e6055c133815f0272369c0b381bb02d5059e0ab8267027201cc6d3804d02be40640b3816b9b4a04d46dd4139809a01cc0ab815f027205ac0b38deb026e384a0b5c7251ba606ac09781bb1bd504e6026807302ae057c3928133027205ac0d581bb1ba105ae026807302ae057c09f81331bf6059e39286e10376146a0afc6dd13ee1b8436f831513e1055e03986dd009a11ac06a86df1c12055c6d780b7010a27dc967822b01ca1dfc0b587cd0306075402281d707ae2cac4ff8449143502166d78e090e4a1c7439186e102ce04e40dd816901a202120abc0d50d921b1c12e800b02ae397c30e86390dba353467a8e6482af1c7436e849927ca3992039c04d00e61b1c36681b7036a0d3c0b581e3018101ce026825b0dba0fcc09386c70d9a06d40db8354809b0134060961105d2055c11580c12c2201dc36486c70d9a1c9438e872303ce0fb40e181bf02be056412d8261024601cc0d680f1102a3f8401594712cad055e060871d0dba079c4e99486809b01dc23587250e3a0dc40f283fb078e0f4c1b882e107ae04ac06a86c70e4a1c743658f3303ca0fec0e281c1037a055c2bd804d1c2a36f4700830509c6060c8fc8dce809b1b7c36e804c82cf059c6f942319cc6120c72e416b8dbe1c9438e86dd0e461b840b541dd8dba31d41da8d54831b1b7c392871d0e461b84859810302d1059e6d781331c110366115869881ab4c8c06040cd892239d204cc6ef076e474201fc099007e033204cc099196d032659683dc818b3bec964935c8143149c0ca4099847232f404c80c900ae035204cc0c9018a08dc06686dd0142015c55b8b310132179a050c0c9018a08dc0508089197219fca2080151176230402b881710622adc123950d04624e3c0c483ab145502861db82f30192031437680cd196a059c0508caf00ae263455b89cf1e6a)) (q (ReplayFast.packedGroup 6 0xf5c02686df0dba1b8472a8dcd05820a4c8cf8147130e1eec55e4059803e0994713405580aa002c00f805302aa007c36f86c70dc21b2c072831526b6520c5288cc1108e483401f40558372014e029803f0dbe194432786491a8a1a446a140538016007c029814d02a64cd2029c061038a002c02680e501190146005801f009a1b1c36681c525720232020c01f0dc2054c081400b8016030201dc077003d00be00f86df1c69002eb1d802f003e1b2436386dd007612647328e5f0082002c31c861d1a9a552cb164041803e00ec24d8e5d1cca00bc36f86dd0d96096470d86032646552c0c68cc11dea521a01dc4ff005f1b7c36e804109f200fc2188e5d0d220c5a00fc01f007600bc028403b807600fc249803f0a7206f46d94051803e0106026965e807736ec36f80d1091600fa01ac6dd26961474038402f89f20302016c6dd129613e44f5401f809a00b4136801f005e00fc36f84a509460154adb402f8dbe11ac017963d003e05ac017c01f006a00bcb288e86806b123c242846b006714e473b40318dbe1b746a3402f8dbe00ea016d249005e013401682571c9100be017804d005a36b400f8e530922184c70c8fa90f020944139886d00b100be026802d1b5a007c7298491007e02ec30987250dba1c8c34e8e590c5e393c24f84c9005e095c1dd8e191f5200cc3bd83bf0f0e1f44728899b1b8a0aec3318095043e022c043864b02c900be0268e49005b184c00f802d005e1a7c3518e890c5e398c00f8e7b08fe00fc24f804d2cba1c943918257008200cc41083bf0ef63a0c3c3899b1b960aec996818300a500be0168613003e0944017846b00620b0c01a825700b20134b2e8613110e21f441f878300d6208400480411c5622243178e20806b00c41618613005a007c017846b04a2398c0368e67110e21f4317883f0f06397c7c28009111100c6309802d003e00bc235824f04a21b845b8804d2cba1b7c01a804100a209cc036885110fa1fe43c182dd1f0a3e8c1458031041d01b62358613003e1c7436e86530cae08ac06a82550182060c0f185c3293e1664704808527ca16443fd88b714450146235804d2cba1b7402880598cae194c38e86e104aa0304a4f831480a3214443e87f90f060b7c93983d70256049a020ce2504ae398a01ac0332ada45743c08219146100be36f803f035612440af402d803e1b7c016803f035658f2016c01f1b721a8c6dd801f0e3a1b74a1796371a41007e02686df003e13fc017802d1b5a034c13692492b2636fc34f8d44805b13fc017801f006a01340168e551c323934301806d0f0221b41369249094211ac36f86c90e3a1b7439186132b26116c22e865500e633041f686670b6212ca016c01f009a09b401684ff08d6007c0178035017201ac3c0886d09421b7c364871d0dba1c8c92486132b261174020869f1c5639e4301865500e6330433381231a2607b44e9404188ba184c23586c90e461b2c32b865322e2094412a86671dea344a016c4ff08d6007c0178035017201ac3c0886d0ffa389c73b860300a23a14020805900de1a7c7458663005a3912037c6df0dba36641de80e522d2391202cc46b0c26564c329869f1d15014600f8e27005e39dc30184ff08d600d405c806b0ef620dc20384b9084d00be00f802f00b201447424059809a395471387250e46266c09782bb1b9a014e091813c80a313fc235802f1b76013472a801f1c4e00ccab68779107e125473e84092422092c30980d91d1500be27f8495009a01bc0298993005e02bc05b8e070372033472b402f8e4a007c01784ff092a59240c186df20d6014c037846b00a200ccab681390efe1f3402c80e11cfe263cabd81b51c1d03860df93f10a0101660c186e11aba06840958e0f043a55ec73581c51cfd014605c818300b2125423586e11c42133c09c80311baa35740d0812b1c0649cc070877f1c3a1f340e2957b1c5100be4c9805300de007c27f849500a202bc0788e211b8200bc09c40f18e46013439282bb08d61b74019956d0ef61e1c09c8dc705264cb40c180f0827306b490840af803e010427f846b009a393c70c803307720efc29286131be20d0c129405380de007c27f849508d6013402996491336060c7118e51006655b43bf87cd0a02170c0f187991c21014e037801f09fe1254235804d0e4a1b7439182bb0272048c09f8053041a3712029c01f02461c8c02687250576010427f846b0d8e1b7437081491b82014c05787770cca45a20a4c01f02461b74106413d8dba04f209fc723009a1c9415d86dd1c4639446e4813d85262bd209cc051009a060c0978e231ca2372441092ab265904be36f8725081a2664654813880df007c36f872500de36dc206899b133232a40978139a54e404a037c04d1b5a13fc24a871d02725924037850103060a2c2e181e31b4e177c71b81c51b6104e64c984ff092a36d400f8da9009a36b4020846b0e4a1b7439182bb1b420a4c0978183265a1e2492b84532b02184c28e82530eee52ca097cda9009a36b46d082930e461c9415d86dd01e3048c57a40d39b52180c6d940a39622192c58c4095809a02546e28dc1051a370a020c01f008101b6235804d00d6028c03680511c0e04f42108dda81a310c473b40cd809a02e40288e4f084214840388dda815f36840168dc280a3013405c80af1b890106026826c806b) (q (ReplayFast.packedGroup 6 0xfbc10b8213059a01367f18010804f00e41da802722de2fa445b9371114a1a7c16184d9017a2034023c0410d15009e197825500ae0ed43758047004e00c434f82d71d42289c55e88c123a620c40c983dc804f011c197825500ae00e41da896d1b2a2dc458685f305da0b4c16a8027047a013433e94af1ad215341f784450451013602b8b71009302a46b6404785a2015c01c832f04aa011c0058d9502022dc2023c32f05160b4412a805700720ed437580310d3e3a8445d88bd1182205c4088831208e0f740239579056d011e5298a3d166d010643f88730236063c02e833680730cbc0208613076a1bac3878057008e0064a49867d105a2044324861b007e502c0528038808f011c324803e808f0b4402b8645065e09540218aa916e20bb41da86eb008e186c2ab81930f61011e324803f076a19143758fdd229a22ec45e88c105a2200c408883107ba07240e5805700862dc450b91d301fa01dc17c40438ce24c22020c255154900ee142839d072605c40914035862200c6400880322ea20ac9fb8732805f3bec34f935c805b194401f86450dca007464885f3005a08f444194211bfe31ec40c881d1152204446088250e2100b6a058357101e19f405f401d8c8a0074441940b06ae204434f91ec803b37fc7cf881d0d3e2304750400b8e562b3c5b88c430a26002c58686750059002e5f88b7119261cac56786e5003a45340058106803b1cac5678c9316e2310c5f88513003a25b437282d305aa009c0058ea126ba22ec1468382801708f43958acf19262dc46218bf1003a36542f98d0d0cfa52bc0058d691002153422291ca804f0d5c21784d90d1621cc07a401d8dca1c3c055801f05a20b540178031003a009ca05402d97e225b4649802d015600d400fc05f07b6186c00f40358dca1c3c168802f057a00c41ab87b1085e1364019c0bd01bd00c611e861b083a08449ae402f8e1e37fca64881904222044a09841c805b1b946ca85f3005a00bc6ff84ef1f2e206440e881710222304415940b01fa1ccc8fa882507ba0afc09880c709b20652017c2750cd219f49ae899106ad00b6372914d1df63e7c8a784d903f21faa00fc82d1022502a005cb711ad22fc428983ee80071b2c36e86c7003e000c018802d00ee00bc24c93bb001600b400f802f000612649dd804d0e461c7435b807700621b7418c900d0e62097c733869f1c9100be016801f00ee00c400186c90e3a1b743708033020600bca15804127c900be016801f0006013438e87230d7601dc01886df0dba01fc363802d003e00cc08286cb006a14fc017849d00061c8c36485ad1a26199a01ac02f005a007c019849d00ee1b849b784688067007c01680770dba1c7401880330a3a58dc4a54033803e00b4017846b0062000c0268071012637a46ef817f04ca097c6ea91df1bad00be00f802d0006125c9dd80310d8e1b743658077005e002e28e854100e204146f48de12c5a002a017c01f005a01dc001849727760134391871d0d6e126c01886dd06324034398825f00d100b6016802f0006007c36f86c90d8e1b7422a825f0c6900be01f80310dbe00bc72f846f2c9900be01f8031005e121c72e403180060134391871d0d6e000c00f86df0d921b1c36e8e6504be18d40ad402d80060134b19400b8c323532001c01f00160994029800b003e00d4001825f0065000e01a800b003e1b24363966f0076000c018801f00ee01c428e86df0dba00b40ad403b806a002c02686df0d921b1c38e86dd0e461afc01d863902b500ee12f801e806b00c4029801f0932125c01d804d0e3a1c8c35f86dd006a354470c86a31c4900ee026871d0e461afc02986dd1c9a39d43518d50806b1b7c36e8042800700c4029800b003e013436f871d0dba1c8c001825f1caa389c0198499092e1afc7438e770d46180c6cc40339c761b2436386dd1cfa18e40404003803e1c9436e86e1006600d4001810302ea00ec020c1e3129500ee00f87250dc2040cb1a817480071c8c0268725006a0aec019803100a6002c00f86df0d921b740018b152966097c9849421162500d636e8053006627dc36f8035007601046ea80438c06351a020c01f00861b1c38e86dd0dc24dbc2108895020a009402880fb0bbe252a01dc01f1bbe10840828e0d026a37da01ac01f0016097c0188053009a1b7c36486c70e3a1b743919189092e1afc31c807f1a9a178c2108066806700ec018c00b003e00fc02081530062379c23d84871bc200bc6ef40318082002c0238723009a1c94018837106c20ad413a804900a619f4366871d0dba1b845b98bdb039e0bb401980350bbe16445338f631aaa1cdc61540338dba1b7c6a38e270c0600ca023c265003d00c600f920b003e002c02081530092014c39286dd0362011c00180311c0637040c88a908063014c01880470dba1b8410c8b72800701346ea8ddb0526000a023c6dd15e9010602480530016007c02687250dba1b8413290ed008e589c020825f01ae0152024c0530016007c39286dd0dc2055413291ad00f243b402480552c4e06cc3b740558e46013439282bb0dbe1b746ea8ddb1bbe000c3018293161d014e005801f00a6055402a822b0dbe1b8418a8d4880ab002c02a867d18120eb400f805304ca055402686df0e3a1b7437080e5062a4d6c02c80610842379c9cc807c80c3013439287230576) (ReplayFast.packedGroup 6 0xed4322808100fe058c862808523ea16442bd86d5010619f404382750cd21c7caba83b50c8a02148fa859101820b1432593211981021e34f8f9e810b1bac45d88bd1182205c408883127f6411a041c2f3076a1914375873302fa0d5c45d888326790206060804b00e60ed437580810e66006432588bd05ae309402b94c7023e2ad2040c67d0d3e453c2c881770c963094a8380b280ff0054943881710561a7c95240738b620e7c0f184ac809708ac0258057044613ec57b8073105a192c6a4811f16e9012e325822b1a9201fc1d780c104564b8ca63821101024b9c0b190c51a56062c57b82d721e2012c7548b74810308ac40c8817023e20ac9fd81a880ff08ac61640358dca00d203ec2e109ca07149314079a2b640e203bd13d003d01ce16b8179073e0f841ed81c9075a3c3c88a40718b0a007a001c003028901b600193de80d7000c9ba406980064812030c0031e3d01660018f0080a3000ca6a404780064d2201dc6f7067900a601f864f000b001401f802900ae00ec0058bd4807731bc5b6803b073e000c0608f0115d900ee001803b04562b3c0608bd51a922bc461281ed008e20ac21a93fb1e023512023c803102e117c8e5916b0e420a34ad885de8077000c060920515d900a6002803f14a206bc01189f1045600ec4578831114a20344538803039e2f543ee9067025a474a011c22b1a91001601f80050052008c17281fb1a920b944f882e514a2011c17293ca808f0b940fd803b114e200c0238183114a20348ba88170ac603042e181ef17aa0bb48fe806701c644f46124047a166113201dd1e51865008e01192ef0181008e002803b06e200a4091802309ce082c023803f091a11ec243910f221611848d7846309fe02b46c14047824608448f782e517a900ee0608003212100a6172800516d9007e00f8ecf27a6015c9de80290136007a014c051005202246974029805201a40604029807600a40238d331a6207a45e840518052011c00f80c10ea601840348059287a0142034d489003d01860238029003e1d4c02c93ad27ad01462fe8be480930bb41da877080530304023804900522b1c1da82ed003e1d4c4f6871308ca2be2024c003003e1d4c0a28048808f020c00f4043817a067201dd43d003d00a6a50801f80d600a40289487009200ec034806d051601846408be1076a011c6bc8649007e015c5bd8071003e35c41688042808f521c0348051007601b41458049005201840398be1186e0bcc64083b50ce2538c34882af0be609d4104837f008e4cfa039c003009200a4036828b00c201a433895251ae201c60248029290e014401d806d051601840348c810b8a2f82036c0691a5e531c0348029009201845814069800600a4a43867100920304902952500d2190460e8b0480d3000c0248029290e19c4060816f00d24814a928c1d0c822df2034c069290e014401480c10eae19c437282190c82193c062803f0252320a034c00300a200ec0148049018219c40b795250eae2e745ff8b3500b301649d0403b81ca521a018c4af098900a6861948700d2015c02880e50c9619443228c8117c22dec0148d790dd60bb41da85f300622c0c16b93fb020e00644168829047a19f4454881122ea52bc38888251aad00c6a4380e500d2192c5f0805716f60144640865100521bac1da803123a6038c176806d00920a2c1d5802d186e53b401d406d842201a402b822b279e01b4a4386e501ca192c5f08b7b076a01be018939e80db521c03480510c963202034c05127a634cc11592e30422521c034806d0092531c9e7806f05ae039477d8b9d21e60d44060406fa90e531c0728ac680db015c0728b2480d301a4035c22b279d01a6a438049298e015c0c183b500d2257c5bf8b07023e036c41688bd05aa0f749b1931909b2065c3e688ab2a0247bc09a85cb03ad01a61da94870dd6531c02b806901b62aec9fd801925c620ac33e821101d901a6a63805705ae2aec08f88bd0d3e4d8a028c06900da01bc6b88003009201b403483a51e0235ec028811d17c1014602481ef00d201ac0368c3700ae2deca4381fb279e1b941d283b708be203c45388bb0c8a502c07e8711253a03fc6bc823d021601442c8867d1936355a037c06927ba01b6a43804905ca0d6ca1f80c080d70f04a4382e5279601a6112804880cf1bc41db929d01324a1c399836d067501862f6820480bf19f433f80dc80b30ed4400880322ea20ac064931880ab039412a40518dde148c39a404999ca16345434047876e0bcc40c881d1152204446091e5253a20942c890b71aad002e197825518de08ac005403985ae0a6a005c00b065e09546a44027817a011a005c0570072002c01382d100a2014c33e804880a719c402686b680a30cbc12a803900ae002c01382d1170a1164026c7570181009e34d83b5065e0954375914f0032524c41688a9102245bc01382cd28162db2013c4d9076a1bac345888f247e49e442886530ab215340138113002e0bdc98d91c2804f0cdc19d82f52635002e197825500ae00e437580270032524c415882d1052200c454881122de002c3428a35076a1bac17693c723a6502c07e95cb07de07dc098803d018e0132005c32f04aa015c0139493105a22a48b788111056200c41486eb003219f401c83b5155225b40058d9516e214d41769357278e039ca0580fd161a)))) (q (q (ReplayFast.packedGroup 6 0xdc00a401b800a02140c18037003600640258035002a00740e780290182170c01583ab00ca01a416882d9007a09d402a403da9be532440c8817007a204441587dd226e543202ac675269e015476c40699f3e03cc9f38275074e0112015c0270a8a0b5c9f1802a80cb1bc41459291100245d4406926f2982411a015c059042203cc339802a806f030401b802700d200e201bc22b003a015c016803700b21d5c0ef82190072001400c8efb05a219c422c930900c901a603480c0810b015c016406f80ce0022031c2ed0de21ec2015d1f70089001e0378026800b00140338063073e08bc0428f0f245200ac0e28006810b0e7c0dc81b72ad20022031c06300e2007a037c06f000a019a037c00501820e7c19380c1012201bc003800900c605b202fcecf066606fc02f803880f701ec80b408390ca22f2040c057169101fe4d7800b13610196022800b00b100fe032803e80fb153c01f4073888e00fa00fc57f003d01c6258801e80df16c400f406d8b5a007a033c179003d018e28b801e80c3144400f405f80fa0cc2008c05b0021006e17782ed0035001600293c080b300146a34055800a017a025c005034d01160028d4c808300146944039800a4e4a01ac005199900be0028cee805b00145b94029800a2f6a013c00515e900760028d54803700145d34019800a30aa00ac0051aa1002e321803e801315ec00f400782ee007a002c005298e0022002c22b000e3524060800b00120a2c0138007008200146128ad505de03940148bd5115a00b46a24005801201b400a80090756001c002870f01ca4794014815b198205747834015804e001c6a2800b039e22944579175034629ba005c0c10012001c03e82ea800b0024a63800b000e0394002400b8012002c92f80c0801708ac0038009298e3524145802718de03044568d4501ca2f5400582ed076a00d400e80e3184a05c479d40098182039400a822b0032002401b8d5317ba02c47fc85190096073a00cc0e500124b8c108822b002a33c40138af7006e354c5ee811f0b0a1fc4879801f0ce60bf40308a930072073a00ac0090032073c3398061001200640e7811d25c6084428c8037004e006c4009175038e00540e680ff1f9d005600492e300c617b4339906f004e002400c81cf0a320474971821100361c3c40588af038e0bbc031867308364794400926f101a45d42e180150162158c97a938b16661d9c2c68066803300243728037004e006497190f3042203945ec8bc50b1a00bc5208b9905fa011200cc233004e00dc08f83b5103222f49b193190cfa1644aba875f04ea45ac9718211044e00648798c2903e64642004c0270456001c5788d4900aa31bc072802917aa0bb41da80c100b2351416b93fb0c8a453c004882c80b3049402c405580820304003833102e64f2a020c00705d5009e11680c100ae009c5b880410a32073c0728b2300964ef2022d4c721e60d44058404180ae001c5b64027800e030401b81ae80374e7c9458b9880331b94037401583e2081a003c00701ca095400a80c100d211ca003c0e504aa0054003822300e1001e00c80e504aa0054060806905ca08ac2fe80f90c96484c0038d528033039412a8015018201a40ed40178af2007a00ac0b501ca07ac00c80c100aa060c00a80170036086432586410a263dec1878801101a49bc013822b17ee346c62583af22d6548419d92e70b0a47cc903402783d6005432580170bfa484c0038c28803700540c3401995ae039400b822b002a17f432580a315a6001c565401581ca17f400a8028802f030402a839f00b2192c03990c2802b33a406040098dd622a48f28811238e001c1da85c523860cec291801507ba20ac414882f0fde45d475084d9002e04c409b810d23a6002400d81fd0aca143c43c85a68013136416680e926361f5c3ed87df24c21e1c3e8885f10fe09fc2d3868b09b6161c2c285650c961a7444080c30bd20024047822122cd005e26c82cd0a46010200ac8a923ca1bac1da88110676148cae591c30b8a0cbc09a8015003202f415f80271fc6168c00b964f0fae1f6c8d487cd02260114067879d1101005e09a8523002e07fc08988810eda1eaa00ac8a923ca1bac1da8811067604d429191c30b8a0b3426c8015292620a4020c0410b4e21e491f92791fa1010626c82cd0a46159444081fd1d1e192c7f1931b0bd21f7a013c19d0b0e069200ac4d9059a02f402084da800f0ed4375808301022044a90800700fe005494385bf059a207440b88c1105647d495284d9004d001e37580811022548411e88a9076a0bcc19d91e5010617140b18085003e021c2c885230af6042436886d51a4a18d4003867d03120bc2043cf430312001a042c3b510220cec2c385670ad2453c7a18881017a04d40ff81d72436593a040c3b5103222f4040838123ea159c00f4083876a020c00f8085103222f4a9d8380810b020c00f82f30dd62044a9086170c3622042b4801481070bcc1da86eb0ac60204454881123ca548419d86170c36220417880150a3e04d40c4886e81030f5c1da8819105a22f41c095f107ba47d4750816304ea07242c8867d0af655d436a800b21fe41fc334400785e60ed4a90833b000e4a941ee80bd057e04d40eb87cb0f9249e4911931b240e579c00b8ef329d5001e179882b1052205c8ba83ef00ce001a025c0c10096) (q (ReplayFast.packedGroup 6 0x360309000800301b4007805d001a00042f282ed0d0e19fc34486ed076a02e43ee8033016e20ac44e85270072024a007c00105da1a2403683b52386155c031880f1022200c416939f07b6064c007400d80020bb49d08801101a186c8e1806c8003186c00040099d66118c20b866680030044004867d000219fc02f802f00aa013433886b7006200a400686870d1218540108217042600d401b80710073009c060403785da1bb4309851d0076119c40783eb113a00fc284850b033100d602f867123d2044402c402185da0c3c400880d007602540384011801219fc044867d0ce655d413a8117100249bcaf88035004220342f6875f05da106c04b802f00a200440388087008d004630d803a8013002408b82ed1002471c40680492385002600082ed0d0e19fc34486ed0cfa002401b805d0c3e08fc01c87dd0092471c440939f23a6085c029914f00b6149c067951500221eac286920f01de162c8f8405ba29e16442829357151615940374053800219f437686890cfe1a1c00480370092471c9cf821700ba187c11f80390fba0bb444080cf0a0a474c16882d500b63d0c2c885270aca05ec037935700a62aa202dd2930336067a024c6ed0d121a1c000805d0c3e08fc01c87dd076a20b445e83dd07b64c6416a82ed0b8e01248e98801104e149c2b2819c809304b40c981a480730ed4176880f0eea2044401889d118220b49cf91d301964c641ee83db042e0b540cb819910be142428685c70b4d00de1da82ed2386018c21788110392164441683db05a2171c029803d1b0d00261da800105da19fc33e80092386204401b882d18860f6c0268671258900261da82ed0d0e1a24376861f0012206440b91c7102220ac3ee83dd252600e2004c6ed0d121a1c000805d0c3e0124017805b136e57c4004828d229d016e37686890d0e000402e861f00920ed4176867f0cfa02d498c80091886016c0268671258a01e2004c591076a0bb4943904302c620ac44e950f0a0a002202dcc43012a30ba024c2ed061e0124a80945b278e200416a926f104e033c293817b03a606742b69287184900e61da82ed1032207440b91c71102230441591d301964c641ee80a107b500de40788111006205c41680f6800319fc33e8001006e017c0548038806f0224a638036801b0194044806880030bb433f86890dda0ed405d805b0002003404f95cb2a02204410f882d0fa603ac1ed40bb8cfa19fc05e80bb010e0ed417686870d121bb405c91c30fba187c08580330b2202dc415889d0a0a14fa05ec2ed0d0e19fc344867d017a02fa019cf430066453a05ec089076a00bc054898711ee02f205fc3b5005e02fca63898911f602f205fc02f076a25b450b80bd817240e205dc0bb15fa531c6b440bb811202a457d409380e21bb41da80930cfe19f469380a915d502e6408882d016f0f7401983da81270bb49d088010c364e32040c61309f2119c00e80930d9e19f4338866922d202041f440b585da22ec45e88c11006204441883112ab21f72014c267005100c612d8028805f00bc014400f8bca02d410a821b017a02dc10c83b505da1bc405c805d001e572c1ab880f0cfe213c44e82dd1dd61fdc3ff87fd0c06002c426885b0b8e15942c7931d006102e605e80b505da037c08c92450f9a171c45d88bd03ae200c4088adc816f0bb437884d90b3a4d8c45d88bd1006227440891d30fba04b40cd87cb03ad02d62f283b505da1bc4a2d9319085e405c8128f43042a086410d88bb048202f440191d32526066c3fc9328802f005c549404f9166013c1da806c8167354c31f80228123164401ec08d0bbd00a604880c0804b00a4519803c80430094010873d050e19a2058c085011e027604680c0810302341d44007800e0202002c09d000902be3e08004815b001c08a40aba0820012054cf350009029e14f8004814b001c4c040a3aba6001204dcf6f00090266a448004812b4ec40024093a3ce0012048c71b0009023e8e68004811b1d4c002408b8dfe0012043c6fd0009021637d800480e3001c634406d800e073a034c00712610196003893280c3001c1ea405f800e324a02cc0071911015600389c480a3001c4e4404b800e2d22022c007169501060038b46807b001c5a64039800e2b6201bc00715b500d60038c06805b001431f802c805f0dd4002402da9122f5a015c39f00ce0e4a014c00714ae2cba013cf730009006600381cf076a2c8a00bc017000a3ecc59d4017800a41a4003800500ae00740e78019291233a400b80291646265c0c08b6e8033007400c802700531d9c003801d039e4d5c7e74027800e015c37781cf1646265c1da810f039601f403d90670b4a20b441487b7102221948ba814306760cdc0399363007e0bd416680e8802f001c0e7801716e10076a1e80048033163406085870032338a00dc08902c1006600286fd0ea601840368d76802f27d49ab8bd8802b029c5b6401380ce558a002c005000f017c06040058072012c00e8057000a009c0028007003200dc02580030eba00b41d5802f03be005400d83b10b0a004c022802b002e22ec0908028802f0ec4016802b105622ec00b402b8756078c22f40178be60ec433a92a52a1a0b440e480290b5e01b40308091002e01c40284029808256743779052800b077c00a82d7010a001400c8efb042208649718058802b) (ReplayFast.packedGroup 5 0x234013809900220bb405a9245046a3492008c08d00da2f5c51c8f91039204b409d803d038a4002006c00f00da08ac071812b075a013c05283b517b203045e28585001a072403b400d80da009c014809901362f3c5628bd70da60f840008013105245d49764007803208ac003832f002d001e00380c103c64eda003c0c1001e038c04693b7000e3e440f04007800e01d4046800f01c6177c0df913e800f008406080270036001c00c822b001e00b45b28011025622cc087801b065e038c03b800c805b0064010810f0182009c00d8007012201ea010c0c1004e2d9a00dc07d16cd001e0608027003206d4058822b000e2e445bc810f0035001e11580190182009c058802d0256003c01085b90002001c0518030804302c40e480212916001a010c1b50392008451c80708043043c010402d972a2e345bb800100e6043c0418fdc80330074591401780322dd2007c0c100ae003c00b80a3276d005e007816100ae005c007822b0066030431f802c8067010455e8b8b05ae030404d802d011603cc593402d813602640458b91009600c4594401780ae01b4007801d164600b4007801701820264018c03105ae2ae2018c0f316dd00b6007822b16e90086309801b80e6119c80440178036003e007806c802302347c8400f8072004400780c1003a08ac5ec8bcf1f9e1bbc00b80050ce60082014cfcf015600860168bd4802f02945cc84ef252209d4400880322ea20ac399934127a219f45eb960b15890046115800f003a2f72007c06d0022474c401882b10022034176822b004203040468027002e023c00786d3237e40e461683ad28f500863ee83b5063500468e988090ee6200440682ed061a04ac11580c1004e003c08791bf20721f743da8141185a0eb454981c9073e0044283806708da004a008d1d310121dcc087814103a20bb4400880d20720ecc01d86f710c2202c0fe86c510c614bc26a862101d1003e06085c323a6200c415880122ea34ac69389450aae1bc498c9363076a47149a0800f0b46159416681fd01d1003e8e98803105620048ba855726324d8c1da84d9059a0f6c02183dc8013021404740018cfa0024007801d000219fc5ec40098002007433f8bd90002007433e8089009a00bc3098671014e1adc004802900620fac85d872f07d207040db861b0c3201fc7f58133209d000602b8011000219fc33e80450ce200848f480ac80430044000867f008a02240058040802300e40008057005e265c00883b50cfe00845bb80c1021e01f4039807b10ca164441683dd039200f2010c011076a19f402686710d6a020427e40118002015c33f867d16e2003e33891e90181))) (q (ReplayFast.packedGroup 3 0x2240048015086200bc4cb802700360074115802500c244ba004c0c119d20012003c089000b00bc002822b13f20024036800500ae265c006801d000e08444d385451309001e9718006801b001c060800501561d9a003c009000e08ac0028057132e007403680c113f227c44d383b527c6028c4c24009800a27d2003c767000b015c00e8007001a0014060808d001208ac5ee82ed101e200c18782111a9e4b8c0594005801e001c115800d17ba00e469582ed025622cc03691bf207230b41d680c1000a4f34009802b00ce1b6432e801e801b00340088bd9000e01b405a9363000202c46a5401181820034003800f00da) (q (ReplayFast.packedGroup 2 0x9c692400380da00046a78bd7076a350c0068d4b27c62bcc04e8002800b001400080af151900060008009001500060008007005e00344f8806d001e008a000c01d000e2f54002822b003a2f743768001001600747e7822b17ba01b406087e500d607241788b98801f000486b400d81824edc002806b000a) (ReplayFast.packedGroup 1 0x57000e02c40008003005e27ca001c22b000a00046a78d4300da003400e8bd721ae19f400180a915e60864a8080c1021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36893 : (runProg 6 (evenMask 217) (s36893,get4 s36893 0) p36893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R Z7261 u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z4873,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z5514,Z1658,Z1658⟩,⟨(R u52 Z2564 52),Z6282,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,Z7531,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5010 u102 102),Z1054,Z1054⟩,⟨Z1829,Z5626,Z1829,Z1829⟩,⟨Z2831,Z6650,Z2831,Z2831⟩⟩,⟨⟨(R Z488 u106 106),Z4255,(R Z7733 u28 28),(R Z488 u106 106)⟩,⟨(R u121 Z1274 121),Z5284,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5730 u102 102),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z3055 121),Z6873,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4750,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5395,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z5831,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,(R Z7031 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3608,Z7314,(R u65 Z22 65)⟩,⟨(R Z888 u20 20),Z4901,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1713,(R (R Z5543 u42 42) u106 106),Z1713,Z1713⟩,⟨Z2629,Z6374,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3841,(R Z7589 u28 28),(R u7 Z305 7)⟩,⟨Z1105,Z5039,Z1105,Z1105⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5655 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2888,Z6739,Z2888,Z2888⟩⟩,⟨⟨Z529,(R (R Z4383 u42 42) u106 106),(R Z7758 u28 28),Z529⟩,⟨Z1328,Z5315,Z1328,Z1328⟩,⟨Z2194,(R (R Z5754 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u126 Z3203 126),(R Z6897 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z689,Z4799,Z689,Z689⟩,⟨(R u126 Z1539 126),Z5425,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2413,Z5954,Z2413,Z2413⟩,⟨Z3413,Z7068,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7392 u108 108),(R u1 Z45 1)⟩,⟨Z935,(R (R Z4956 u42 42) u106 106),Z935,Z935⟩,⟨Z1768,Z5571,Z1768,Z1768⟩,⟨(R u52 Z2668 52),Z6458,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3886,Z7620,(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5208,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1939 46),Z5674,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4531 u102 102),(R Z7787 u108 108),(R Z569 u28 28)⟩,⟨Z1373,(R (R Z5342 u42 42) u106 106),Z1373,Z1373⟩,⟨(R Z2239 u108 108),(R (R Z5773 u42 42) u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3259 u125 125),Z6937,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4828 u42 42) u106 106),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1580,Z5446,Z1580,Z1580⟩,⟨(R Z2448 u103 103),Z6046,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3446,(R Z7128 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7462,Z141⟩,⟨(R u84 Z1007 84),Z4990,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5600 u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u117 Z2758 117),(R Z6546 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z436,Z4099,(R Z7684 u108 108),Z436⟩,⟨(R u84 Z1219 84),(R (R Z5248 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2032,Z5707,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6848,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4649,Z7841,(R Z598 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5367 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2268 u42 42),Z5796,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R Z4852 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6142,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3517,Z7196,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R Z7274 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4882,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5519,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),(R Z6310 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z269,Z3795,Z7541,Z269⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5014 u42 42) u106 106),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1833,Z5632,Z1833,Z1833⟩,⟨Z2843,Z6686,Z2843,Z2843⟩⟩,⟨⟨(R Z492 u106 106),Z4291,(R Z7738 u28 28),(R Z492 u106 106)⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R Z5736 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4781,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1475,Z5406,Z1475,Z1475⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5842,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3375,Z7039,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,Z7347,(R u65 Z33 65)⟩,⟨Z897,Z4937,Z897,Z897⟩,⟨(R Z1736 u42 42),(R (R Z5548 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,Z6390,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z312 7),Z3860,(R (R Z7593 u28 28) u108 108),(R u7 Z312 7)⟩,⟨Z1112,Z5044,Z1112,Z1112⟩,⟨Z1873,(R Z5660 u102 102),Z1873,Z1873⟩,⟨Z2908,(R Z6754 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z543 u67 67),Z4411,Z7769,(R Z543 u67 67)⟩,⟨Z1338,Z5322,Z1338,Z1338⟩,⟨Z2207,(R (R Z5759 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6911,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4804,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1545 126),Z5431,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2424 u15 15),Z5974,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3422,Z7074,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7405,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z4965,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1776,Z5580,Z1776,Z1776⟩,⟨(R u52 Z2674 52),(R Z6494 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3999,(R Z7639 u108 108),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5681,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z6817,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z575,(R (R Z4559 u42 42) u106 106),(R Z7799 u108 108),Z575⟩,⟨Z1387,Z5347,Z1387,Z1387⟩,⟨Z2248,(R (R Z5778 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u126 Z3291 126),(R Z6942 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z758,Z4835,Z758,Z758⟩,⟨Z1586,(R Z5459 u102 102),Z1586,Z1586⟩,⟨Z2459,Z6078,Z2459,Z2459⟩,⟨Z3470,Z7139,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z163,Z3724,(R Z7470 u108 108),Z163⟩,⟨(R u84 Z1017 84),Z4995,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5608 u42 42) u106 106),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6570,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z452,Z4195,(R (R Z7693 u28 28) u108 108),Z452⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5260 u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2038,(R (R (R Z5711 u42 42) u102 102) u106 106),Z2038,Z2038⟩,⟨(R u57 Z3021 57),(R Z6852 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4667,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1432,(R (R Z5374 u42 42) u106 106),Z1432,Z1432⟩,⟨(R u46 Z2302 46),Z5804,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3322,(R (R Z6997 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z794 79),(R Z4858 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1640,Z5487,Z1640,Z1640⟩,⟨(R Z2530 u53 53),Z6166,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7282,(R u1 Z12 1)⟩,⟨Z864,Z4887,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5525,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z6326,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z290,Z3823,(R Z7553 u108 108),Z290⟩,⟨Z1082,(R (R Z5019 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u52 Z1837 52),Z5638,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u117 Z2852 117),Z6716,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4331 u42 42) u106 106),(R (R Z7744 u28 28) u108 108),(R Z514 u15 15)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5302,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5741 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,Z4786,Z663,Z663⟩,⟨(R Z1496 u125 125),Z5411,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z5851,Z2401,Z2401⟩,⟨Z3382,(R Z7049 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7366 u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),Z4943,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5556,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2659,(R Z6410 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),Z3866,Z7598,(R u7 Z336 7)⟩,⟨Z1119,Z5054,Z1119,Z1119⟩,⟨(R u117 Z1914 117),(R (R Z5664 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2920,Z6764,Z2920,Z2920⟩⟩,⟨⟨Z550,Z4445,Z7776,Z550⟩,⟨Z1355,Z5328,Z1355,Z1355⟩,⟨Z2215,(R (R Z5763 u42 42) u106 106),Z2215,Z2215⟩,⟨(R (R Z3232 u61 61) u64 64),Z6920,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u110 110),Z4808,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1557,Z5436,Z1557,Z1557⟩,⟨(R u79 Z2431 79),Z5994,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3428,Z7081,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,Z7417,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4972,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,(R (R Z5588 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u52 Z2683 52),Z6510,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4039,(R Z7656 u108 108),(R u65 Z415 65)⟩,⟨Z1182,Z5222,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5693,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6835 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z584,(R (R Z4577 u42 42) u106 106),(R Z7819 u108 108),Z584⟩,⟨Z1391,(R (R Z5353 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2252,(R (R Z5786 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u126 Z3301 126),(R Z6961 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z775,Z4840,Z775,Z775⟩,⟨(R u79 Z1595 79),(R (R Z5465 u42 42) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2472,Z6102,Z2472,Z2472⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3735,(R Z7491 u28 28),(R u84 Z181 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5000,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1821 52),(R (R Z5612 u42 42) u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6590,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z467,(R (R Z4215 u42 42) u106 106),Z7706,Z467⟩,⟨(R u57 Z1245 57),(R (R Z5271 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2047,(R (R (R Z5716 u42 42) u102 102) u106 106),Z2047,Z2047⟩,⟨(R u57 Z3031 57),Z6863,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 Z628 79),Z4691,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u84 Z1437 84),(R (R Z5379 u42 42) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),Z5817,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,(R Z7005 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z803,(R (R Z4862 u42 42) u106 106),Z803,Z803⟩,⟨Z1646,Z5496,Z1646,Z1646⟩,⟨(R u121 Z2542 121),Z6190,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7232,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z7299,(R u1 Z16 1)⟩,⟨Z882,Z4892,Z882,Z882⟩,⟨(R u65 Z1703 65),Z5531,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2619 52),Z6358,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3830,Z7572,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5028,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1851,Z5646,Z1851,Z1851⟩,⟨(R (R Z2876 u87 87) u103 103),Z6728,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R Z519 u15 15),Z4359,(R Z7753 u28 28),(R Z519 u15 15)⟩,⟨Z1320,Z5311,Z1320,Z1320⟩,⟨(R u121 Z2128 121),(R Z5750 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6893,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z679,Z4790,Z679,Z679⟩,⟨(R u126 Z1530 126),(R (R Z5421 u42 42) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2406,Z5860,Z2406,Z2406⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7383,(R u1 Z41 1)⟩,⟨Z910,Z4951,Z910,Z910⟩,⟨(R (R Z1763 u102 102) u106 106),Z5564,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2663 u116 116),Z6426,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3881,Z7612,(R u7 Z340 7)⟩,⟨Z1127,(R (R Z5198 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u46 Z1929 46),(R (R Z5669 u42 42) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2927 u116 116),Z6787,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z557,(R (R (R Z4515 u42 42) u102 102) u106 106),Z7782,Z557⟩,⟨(R Z1363 u28 28),Z5337,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,(R (R Z5768 u42 42) u106 106),Z2233,Z2233⟩,⟨Z3246,Z6926,Z3246,Z3246⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4819,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1574 u15 15),Z5441,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2439,Z6010,Z2439,Z2439⟩,⟨Z3437,Z7101,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3692,(R Z7447 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4981 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1793,Z5593,Z1793,Z1793⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6530,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4075,(R Z7674 u108 108),(R u65 Z424 65)⟩,⟨Z1202,Z5241,Z1202,Z1202⟩,⟨(R u7 Z1997 7),Z5699,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6842 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4591,(R Z7833 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1422 84),Z5358,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2262,Z5791,Z2262,Z2262⟩,⟨(R u126 Z3305 126),Z6970,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z781 u15 15),Z4847,(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1614,(R (R Z5470 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2500,Z6122,Z2500,Z2500⟩,⟨Z3501,(R Z7167 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3753,Z7516,(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1046 u53 53),(R Z5005 u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1825,Z5618,Z1825,Z1825⟩,⟨(R u126 Z2813 126),Z6626,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z478,Z4231,(R Z7719 u108 108),Z478⟩,⟨(R u121 Z1265 121),Z5277,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2073,(R Z5723 u102 102),Z2073,Z2073⟩,⟨(R u121 Z3045 121),Z6868,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z635,Z4739,Z635,Z635⟩,⟨Z1447,Z5389,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z5823,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3351,Z7021,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4867 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,Z5508,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6206,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R Z7251 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7266,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4874,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5515,Z1659,Z1659⟩,⟨(R u52 Z2576 52),Z6294,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z247,Z3767,Z7533,Z247⟩,⟨(R u117 Z1056 117),(R Z5011 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u52 Z1830 52),Z5627,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2833,Z6654,Z2833,Z2833⟩⟩,⟨⟨(R Z489 u106 106),Z4259,(R Z7734 u28 28),(R Z489 u106 106)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5732 u102 102),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z3056 121),(R Z6874 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z652,Z4768,Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z5396,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5836,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3359,(R Z7033 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3610,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z4902,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,(R (R Z5544 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2632,Z6378,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3854,(R Z7590 u28 28),(R u7 Z306 7)⟩,⟨Z1107,Z5040,Z1107,Z1107⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5656 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u52 Z2897 52),Z6742,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u79 Z531 79),Z4393,(R (R Z7759 u28 28) u108 108),(R u79 Z531 79)⟩,⟨Z1331,(R (R Z5317 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2196,(R (R Z5755 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z690,Z4800,Z690,Z690⟩,⟨(R u126 Z1541 126),Z5426,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z5958,Z2415,Z2415⟩,⟨Z3415,Z7069,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R Z7394 u108 108),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z4957,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5574,Z1770,Z1770⟩,⟨(R u52 Z2669 52),Z6470,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z360,Z3983,Z7622,Z360⟩,⟨(R u7 Z1139 7),Z5209,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1942 46),Z5678,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2947 57),Z6812,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4551 u102 102),(R Z7791 u108 108),(R Z571 u28 28)⟩,⟨Z1375,Z5343,Z1375,Z1375⟩,⟨(R Z2240 u108 108),(R (R Z5774 u42 42) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3260 u125 125),Z6938,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4831,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1582 79),Z5453,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2454,Z6054,Z2454,Z2454⟩,⟨Z3447,(R Z7131 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z152,Z3718,(R Z7464 u108 108),Z152⟩,⟨(R u84 Z1008 84),(R Z4991 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5601 u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u117 Z2761 117),(R Z6550 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z440,Z4111,(R Z7688 u28 28),Z440⟩,⟨(R u84 Z1221 84),Z5250,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2033,(R (R (R Z5708 u42 42) u102 102) u106 106),Z2033,Z2033⟩,⟨Z3018,Z6849,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4651,(R Z7845 u108 108),Z599⟩,⟨(R u84 Z1429 84),(R Z5368 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z5797,Z2295,Z2295⟩,⟨Z3319,(R Z6988 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z788 79),(R Z4854 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1634,Z5483,Z1634,Z1634⟩,⟨(R (R Z2506 u108 108) u110 110),Z6146,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3519,(R Z7198 u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7278,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4883,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5520,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z6314,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z270,Z3799,Z7545,Z270⟩,⟨Z1076,(R (R Z5015 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u52 Z1834 52),Z5633,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2848 u53 53),(R Z6698 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z493,Z4303,(R Z7741 u28 28),Z493⟩,⟨Z1282,Z5292,Z1282,Z1282⟩,⟨(R u57 Z2099 57),(R Z5737 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),Z6886,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4782,Z657,Z657⟩,⟨Z1478,Z5407,Z1478,Z1478⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5844,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3376,(R Z7043 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3615,(R Z7356 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z899,Z4940,Z899,Z899⟩,⟨(R Z1738 u42 42),(R (R Z5549 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2656,Z6398,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R Z7594 u28 28),(R u7 Z316 7)⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨Z1893,(R Z5661 u102 102),Z1893,Z1893⟩,⟨Z2912,Z6757,Z2912,Z2912⟩⟩,⟨⟨Z546,Z4419,Z7770,Z546⟩,⟨Z1339,Z5324,Z1339,Z1339⟩,⟨Z2210,(R (R Z5760 u42 42) u106 106),Z2210,Z2210⟩,⟨Z3211,(R Z6913 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z701 u110 110),Z4805,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5432 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u15 15),Z5978,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3424,Z7075,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7407 u108 108),(R u65 Z66 65)⟩,⟨Z943,Z4967,Z943,Z943⟩,⟨Z1777,Z5585,Z1777,Z1777⟩,⟨(R u52 Z2677 52),Z6498,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4011 u42 42) u106 106),(R Z7646 u28 28),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),Z5219,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5682,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6823,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z578,(R (R Z4563 u42 42) u106 106),(R Z7808 u108 108),Z578⟩,⟨Z1388,Z5349,Z1388,Z1388⟩,⟨Z2249,(R (R Z5780 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u126 Z3292 126),Z6953,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z770,Z4837,Z770,Z770⟩,⟨(R u79 Z1589 79),(R Z5461 u102 102),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2461,Z6082,Z2461,Z2461⟩,⟨Z3471,(R Z7141 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3725,Z7474,(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4996,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,(R (R Z5609 u42 42) u106 106),Z1818,Z1818⟩,⟨(R (R u117 Z2769 117) u125 125),Z6574,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z454,Z4199,(R Z7696 u28 28),Z454⟩,⟨Z1235,(R (R Z5268 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2041,(R (R (R Z5712 u42 42) u102 102) u106 106),Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z6856,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4671,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1433,(R (R Z5375 u42 42) u106 106),Z1433,Z1433⟩,⟨(R u46 Z2304 46),Z5810,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3323,Z7001,Z3323,Z3323⟩⟩,⟨⟨Z796,(R (R Z4859 u42 42) u106 106),Z796,Z796⟩,⟨Z1641,Z5488,Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6174,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z7220,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R Z7289 u108 108),(R u1 Z13 1)⟩,⟨Z869,Z4888,Z869,Z869⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6334 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3824,Z7554,(R (R Z294 u69 69) u72 72)⟩,⟨Z1088,(R (R Z5020 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u52 Z1838 52),Z5640,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u117 Z2853 117),Z6724,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4341,(R Z7748 u28 28),(R Z515 u15 15)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z5744 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6890,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u46 Z665 46),Z4787,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1497 u125 125),Z5415,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z5852,Z2402,Z2402⟩,⟨Z3384,Z7055,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7371,(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z4945,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5558,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2660 u116 116),Z6414,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3868,Z7599,(R u7 Z337 7)⟩,⟨Z1121,Z5056,Z1121,Z1121⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5665 u42 42) u106 106),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z2924,Z6773,Z2924,Z2924⟩⟩,⟨⟨Z551,Z4457,Z7777,Z551⟩,⟨Z1358,(R (R Z5330 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2226,(R (R Z5765 u42 42) u106 106),Z2226,Z2226⟩,⟨(R (R Z3233 u61 61) u64 64),Z6923,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4812,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1558,Z5437,Z1558,Z1558⟩,⟨Z2433,Z5998,Z2433,Z2433⟩,⟨Z3430,Z7089,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7428,(R u65 Z70 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z4973,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1788,Z5589,Z1788,Z1788⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6514,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4047,Z7661,(R u65 Z418 65)⟩,⟨Z1184,Z5232,Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z5695,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z6839 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z586,(R (R Z4579 u42 42) u106 106),(R Z7823 u108 108),Z586⟩,⟨Z1392,Z5355,Z1392,Z1392⟩,⟨Z2259,(R (R Z5787 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z6964,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z777,Z4841,Z777,Z777⟩,⟨(R u79 Z1598 79),(R (R Z5466 u42 42) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2488,Z6110,Z2488,Z2488⟩,⟨Z3491,(R Z7159 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z182,Z3747,Z7495,Z182⟩,⟨(R (R u84 Z1022 84) u116 116),Z5001,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R (R Z5614 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6602,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z469,Z4223,Z7712,Z469⟩,⟨(R u57 Z1248 57),(R (R Z5272 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5718 u102 102),Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z6864,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 Z629 79),Z4727,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u84 Z1438 84),(R (R Z5380 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z5818,Z2332,Z2332⟩,⟨Z3337,Z7010,Z3337,Z3337⟩⟩,⟨⟨(R Z810 u72 72),(R (R Z4863 u42 42) u106 106),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1649,Z5498,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6194 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7242,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z7300,(R u1 Z17 1)⟩,⟨Z884,Z4893,Z884,Z884⟩,⟨(R u65 Z1704 65),(R (R (R Z5532 u42 42) u102 102) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2620 52),(R Z6362 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3833,(R Z7578 u28 28),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5030,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1857,Z5650,Z1857,Z1857⟩,⟨Z2878,Z6731,Z2878,Z2878⟩⟩,⟨⟨Z522,Z4367,(R Z7754 u28 28),Z522⟩,⟨Z1322,Z5312,Z1322,Z1322⟩,⟨(R Z2131 u106 106),(R Z5751 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6894,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z680,Z4794,Z680,Z680⟩,⟨(R u126 Z1533 126),Z5422,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z5861,Z2407,Z2407⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z7384 u108 108),(R u1 Z42 1)⟩,⟨Z915,Z4952,Z915,Z915⟩,⟨(R (R Z1764 u102 102) u106 106),Z5566,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2664 u116 116),(R Z6434 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3882,Z7615,(R u7 Z341 7)⟩,⟨Z1128,Z5200,Z1128,Z1128⟩,⟨Z1931,(R (R Z5670 u42 42) u106 106),Z1931,Z1931⟩,⟨Z2928,(R Z6789 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z559,(R Z4519 u102 102),(R Z7783 u108 108),Z559⟩,⟨(R Z1364 u28 28),Z5339,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u108 108),(R (R Z5769 u42 42) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3256,(R Z6928 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4823,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1577 u15 15),Z5442,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u79 Z2440 79),(R Z6014 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3441,Z7112,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R (R Z7449 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4984,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,Z5597,Z1794,Z1794⟩,⟨(R u117 Z2749 117),(R Z6534 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4079 u102 102),Z7675,(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z5244,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1998,Z5700,Z1998,Z1998⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6843 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z595 u108 108),Z4599,Z7834,(R Z595 u108 108)⟩,⟨(R u84 Z1425 84),Z5362,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2264 u42 42),Z5793,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3306 126),Z6975,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z782 u15 15),Z4848,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5471 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6126,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3503,(R Z7169 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R Z7518 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5006 u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u52 Z1826 52),Z5619,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2816 126),Z6634,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z480,Z4241,Z7720,Z480⟩,⟨(R u121 Z1268 121),Z5279,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5724 u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 Z3046 121),Z6869,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4741 u42 42) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1461,Z5391,Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z5825,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4868,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,Z5509,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6218 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,(R (R Z7253 u28 28) u108 108),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7268 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4877,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5516,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6298,Z2596,Z2596⟩⟩,⟨⟨Z267,Z3774,(R Z7535 u108 108),Z267⟩,⟨(R u117 Z1058 117),(R (R Z5012 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨Z2834,(R Z6658 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R Z490 u106 106),Z4267,(R Z7735 u28 28),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z5733 u102 102),Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R Z6878 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z653,(R (R Z4774 u42 42) u106 106),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),Z5403,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5837,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3372,Z7037,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,Z7326,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4903,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1734 u42 42),(R (R Z5545 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2651,Z6382,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨Z1108,Z5041,Z1108,Z1108⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5657 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6744 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4395,(R Z7762 u28 28),Z535⟩,⟨Z1336,Z5319,Z1336,Z1336⟩,⟨Z2198,(R (R Z5756 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u126 Z3206 126),Z6900,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z692,Z4801,Z692,Z692⟩,⟨(R u126 Z1542 126),Z5428,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z5962,Z2418,Z2418⟩,⟨Z3417,(R Z7072 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7403,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4961,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z5575,Z1771,Z1771⟩,⟨(R u52 Z2671 52),(R Z6478 u108 108),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z387,Z3991,Z7631,Z387⟩,⟨(R u7 Z1141 7),(R (R Z5212 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1947 u54 54),Z5679,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6814 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4553 u42 42) u106 106),(R Z7793 u108 108),(R Z572 u28 28)⟩,⟨Z1376,Z5345,Z1376,Z1376⟩,⟨Z2241,(R (R Z5776 u42 42) u106 106),Z2241,Z2241⟩,⟨(R Z3261 u125 125),Z6939,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4832,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1583,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1583,Z1583⟩,⟨(R u46 Z2455 46),Z6058,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3454,(R (R Z7133 u28 28) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3719,Z7465,Z159⟩,⟨(R u84 Z1010 84),(R (R Z4992 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1815 u67 67),(R Z5603 u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u117 Z2764 117),(R (R Z6554 u28 28) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z443,Z4119,(R Z7691 u28 28),Z443⟩,⟨Z1223,Z5257,Z1223,Z1223⟩,⟨Z2035,(R (R (R Z5709 u42 42) u102 102) u106 106),Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z6850,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,Z4663,Z609,Z609⟩,⟨Z1430,(R Z5372 u102 102),Z1430,Z1430⟩,⟨(R u46 Z2296 46),Z5799,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3320,(R Z6992 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z790 79),(R Z4856 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1637,Z5485,Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6150,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7209,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R Z7279 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),Z4884,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5521 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6318,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z271,Z3800,Z7546,Z271⟩,⟨Z1077,(R (R Z5016 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u52 Z1835 52),Z5636,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2849 u53 53),Z6713,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z496,Z4311,(R Z7742 u28 28),Z496⟩,⟨Z1288,Z5300,Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5738 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3069,Z6887,Z3069,Z3069⟩⟩,⟨⟨(R u46 Z659 46),Z4783,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1481,Z5409,Z1481,Z1481⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5846,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3378,Z7044,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R (R Z7358 u28 28) u108 108),Z35⟩,⟨(R u84 Z901 84),(R Z4941 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,(R (R Z5550 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2657,Z6402,Z2657,Z2657⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3863,(R Z7596 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨Z1116,Z5046,Z1116,Z1116⟩,⟨(R Z1894 u53 53),(R Z5662 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2913,Z6758,Z2913,Z2913⟩⟩,⟨⟨Z547,(R Z4427 u102 102),Z7771,Z547⟩,⟨Z1340,Z5326,Z1340,Z1340⟩,⟨Z2212,(R (R Z5761 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3230,Z6914,Z3230,Z3230⟩⟩,⟨⟨(R Z702 u110 110),Z4806,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1553,(R (R Z5433 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2428,Z5986,Z2428,Z2428⟩,⟨Z3425,Z7076,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R Z7413 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R Z4968 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1779,Z5586,Z1779,Z1779⟩,⟨(R u52 Z2678 52),Z6502,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4023,Z7652,(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5686,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z6832,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z580,(R (R Z4567 u42 42) u106 106),(R Z7812 u108 108),Z580⟩,⟨Z1389,Z5351,Z1389,Z1389⟩,⟨Z2250,(R (R Z5781 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u126 Z3293 126),(R Z6955 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z771,(R Z4838 u102 102),Z771,Z771⟩,⟨(R u79 Z1591 79),(R Z5463 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2463,(R Z6086 u108 108),Z2463,Z2463⟩,⟨Z3472,Z7146,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3729,(R Z7475 u108 108),(R Z165 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4997,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R (R Z5610 u42 42) u106 106),Z1819,Z1819⟩,⟨(R (R u117 Z2770 117) u125 125),Z6578,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z461,Z4207,Z7699,Z461⟩,⟨(R u57 Z1239 57),(R (R Z5269 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,(R (R (R Z5714 u42 42) u102 102) u106 106),Z2042,Z2042⟩,⟨(R u57 Z3029 57),Z6858,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z625 u15 15),Z4681,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u84 Z1434 84),(R (R Z5376 u42 42) u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2308,Z5815,Z2308,Z2308⟩,⟨Z3325,Z7002,Z3325,Z3325⟩⟩,⟨⟨Z797,(R (R Z4860 u42 42) u106 106),Z797,Z797⟩,⟨Z1643,Z5492,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6182,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,Z7221,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7293,(R u1 Z14 1)⟩,⟨Z873,Z4889,Z873,Z873⟩,⟨(R u65 Z1700 65),Z5529,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2614 52),Z6338,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3825,(R Z7557 u108 108),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5023,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1845,Z5641,Z1845,Z1845⟩,⟨Z2856,Z6725,Z2856,Z2856⟩⟩,⟨⟨Z517,Z4343,(R Z7749 u28 28),Z517⟩,⟨Z1317,Z5306,Z1317,Z1317⟩,⟨(R u121 Z2125 121),(R Z5745 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3119 u116 116),(R Z6891 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4788 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1498 u125 125),Z5416,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2403,Z5854,Z2403,Z2403⟩,⟨Z3385,Z7059,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7377,(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z4946,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u102 102),Z5559,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2661 u116 116),Z6418,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R Z7601 u108 108),(R u7 Z338 7)⟩,⟨Z1124,Z5194,Z1124,Z1124⟩,⟨Z1925,(R (R Z5666 u42 42) u106 106),Z1925,Z1925⟩,⟨(R Z2925 u116 116),(R Z6775 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z553,(R (R Z4473 u42 42) u106 106),(R Z7778 u108 108),Z553⟩,⟨Z1361,Z5332,Z1361,Z1361⟩,⟨Z2230,(R (R Z5766 u42 42) u106 106),Z2230,Z2230⟩,⟨(R (R Z3234 u61 61) u64 64),Z6924,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4815 u102 102),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1560,Z5438,Z1560,Z1560⟩,⟨(R u79 Z2434 79),Z6002,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3433,(R Z7091 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7438,(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4979,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1789,Z5590,Z1789,Z1789⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6518 u108 108),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4067,Z7667,(R u65 Z421 65)⟩,⟨Z1196,Z5234,Z1196,Z1196⟩,⟨(R u7 Z1995 7),Z5696,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z6840 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z589,(R (R Z4583 u42 42) u106 106),(R Z7827 u108 108),Z589⟩,⟨Z1393,Z5356,Z1393,Z1393⟩,⟨Z2260,(R (R Z5788 u42 42) u106 106),Z2260,Z2260⟩,⟨(R u126 Z3303 126),Z6965,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z779 u15 15),Z4842,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R Z1601 u87 87),(R (R Z5467 u42 42) u106 106),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2489,Z6114,Z2489,Z2489⟩,⟨Z3498,Z7160,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3750,Z7506,(R u84 Z183 84)⟩,⟨Z1023,(R (R (R Z5002 u42 42) u102 102) u106 106),Z1023,Z1023⟩,⟨Z1823,(R (R Z5615 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6610,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z472,Z4227,(R Z7714 u108 108),Z472⟩,⟨(R u57 Z1250 57),(R (R Z5275 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2053,(R Z5719 u102 102),Z2053,Z2053⟩,⟨(R u57 Z3033 57),(R Z6865 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,Z4735,Z631,Z631⟩,⟨(R u84 Z1440 84),(R (R Z5381 u42 42) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,Z5820,Z2336,Z2336⟩,⟨Z3339,Z7016,Z3339,Z3339⟩⟩,⟨⟨Z811,(R (R Z4865 u42 42) u106 106),Z811,Z811⟩,⟨Z1650,Z5502,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6198,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z7244 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7301,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z4895,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,(R Z5535 u102 102),Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6366,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3835,Z7582,(R u7 Z302 7)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R (R Z1865 u108 108) u116 116),Z5652,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u52 Z2884 52),Z6733,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u79 Z525 79),Z4375,(R (R Z7755 u28 28) u108 108),(R u79 Z525 79)⟩,⟨Z1325,Z5313,Z1325,Z1325⟩,⟨Z2189,(R Z5752 u102 102),Z2189,Z2189⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z683,Z4796,Z683,Z683⟩,⟨(R u126 Z1535 126),Z5423,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2409,Z5866,Z2409,Z2409⟩,⟨Z3397,(R Z7064 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7385,(R u1 Z43 1)⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨Z1765,Z5569,Z1765,Z1765⟩,⟨Z2665,Z6446,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z3883,Z7618,(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5202,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1933 46),(R (R Z5671 u42 42) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2929 u116 116),Z6800,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z561,(R Z4523 u102 102),Z7784,Z561⟩,⟨(R Z1365 u28 28),Z5340,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2237 u108 108),(R (R Z5771 u42 42) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3257,Z6931,Z3257,Z3257⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4825,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1578 u15 15),(R Z5443 u102 102),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u79 Z2443 79),Z6018,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3443,Z7119,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3699,Z7455,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4985,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1799,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1799,Z1799⟩,⟨(R u117 Z2755 117),(R Z6538 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4083 u42 42) u106 106),Z7677,(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),Z5246,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,Z5705,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4627,(R Z7837 u108 108),(R Z596 u108 108)⟩,⟨Z1426,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1426,Z1426⟩,⟨(R Z2266 u42 42),Z5794,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3315,Z6976,Z3315,Z3315⟩⟩,⟨⟨(R Z783 u15 15),(R (R (R Z4849 u42 42) u102 102) u106 106),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5472 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6130 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R Z7522 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1048 u53 53),(R Z5007 u102 102),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1827,Z5624,Z1827,Z1827⟩,⟨Z2825,(R Z6638 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z483,Z4243,(R Z7723 u108 108),Z483⟩,⟨(R u121 Z1270 121),Z5282,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5726 u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z3047 121),(R Z6870 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4745,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1464,Z5392,Z1464,Z1464⟩,⟨(R (R Z2345 u110 110) u125 125),Z5826,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3353,(R Z7023 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),Z4869,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1656,(R (R Z5511 u42 42) u106 106),Z1656,Z1656⟩,⟨Z2560,Z6258,Z2560,Z2560⟩,⟨Z3550,(R Z7254 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,Z7272,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4881,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5518,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6306,Z2605,Z2605⟩⟩,⟨⟨Z268,Z3793,Z7540,Z268⟩,⟨(R u117 Z1067 117),(R (R Z5013 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u52 Z1832 52),Z5631,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2842,(R Z6674 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4275 u42 42) u106 106),(R (R Z7737 u28 28) u108 108),(R Z491 u106 106)⟩,⟨(R u121 Z1279 121),Z5289,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5735 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6884,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,Z4778,Z654,Z654⟩,⟨(R Z1473 u61 61),Z5405,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5840,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3373,Z7038,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7337,(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4931,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1735,(R (R Z5546 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2652,(R Z6386 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨Z1110,Z5042,Z1110,Z1110⟩,⟨Z1871,(R Z5658 u102 102),Z1871,Z1871⟩,⟨Z2907,Z6749,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z538 79),Z4399,(R (R Z7763 u28 28) u108 108),(R u79 Z538 79)⟩,⟨Z1337,Z5321,Z1337,Z1337⟩,⟨Z2202,(R (R Z5758 u42 42) u106 106),Z2202,Z2202⟩,⟨(R u126 Z3208 126),Z6910,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,(R (R Z4803 u42 42) u106 106),Z695,Z695⟩,⟨(R u126 Z1544 126),Z5429,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2423 u15 15),Z5970,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3420,Z7073,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7404,(R u65 Z64 65)⟩,⟨(R Z941 u20 20),Z4964,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z5576,Z1773,Z1773⟩,⟨(R u52 Z2672 52),Z6482,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3995,Z7637,(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5680,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6815,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z574,(R (R Z4555 u42 42) u106 106),Z7798,Z574⟩,⟨Z1377,Z5346,Z1377,Z1377⟩,⟨Z2247,(R (R Z5777 u42 42) u106 106),Z2247,Z2247⟩,⟨(R Z3263 u125 125),Z6940,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u79 Z754 79),Z4833,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u79 Z1585 79),(R Z5455 u102 102),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u46 Z2458 46),Z6074,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3469,Z7137,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,Z7468,(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),Z4994,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5607 u102 102),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6566 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z446,Z4191,(R Z7692 u28 28),Z446⟩,⟨(R u84 Z1226 84),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2036,(R (R (R Z5710 u42 42) u102 102) u106 106),Z2036,Z2036⟩,⟨(R u57 Z3020 57),Z6851,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4665,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u84 Z1431 84),(R (R Z5373 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2299 46),Z5800,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3321,(R Z6995 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z791 79),(R Z4857 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1639,Z5486,Z1639,Z1639⟩,⟨(R u57 Z2515 57),(R Z6154 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R Z7211 u108 108),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,Z7280,(R u1 Z11 1)⟩,⟨Z859,Z4886,Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5522 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6322,Z2611,Z2611⟩⟩,⟨⟨Z272,Z3821,Z7552,Z272⟩,⟨Z1079,(R (R Z5018 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1836,Z5637,Z1836,Z1836⟩,⟨Z2850,Z6715,Z2850,Z2850⟩⟩,⟨⟨Z503,Z4315,(R Z7743 u28 28),Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2105 u42 42),(R Z5740 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨(R u46 Z661 46),Z4784,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1495 u125 125),Z5410,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5850,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3380,Z7047,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,Z7364,(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R Z4942 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z5553,Z1754,Z1754⟩,⟨Z2658,Z6406,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z3864,Z7597,(R u7 Z335 7)⟩,⟨Z1118,Z5050,Z1118,Z1118⟩,⟨(R Z1897 u53 53),(R (R Z5663 u42 42) u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2914,(R Z6760 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z548,(R (R Z4431 u42 42) u106 106),(R Z7772 u108 108),Z548⟩,⟨Z1341,Z5327,Z1341,Z1341⟩,⟨Z2213,(R (R Z5762 u42 42) u106 106),Z2213,Z2213⟩,⟨Z3231,Z6919,Z3231,Z3231⟩⟩,⟨⟨(R Z703 u110 110),Z4807,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨Z2430,(R Z5990 u28 28),Z2430,Z2430⟩,⟨Z3427,(R Z7078 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7416,(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R (R Z4969 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1782,(R Z5587 u102 102),Z1782,Z1782⟩,⟨(R u52 Z2680 52),Z6506,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z402 1),Z4027,Z7654,(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z5221,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6833,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z583,(R (R Z4571 u42 42) u106 106),Z7818,Z583⟩,⟨Z1390,(R Z5352 u102 102),Z1390,Z1390⟩,⟨Z2251,(R (R Z5782 u42 42) u106 106),Z2251,Z2251⟩,⟨(R u126 Z3294 126),Z6959,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z774,(R (R Z4839 u42 42) u106 106),Z774,Z774⟩,⟨Z1592,(R (R Z5464 u42 42) u106 106),Z1592,Z1592⟩,⟨(R u46 Z2467 46),Z6090,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3475,Z7152,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3732,Z7476,(R Z166 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4999,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1820,(R (R Z5611 u42 42) u106 106),Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6586 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4211 u102 102),(R Z7701 u108 108),(R Z462 u42 42)⟩,⟨(R u57 Z1242 57),(R (R Z5270 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R (R (R Z5715 u42 42) u102 102) u106 106),Z2044,Z2044⟩,⟨(R u57 Z3030 57),(R Z6859 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 Z626 79),Z4683,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u84 Z1435 84),(R (R Z5377 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z5816,Z2310,Z2310⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩,⟨⟨Z800,(R (R Z4861 u42 42) u106 106),Z800,Z800⟩,⟨Z1644,Z5493,Z1644,Z1644⟩,⟨(R u121 Z2541 121),Z6186,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z7223 u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7298,(R u1 Z15 1)⟩,⟨Z881,Z4891,Z881,Z881⟩,⟨(R u65 Z1701 65),Z5530,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2617 52),Z6354,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3826,(R Z7568 u28 28),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5027,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1848,Z5642,Z1848,Z1848⟩,⟨(R u117 Z2862 117),(R Z6727 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4347,(R (R Z7750 u28 28) u108 108),(R Z518 u15 15)⟩,⟨Z1319,Z5310,Z1319,Z1319⟩,⟨(R u121 Z2126 121),(R Z5746 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u108 108),Z6892,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4789 u42 42) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1499 u125 125),Z5419,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,Z5855,Z2404,Z2404⟩,⟨Z3386,Z7060,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7379 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z4950,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u106 106),Z5560,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2662 u116 116),Z6422,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3880,(R Z7608 u108 108),(R u7 Z339 7)⟩,⟨Z1126,Z5196,Z1126,Z1126⟩,⟨Z1928,(R (R Z5667 u42 42) u106 106),Z1928,Z1928⟩,⟨(R Z2926 u116 116),(R Z6783 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z555,Z4491,Z7779,Z555⟩,⟨(R Z1362 u28 28),Z5334,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2232,(R (R Z5767 u42 42) u106 106),Z2232,Z2232⟩,⟨(R (R Z3235 u61 61) u64 64),Z6925,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4816 u42 42) u106 106),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1566,Z5440,Z1566,Z1566⟩,⟨(R u79 Z2437 79),Z6006,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3434,(R Z7097 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3691,(R Z7444 u28 28),Z87⟩,⟨(R u84 Z998 84),(R Z4980 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,Z5591,Z1790,Z1790⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6522,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4071,Z7673,(R u65 Z422 65)⟩,⟨Z1197,(R (R Z5237 u42 42) u106 106),Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z5697,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z593,(R (R Z4587 u42 42) u106 106),Z7831,Z593⟩,⟨Z1421,Z5357,Z1421,Z1421⟩,⟨Z2261,Z5790,Z2261,Z2261⟩,⟨(R u126 Z3304 126),(R Z6967 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z780 u15 15),Z4843,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1606,(R (R Z5468 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2490,Z6118,Z2490,Z2490⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3752,(R Z7508 u108 108),(R u84 Z187 84)⟩,⟨Z1044,(R Z5003 u102 102),Z1044,Z1044⟩,⟨(R u52 Z1824 52),(R (R Z5616 u42 42) u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2809 126),(R Z6614 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z477,Z4229,Z7718,Z477⟩,⟨(R u57 Z1251 57),(R (R Z5276 u42 42) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2055,(R Z5722 u102 102),Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z6866,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,Z4737,Z632,Z632⟩,⟨Z1443,Z5387,Z1443,Z1443⟩,⟨Z2339,Z5821,Z2339,Z2339⟩,⟨Z3341,(R Z7018 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4866 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,Z5507,Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z6202,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,(R Z7303 u108 108),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4897,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R (R Z5542 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2626,Z6370,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z303 7),Z3837,(R Z7588 u28 28),(R u7 Z303 7)⟩,⟨Z1104,Z5036,Z1104,Z1104⟩,⟨(R Z1867 u116 116),(R (R (R Z5653 u42 42) u102 102) u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2885 52),(R Z6738 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4379 u102 102),(R Z7756 u28 28),(R u79 Z526 79)⟩,⟨Z1326,Z5314,Z1326,Z1326⟩,⟨Z2193,(R (R Z5753 u42 42) u106 106),Z2193,Z2193⟩,⟨(R u126 Z3201 126),Z6896,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z684,Z4798,Z684,Z684⟩,⟨(R u126 Z1536 126),Z5424,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,Z5868,Z2412,Z2412⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7387,(R u1 Z44 1)⟩,⟨Z932,Z4954,Z932,Z932⟩,⟨Z1766,Z5570,Z1766,Z1766⟩,⟨(R u52 Z2667 52),Z6450,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3885,(R Z7619 u108 108),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5207,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5673,Z1937,Z1937⟩,⟨(R Z2930 u116 116),(R Z6808 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z564,(R Z4527 u102 102),Z7786,Z564⟩,⟨(R Z1366 u28 28),(R Z5341 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2238 u108 108),(R (R Z5772 u42 42) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3258 u125 125),Z6932,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4826,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1579 u15 15),(R (R Z5444 u42 42) u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u79 Z2446 79),Z6026,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3445,Z7122,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3701,(R Z7457 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z4986,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1805,(R Z5599 u102 102),Z1805,Z1805⟩,⟨(R u117 Z2757 117),(R Z6542 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4095,(R Z7678 u108 108),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R Z5247 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2031,Z5706,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4637,(R Z7839 u108 108),(R Z597 u108 108)⟩,⟨Z1427,(R Z5366 u102 102),Z1427,Z1427⟩,⟨Z2267,Z5795,Z2267,Z2267⟩,⟨Z3317,(R Z6978 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z785 79),(R Z4850 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5480,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6138,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3506,(R Z7192 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R Z7525 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5009 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u52 Z1828 52),Z5625,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2830,Z6642,Z2830,Z2830⟩⟩,⟨⟨Z487,Z4251,(R Z7729 u108 108),Z487⟩,⟨(R u121 Z1271 121),Z5283,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5727 u102 102),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z3048 121),Z6871,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z644,Z4749,Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5394,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5827,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3355,(R Z7027 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z827 1),Z4870,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1657,Z5513,Z1657,Z1657⟩,⟨(R u52 Z2563 52),Z6270,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3551,Z7259,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36893 ok36893)
