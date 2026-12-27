import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s22480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776895462899740) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 8053850188) (lf 12013887651) (lf 12013887651)) (lf 40136939708425) (lf 1720444884026638398)) (node (node (lf 221195) (lf 1080958476085887020) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 747672311913824264) (lf 97318390292621) (lf 97318390292621)) (lf 5839151123) (lf 3178801)) (node (node (lf 1543675923) (lf 100063611781174) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 891813890684928012) (lf 169328347856932) (lf 169328347856932)) (lf 1603338648727339076) (lf 3391859)) (node (node (lf 981871590588432522) (lf 105561169920064) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705583) (lf 855785095410728998) (lf 69823216705583) (lf 69823216705583)) (lf 110621361578709332299202606) (lf 9328754746))) (node (node (node (lf 1597573) (lf 85769960652828) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 131949851967574) (lf 15369412773) (lf 15369412773)) (lf 981897982089117834) (lf 3211529)) (node (node (lf 774704907278172292) (lf 864790090944610356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719399) (lf 8781532959386884407304) (lf 3288719399) (lf 3288719399)) (lf 120410684874907) (lf 3473723)) (node (node (lf 1220629) (lf 1026920777310273590) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 828747003898052630) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 108203214782563847118798886) (lf 3441023)) (node (node (lf 846764701413228684) (lf 105561170116672) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691389105) (lf 891817192172601406) (lf 106115691389105) (lf 106115691389105)) (lf 1657386792259289136) (lf 9328918604))) (node (node (node (lf 1409392645) (lf 8043600165833586163756) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 131949449314400) (lf 127005875298467) (lf 127005875298467)) (lf 6375989323) (lf 3178773)) (node (node (lf 1433739) (lf 98964502839348) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 828743704692031500) (lf 12819226791) (lf 12819226791)) (lf 69825498701855) (lf 3342663)) (node (node (lf 12147925125) (lf 125351037042746) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 7010483408616565243930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129454243913) (lf 819749693805658123)) (node (node (lf 12819112095) (lf 131948912230472) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 122058139566174) (lf 5033746499) (lf 5033746499)) (lf 1666396739890462770) (lf 9329115232))) (node (node (node (lf 319495) (lf 94566053642284) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 828744803935240200) (lf 101166882275464) (lf 101166882275464)) (lf 53331750395977) (lf 3277089)) (node (node (lf 5435957257) (lf 1080962875072053300) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 828750301761896460) (lf 12953460881) (lf 12953460881)) (lf 1859683) (lf 3490145)) (node (node (lf 1515669) (lf 1026940568519524410) (lf 1515669) (lf 1515669)) (node (lf 11584834533905444192282) (lf 7453340377673756033056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 129757540335786) (lf 1026919677798285323)) (node (node (lf 106113677910173) (lf 1080990361923141704) (lf 106113677910173) (lf 106113677910173)) (lf 125357547602052) (lf 7986798679) (lf 819740897981153308)))) (node (node (node (node (lf 548871) (lf 85767678918684) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 125352379449420) (lf 55528894275619) (lf 55528894275619)) (lf 57729796874309) (lf 3162371)) (node (node (lf 1269899) (lf 819754093328646196) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 855785093397463048) (lf 103915728511141) (lf 103915728511141)) (lf 14698569923) (lf 3375413)) (node (node (lf 1812127763) (lf 100062001201206) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 891789699013197836) (lf 103915996995749) (lf 103915996995749)) (lf 129757741859012) (lf 3408249)) (node (node (lf 2214830107) (lf 105559559340096) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372703) (lf 936849888703545382) (lf 106115691372703) (lf 106115691372703)) (lf 132507192058063) (lf 8053538823))) (node (node (node (lf 1204363) (lf 1026906483659112476) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 1080983764853325914) (lf 56628540137507) (lf 56628540137507)) (lf 5167996941) (lf 3326217)) (node (node (lf 647185) (lf 98962489540660) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 7674755336560062316552) (lf 4228243499) (lf 4228243499)) (lf 120410617757850) (lf 3350935)) (node (node (lf 99516339626131) (lf 100064014630966) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 7674566193072293806102) (lf 135802505339063) (lf 135802505339063)) (lf 131407143297191) (lf 9060401163)) (node (node (lf 2214846491) (lf 1035933475465379904) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 107764488405060) (lf 106115557171377) (lf 106115557171377)) (lf 132507191877809) (lf 9060483158))) (node (node (node (lf 4630683653) (lf 94563100737580) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 1035953266674679908) (lf 11208532105) (lf 11208532105)) (lf 7449862223) (lf 3211543)) (node (node (lf 1695879) (lf 981883681256456244) (lf 1695879) (lf 1695879)) (node (lf 62125695688749) (lf 7453151215494289850380) (lf 62125695688749) (lf 62125695688749)) (lf 105785658228184424664121374) (lf 3195211)) (node (node (lf 10256777031044682629126) (lf 8456306746) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 891813891624452122) (lf 12953526455) (lf 12953526455)) (lf 66527500738633) (lf 94564442800135)) (node (node (lf 14966579355) (lf 1026940568519524424) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 891820485338775620) (lf 15235326147) (lf 15235326147)) (lf 1859795) (lf 8456699911))) (node (node (node (lf 1368199) (lf 94564443062316) (lf 1368199) (lf 1368199)) (node (lf 10994520702000933650442) (lf 7231817306008113594376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 101553310987325458780586000) (lf 3227943)) (node (node (lf 9731940489) (lf 100062001053750) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 7674566187574735667212) (lf 1466419) (lf 1466419)) (lf 15504023779) (lf 3457381)) (node (node (lf 828750302433935496) (lf 126450683084858) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685058221) (lf 891800694129475616) (lf 12685058221) (lf 12685058221)) (lf 1941677) (lf 100064618528822)) (node (node (lf 106113677893777) (lf 131949851967560) (lf 106113677893777) (lf 106113677893777)) (lf 98530627489893313900199942) (lf 206716307161192) (lf 819740899860201500)))) (node (node (node (node (lf 286739) (lf 1080949679992668188) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 126452293746764) (lf 11611185315) (lf 11611185315)) (lf 12101532530700077023300) (lf 3252619)) (node (node (lf 42334217805837) (lf 98960878813236) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 101164197412872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14094467220) (lf 3522869)) (node (node (lf 12013707411) (lf 100063611813942) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571348) (lf 1071933684510949388) (lf 846777897163571348) (lf 846777897163571348)) (lf 1892455) (lf 3506553)) (node (node (lf 2214830101) (lf 105561169952832) (lf 2214830101) (lf 2214830101)) (node (lf 105565935485086) (lf 7674737338654227218470) (lf 105565935485086) (lf 105565935485086)) (lf 1080995317645164718) (lf 1035933474257108999))) (node (node (node (lf 1597587) (lf 85770363469852) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8855464095949909688410) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5167947789) (lf 3260685)) (node (node (lf 647215) (lf 98964502806580) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1071931485487693832) (lf 7449600047) (lf 7449600047)) (lf 794701) (lf 3522881)) (node (node (lf 12147990677) (lf 105558217064506) (lf 12147990677) (lf 12147990677)) (node (lf 105015642841239) (lf 936849887629803542) (lf 105015642841239) (lf 105015642841239)) (lf 1071983720075411622) (lf 85771235721244)) (node (node (lf 2080595991) (lf 126450682921032) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 108864000032838) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1153054011731837104) (lf 1080983764853276679))) (node (node (node (lf 10000375941) (lf 864785691555921964) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 1080990362460094566) (lf 12416589989) (lf 12416589989)) (lf 16040730831) (lf 3326231)) (node (node (lf 7600842271574581133446) (lf 1026919677798645812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 8781316788803793485836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610177917086) (lf 3211601)) (node (node (lf 819742003734659206) (lf 125351037075514) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 7674593220167616217120) (lf 12953526453) (lf 12953526453)) (lf 16040960227) (lf 98959939239947)) (node (node (lf 1318945) (lf 126450683084872) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 999913473465630800) (lf 14161633475) (lf 14161633475)) (lf 2023543) (lf 810733698726395932))) (node (node (node (lf 9740205138888510980100) (lf 94566053675052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 7674566185375712411656) (lf 783720904639398026) (lf 783720904639398026)) (lf 16107839694) (lf 3162411)) (node (node (lf 10805715081) (lf 8043645207327418089526) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 828753600296828940) (lf 3959873587) (lf 3959873587)) (lf 1892579) (lf 3162479)) (node (node (lf 85232590831888008332066826) (lf 1035953265466703930) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 999887085186564128) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 1026920777309929483)) (node (node (lf 2617548835) (lf 8053768268) (lf 2617548835) (lf 2617548835)) (lf 127007486173379) (lf 2105581) (lf 864776894657544220)))) (node (node (node (node (lf 1106053) (lf 85768350040092) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8053850198) (lf 12148121765) (lf 12148121765)) (lf 12175202411205714526218) (lf 3482023)) (node (node (lf 95118293049477) (lf 1026919677798334516) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 7674701293364533772296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6376087579) (lf 3522871)) (node (node (lf 14161207443) (lf 100064014549046) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 891794097059708948) (lf 1499191) (lf 1499191)) (lf 61029808365639) (lf 3416479)) (node (node (lf 88521223348365) (lf 8412697187890150195264) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 101166479114282) (lf 35738356162593) (lf 35738356162593)) (lf 62129856716849) (lf 9060483144))) (node (node (node (lf 872488965) (lf 810742497369554988) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 125352782102624) (lf 15503515811) (lf 15503515811)) (lf 5436465223) (lf 3244303)) (node (node (lf 1302673) (lf 1026919677798481972) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 6051198665889813790732) (lf 16040468655) (lf 16040468655)) (lf 53332690034775) (lf 3211591)) (node (node (lf 1482901) (lf 105561572507706) (lf 1482901) (lf 1482901)) (node (lf 7010591510958326464662) (lf 7674701301061115166742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62129454243941) (lf 85771235885084)) (node (node (lf 6375596055) (lf 119852807929928) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 1071967774337515594) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 974947) (lf 126450683084811))) (node (node (node (lf 13221798021) (lf 94563771940908) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 7674476113383164837896) (lf 828759099600830600) (lf 828759099600830600)) (lf 14966972615) (lf 3277083)) (node (node (lf 3288473613) (lf 98964503003188) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 675616916899020812) (lf 12953460909) (lf 12953460909)) (lf 6510338081) (lf 3490135)) (node (node (lf 1237129) (lf 8456339514) (lf 1237129) (lf 1237129)) (node (lf 1414164371814629418) (lf 936849888300892192) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15235375275) (lf 981883684142137396)) (node (node (lf 10625756967207516225564) (lf 1035953265466703944) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 55530505183301) (lf 8121147447) (lf 810733701276532764))) (node (node (node (lf 1122437) (lf 8412697176895033917484) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 828753600028393480) (lf 26941055082509) (lf 26941055082509)) (lf 131955422773392) (lf 3309867)) (node (node (lf 14027071633) (lf 100061330079798) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 8781397853597086302220) (lf 12282388643) (lf 12282388643)) (lf 1859747) (lf 3441009)) (node (node (lf 120407194820755) (lf 105558888218688) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211743) (lf 101166076461092) (lf 35738356211743) (lf 35738356211743)) (lf 69826572574767) (lf 100064014286859)) (node (node (lf 11476967587) (lf 119855223881804) (lf 11476967587) (lf 11476967587)) (lf 126457663250566) (lf 69826438225983) (lf 1026906483658801180))))) (node (node (node (node (node (lf 155653) (lf 864776896805077020) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8456503372) (lf 15235113123) (lf 15235113123)) (lf 57729796874311) (lf 14093884494345342271550)) (node (node (lf 352267) (lf 94566053838892) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 7231889363602151653384) (lf 103915460059301) (lf 103915460059301)) (lf 1794259) (lf 3211569)) (node (node (lf 1812111379) (lf 100064014434358) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 909828289194442764) (lf 169328347856916) (lf 169328347856916)) (lf 1603338648727339044) (lf 3506547)) (node (node (lf 1286173) (lf 105561572573248) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 882806693175001126) (lf 69823216705567) (lf 69823216705567)) (lf 16175194343) (lf 119856096297018))) (node (node (node (lf 1204359) (lf 85770363306012) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 8456699990) (lf 15369281669) (lf 15369281669)) (lf 44535388921925) (lf 3227913)) (node (node (lf 139275) (lf 98961147363380) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 7674737322161552801800) (lf 4228259887) (lf 4228259887)) (lf 122060489244874) (lf 3522875)) (node (node (lf 1243008891726479364) (lf 1035927976699232310) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091763) (lf 7010456384819777716246) (lf 105015777091763) (lf 105015777091763)) (lf 131407143526567) (lf 3539327)) (node (node (lf 846763051944411276) (lf 105561572769856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389089) (lf 909831590682116158) (lf 106115691389089) (lf 106115691389089)) (lf 132507192107185) (lf 125351037075467))) (node (node (node (lf 2483134469) (lf 819749696624312364) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 131949851967584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449731147) (lf 3195157)) (node (node (lf 1695883) (lf 98962489655348) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7010429357724455305228) (lf 16040452263) (lf 16040452263)) (lf 52232909938767) (lf 3457353)) (node (node (lf 47832446984211) (lf 126450682888250) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 7674566195271317061658) (lf 106115288719541) (lf 106115288719541)) (lf 66527500755017) (lf 94561892663307)) (node (node (lf 14966595743) (lf 8053768264) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 130854232637544) (lf 13356277955) (lf 13356277955)) (lf 2023651) (lf 1035953267681312868))) (node (node (node (lf 581639) (lf 94566456295468) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 7305586267904576503816) (lf 101166882259080) (lf 101166882259080)) (lf 62127843418185) (lf 3227941)) (node (node (lf 3288604689) (lf 100060390441014) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 7010483400919983849484) (lf 16174817457) (lf 16174817457)) (lf 6913040483) (lf 3514795)) (node (node (lf 1319049) (lf 1035947767908483130) (lf 1319049) (lf 1319049)) (node (lf 12953559221) (lf 7674701306558673305632) (lf 12953559221) (lf 12953559221)) (lf 130857051963562) (lf 98965107179572)) (node (node (lf 12953329823) (lf 126451891093576) (lf 12953329823) (lf 12953329823)) (lf 1630279) (lf 7986667575) (lf 7084369465202851627036)))) (node (node (node (node (lf 155659) (lf 981870486714122268) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 125352782102604) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 3187075)) (node (node (lf 1400971) (lf 8043600170231632674868) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 891813890416492552) (lf 97318390243469) (lf 97318390243469)) (lf 14698569875) (lf 3391797)) (node (node (lf 5570224147) (lf 1026920777310109750) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447589) (lf 8781541968785162420236) (lf 103916265447589) (lf 103916265447589)) (lf 129757741858980) (lf 3424633)) (node (node (lf 15944730714125) (lf 1026926274868248640) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 999900283486847014) (lf 864796144030826654) (lf 864796144030826654)) (lf 132507192058031) (lf 8456192011))) (node (node (node (lf 1335435) (lf 1035913683048071196) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 119854821277786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5436448837) (lf 3178765)) (node (node (lf 253963) (lf 1026919677798449204) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 8191291192222633558024) (lf 7449468971) (lf 7449468971)) (lf 794715) (lf 3375425)) (node (node (lf 10537312403) (lf 1026920779055136822) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 828753600967917590) (lf 101717107859607) (lf 101717107859607)) (lf 135805189808295) (lf 126452897726475)) (node (node (lf 2214846487) (lf 1035933475868033088) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 909835988728627270) (lf 106115557105825) (lf 106115557105825)) (lf 132507057660081) (lf 8053768199))) (node (node (node (lf 9463472261) (lf 981879282807029804) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 1035953267077333092) (lf 12416589991) (lf 12416589991)) (lf 14027448523) (lf 3227927)) (node (node (lf 1433759) (lf 8412697181293080428596) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 7674512144379207122956) (lf 62126769446957) (lf 62126769446957)) (lf 14967062734) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 5771984954) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 909828290133966874) (lf 12953526455) (lf 12953526455)) (lf 66528037642313) (lf 94567060668460)) (node (node (lf 12819095703) (lf 1080983764853276744) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 936857581124190278) (lf 13624729795) (lf 13624729795)) (lf 1859763) (lf 774704902646890524))) (node (node (node (lf 1630343) (lf 1026915279751970860) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 7674539163777948139528) (lf 11745468587) (lf 11745468587)) (lf 101553901283135817486237712) (lf 3260711)) (node (node (lf 10805715085) (lf 1026920777309962294) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 720652913172807692) (lf 3691421747) (lf 3691421747)) (lf 1876195) (lf 3359079)) (node (node (lf 1269787) (lf 131948912312378) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 8781559994178788212768) (lf 12685058205) (lf 12685058205)) (lf 16175177957) (lf 981884783653765174)) (node (node (lf 12953329809) (lf 8456699976) (lf 12953329809) (lf 12953329809)) (lf 98531217785703672605851654) (lf 206716307161192) (lf 819740900531290140)))) (node (node (node (node (lf 548883) (lf 85769960620060) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 131949449314380) (lf 12148056227) (lf 12148056227)) (lf 12101532530700077006856) (lf 3293443)) (node (node (lf 80999653353768227677749252) (lf 98961147248692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1071957875511640072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52232641372183) (lf 3359031)) (node (node (lf 14161191059) (lf 100064014467126) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 828753600833699860) (lf 828761849185206420) (lf 828761849185206420)) (lf 61029942616135) (lf 3539321)) (node (node (lf 1946329101) (lf 105561572606016) (lf 1946329101) (lf 1946329101)) (node (lf 864796144030826654) (lf 936839988938145830) (lf 864796144030826654) (lf 864796144030826654)) (lf 1974385) (lf 9060319304))) (node (node (node (lf 1597603) (lf 810742495758942252) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1035953265466703968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12248998395249496195084) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 98961818484788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 5534689831825006821388) (lf 11879702699) (lf 11879702699)) (lf 794653) (lf 3547567)) (node (node (lf 1286293) (lf 105559559241786) (lf 1286293) (lf 1286293)) (node (lf 105015642742935) (lf 101165136936982) (lf 105015642742935) (lf 105015642742935)) (lf 1108012517094375590) (lf 981870490002604060)) (node (node (lf 4228112411) (lf 131948912148552) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 1071965575314260038) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1085498367919390896) (lf 119856096542810))) (node (node (node (lf 11074117765) (lf 8043645201829859950636) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1080990362862747750) (lf 11879620745) (lf 11879620745)) (lf 13893198023) (lf 3162395)) (node (node (lf 1187857) (lf 1035926877187604532) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 5903633720499123699724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14966964382) (lf 3244369)) (node (node (lf 10134659209) (lf 126450682921018) (lf 10134659209) (lf 10134659209)) (node (lf 1515701) (lf 7674611234566125731872) (lf 1515701) (lf 1515701)) (lf 16040878283) (lf 864790088797028363)) (node (node (lf 53330676293661) (lf 131948912312392) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1071971067906293840) (lf 15235375299) (lf 15235375299)) (lf 8523817079) (lf 810733699665920028))) (node (node (node (lf 9740205138888510980100) (lf 94566456328236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 720650714149552136) (lf 1417261) (lf 1417261)) (lf 14027440272) (lf 3195179)) (node (node (lf 11879456905) (lf 864791190456238134) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 7305658327697637818380) (lf 12282405043) (lf 12282405043)) (lf 15504007363) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 125352782102586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 828753601907441700) (lf 35738356244535) (lf 35738356244535)) (lf 69826572574823) (lf 1035927978913873974)) (node (node (lf 2885984291) (lf 119853210615884) (lf 2885984291) (lf 2885984291)) (lf 113263053914246) (lf 2105533) (lf 85766739279900)))) (node (node (node (node (lf 1138821) (lf 1026906483658948636) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 8456503382) (lf 11611185285) (lf 11611185285)) (lf 12175256455500754599946) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 864790089333997620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 7305793433487435923464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232909840411) (lf 3359035)) (node (node (lf 12013756563) (lf 981884780768084022) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 7674755343157132083220) (lf 34638307581975) (lf 34638307581975)) (lf 61029808365607) (lf 3359103)) (node (node (lf 103914654638221) (lf 8855419045659984740416) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 891813893100847152) (lf 175926223028272) (lf 175926223028272)) (lf 62129454063665) (lf 9060728904))) (node (node (node (lf 1409359877) (lf 8486313016404165951532) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 1080990361923141728) (lf 12282355879) (lf 12282355879)) (lf 6376005711) (lf 3260687)) (node (node (lf 1433745) (lf 1035926877187440692) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 6124985642184786214924) (lf 11745452199) (lf 11745452199)) (lf 69825498701915) (lf 3227975)) (node (node (lf 99516339626117) (lf 5100863546) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7674737329858134196246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500755045) (lf 1026906486007955484)) (node (node (lf 6375858207) (lf 6443155528) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 999913478834339920) (lf 4765294659) (lf 4765294659)) (lf 974899) (lf 131950455947360))) (node (node (node (lf 1105927) (lf 981879282807144492) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 7305577260705321746440) (lf 101166882275492) (lf 101166882275492)) (lf 16040714439) (lf 3178785)) (node (node (lf 5435957261) (lf 1026919679543509044) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 8781325796003048243212) (lf 16174686381) (lf 16174686381)) (lf 53332689952801) (lf 3162463)) (node (node (lf 1515671) (lf 6443155514) (lf 1515671) (lf 1515671)) (node (lf 1414164371814629402) (lf 101165808025632) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 130857723248842) (lf 98962489376775)) (node (node (lf 10625756967207516225552) (lf 1080989262411497544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 11953832472922519257092) (lf 8523800679) (lf 8412526031313100505116))) (node (node (node (lf 1187977) (lf 8486484153190006341676) (lf 1187977) (lf 1187977)) (node (lf 1351106279510458404) (lf 7231871349203642138632) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 16107839632) (lf 3391789)) (node (node (lf 14027202705) (lf 100062001168438) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 828755799320117260) (lf 12282388627) (lf 12282388627)) (lf 1876069) (lf 3457393)) (node (node (lf 711654513434574986) (lf 981890277923422272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956087) (lf 828755801064947750) (lf 69823350956087) (lf 69823350956087)) (lf 69826438291535) (lf 105557411708939)) (node (node (lf 12013838499) (lf 125351037239372) (lf 12013838499) (lf 12013838499)) (lf 1035941177349128326) (lf 1720444884563640414) (lf 1035913683047759900))))) (node (node (node (node (node (lf 286725) (lf 864776898818342940) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1035953265466703948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 44535120453641) (lf 17248952513)) (node (node (lf 614411) (lf 94566456492076) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 7231916385199915925512) (lf 95119232770189) (lf 95119232770189)) (lf 1728707) (lf 3244337)) (node (node (lf 3422724115) (lf 100061330112566) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 101164465848332) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 18143888236565) (lf 105558888251456) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 891813892429758502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16175194319) (lf 9328918586))) (node (node (node (lf 1335431) (lf 85769960734748) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1026940568519573594) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 44535388921869) (lf 3260681)) (node (node (lf 253969) (lf 98961818452020) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8191246156226359771144) (lf 7449485359) (lf 7449485359)) (lf 122060489244826) (lf 3277119)) (node (node (lf 10537312403) (lf 1080963973644025910) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 7010483406417541988374) (lf 101717107957927) (lf 101717107957927)) (lf 127008828350631) (lf 100064618266635)) (node (node (lf 846764701413179532) (lf 8486529200181396406336) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691323553) (lf 104465953521726) (lf 106115691323553) (lf 106115691323553)) (lf 141303419363537) (lf 126450682920971))) (node (node (node (lf 4630618117) (lf 8412535047308448284716) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 8456700000) (lf 11879637157) (lf 11879637157)) (lf 6375989319) (lf 3227925)) (node (node (lf 1302663) (lf 1026919677798563892) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7231790286609372577804) (lf 16040583343) (lf 16040583343)) (lf 69825364451415) (lf 3490121)) (node (node (lf 47832447049751) (lf 131948912115770) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 828753601236353050) (lf 12416639157) (lf 12416639157)) (lf 66528037642341) (lf 981879282806915079)) (node (node (lf 10671579287) (lf 8456421448) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 999903577860980798) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 125353386246244))) (node (node (node (lf 1122439) (lf 94563771973676) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 7674521149379438624776) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 3162407)) (node (node (lf 5436088337) (lf 100060658876470) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 7305631306099873546252) (lf 16174686353) (lf 16174686353)) (lf 6778806339) (lf 3391845)) (node (node (lf 1515681) (lf 1080983764853276730) (lf 1515681) (lf 1515681)) (node (lf 12953559213) (lf 855771897110446112) (lf 12953559213) (lf 12953559213)) (lf 1974509) (lf 98964502642699)) (node (node (lf 10805813393) (lf 126452293746760) (lf 10805813393) (lf 10805813393)) (lf 47834058006599) (lf 16577781943) (lf 819740898920677404)))) (node (node (node (node (lf 286731) (lf 85768350007324) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 1080990361923141708) (lf 55528894275589) (lf 55528894275589)) (lf 57729259970569) (lf 3219847)) (node (node (lf 1663115) (lf 819754094670823476) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 909828288926007304) (lf 130304007577741) (lf 130304007577741)) (lf 1728709) (lf 3424565)) (node (node (lf 10134659219) (lf 1035927976699068470) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 909804097522712588) (lf 103915996881045) (lf 103915996881045)) (lf 1062975421309026468) (lf 3449251)) (node (node (lf 1946378261) (lf 1035933474257207360) (lf 1946378261) (lf 1946378261)) (node (lf 105565935550638) (lf 101166210678822) (lf 105565935550638) (lf 105565935550638)) (lf 16040911055) (lf 105562176553024))) (node (node (node (lf 1597579) (lf 1080949679992864796) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 119855223930970) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535388872717) (lf 3195149)) (node (node (lf 385035) (lf 1035926877187407924) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 936823496263729160) (lf 4228243495) (lf 4228243495)) (lf 745549) (lf 3408193)) (node (node (lf 12147925139) (lf 1080963974583681078) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 891813891356016662) (lf 135802102669479) (lf 135802102669479)) (lf 1108016365720846534) (lf 810733698323546119)) (node (node (lf 4228128799) (lf 6443073608) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 936857586492899398) (lf 141300197695665) (lf 141300197695665)) (lf 141303419117745) (lf 8456421387))) (node (node (node (lf 11074084997) (lf 94564442914860) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 1080989262948466788) (lf 11879637129) (lf 11879637129)) (lf 14027448519) (lf 3277079)) (node (node (lf 1695903) (lf 8486484157588052852788) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 8191020978444014092300) (lf 62125695672337) (lf 62125695672337)) (lf 122610177917086) (lf 3391821)) (node (node (lf 12282159251) (lf 119852807847994) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 7674737332057157451802) (lf 1515703) (lf 1515703)) (lf 13282160193960349040712) (lf 94566456066059)) (node (node (lf 14966579351) (lf 119855223881800) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8781587036667273412678) (lf 14161600707) (lf 14161600707)) (lf 1728691) (lf 774704902915325980))) (node (node (node (lf 1122313) (lf 1035922479140929580) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 7231844327605877866504) (lf 11611234467) (lf 11611234467)) (lf 101553901350691461298487312) (lf 3309863)) (node (node (lf 11879456909) (lf 864791188845625398) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 8781370831999322030092) (lf 3959857203) (lf 3959857203)) (lf 15369789635) (lf 3457383)) (node (node (lf 50031738724379) (lf 8053850170) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 936836690403262496) (lf 12684992669) (lf 12684992669)) (lf 16175177901) (lf 100064618610742)) (node (node (lf 864779649745649808) (lf 119852807929932) (lf 864779649745649808) (lf 864779649745649808)) (lf 98531217821735768226848774) (lf 25233924214) (lf 8412535038512355262492)))) (node (node (node (node (lf 548899) (lf 85770363273244) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 131949851967564) (lf 15369281699) (lf 15369281699)) (lf 1663051) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 981883680853540916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 7231979435594699227144) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12618104422856248672278) (lf 3408183)) (node (node (lf 10403111059) (lf 100062001283126) (lf 10403111059) (lf 10403111059)) (node (lf 846776247694688404) (lf 882786897804951572) (lf 846776247694688404) (lf 846776247694688404)) (lf 61029942616103) (lf 3187075)) (node (node (lf 88521223397517) (lf 105561572687936) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015575691422) (lf 8781587019075087368230) (lf 105015575691422) (lf 105015575691422)) (lf 62129856913489) (lf 5771952135))) (node (node (node (lf 7158066364012550996100) (lf 810742496027377708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1080989262411497568) (lf 11745419427) (lf 11745419427)) (lf 1695823) (lf 3162383)) (node (node (lf 1187979) (lf 981883680853688372) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 5682263784414951669772) (lf 11879702695) (lf 11879702695)) (lf 630813) (lf 3195205)) (node (node (lf 12147925125) (lf 1026926274868150330) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322663) (lf 1071957876451164182) (lf 135802505322663) (lf 135802505322663)) (lf 1108016365720617126) (lf 85768349646855)) (node (node (lf 6375596059) (lf 8053686344) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 936859785516154954) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1153054011731607728) (lf 125351037239307))) (node (node (node (lf 13221601413) (lf 864785692898099244) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 126452293894246) (lf 12416491657) (lf 12416491657)) (lf 14966972619) (lf 3195163)) (node (node (lf 1140957193) (lf 1080962874132398132) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 7010438364923710062604) (lf 12953460911) (lf 12953460911)) (lf 122610177917086) (lf 3260753)) (node (node (lf 10805764233) (lf 131948912148538) (lf 10805764233) (lf 10805764233)) (node (lf 1581241) (lf 891813892027105312) (lf 1581241) (lf 1581241)) (lf 16040878251) (lf 98965106786356)) (node (node (lf 10625612834976808796176) (lf 8053850184) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8338874188302428700867) (lf 8121147495) (lf 810733699934355484))) (node (node (node (lf 1188989884648439812) (lf 94566053756972) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 7231862342004387381256) (lf 26941055131685) (lf 26941055131685)) (lf 131955422773392) (lf 3244331)) (node (node (lf 14026940553) (lf 8412580088802280210486) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 7453232280287582666764) (lf 12148170915) (lf 12148170915)) (lf 15504007331) (lf 3309935)) (node (node (lf 120407194837147) (lf 1080990361923141690) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 891813892295540772) (lf 69823350956091) (lf 69823350956091)) (lf 62129856897071) (lf 1080963973643681803)) (node (node (lf 2886000675) (lf 1026940568519524428) (lf 2886000675) (lf 2886000675)) (lf 1035941177349128326) (lf 1941693) (lf 85767007715356)))) (node (node (node (node (lf 1204357) (lf 1035913683047907356) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1035953265466703958) (lf 15369347237) (lf 15369347237)) (lf 14698537163) (lf 3383707)) (node (node (lf 702640716170477700) (lf 864790089602433076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 7674728314962298044424) (lf 1433647) (lf 1433647)) (lf 122610245066907) (lf 3391803)) (node (node (lf 14161240211) (lf 8412697182392592056374) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 936830093333495828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029808136231) (lf 3383707)) (node (node (lf 720662262378037388) (lf 1026926274868412480) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 101166881767472) (lf 175926223028256) (lf 175926223028256)) (lf 1657386792662138960) (lf 9060401228))) (node (node (node (lf 2483101701) (lf 810742499382820908) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 126451891093600) (lf 15503581351) (lf 15503581351)) (lf 7449747535) (lf 3293455)) (node (node (lf 1695889) (lf 1080962874132234292) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 6272559594774731063308) (lf 12819226795) (lf 12819226795)) (lf 69825498701911) (lf 3260743)) (node (node (lf 10537312389) (lf 5771952186) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 891795196571336726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57731273498697) (lf 85770967646236)) (node (node (lf 10805829787) (lf 125351037157448) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 114361558171728) (lf 5033730115) (lf 5033730115)) (lf 811059) (lf 8053850119))) (node (node (node (lf 73735) (lf 94564443029548) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 7674512142180183867400) (lf 96768164659336) (lf 96768164659336)) (lf 16040845519) (lf 3211553)) (node (node (lf 2214731785) (lf 8855473082258443518004) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 5903651734897633214476) (lf 106114751766673) (lf 106114751766673)) (lf 6510223393) (lf 3244383)) (node (node (lf 1319061) (lf 125351037157434) (lf 1319061) (lf 1319061)) (node (lf 1414164371814563866) (lf 1071957877122252832) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 130857723248810) (lf 98962489376779)) (node (node (lf 10625756967207516209168) (lf 125352379449416) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 15369543875) (lf 8523800663) (lf 8486313007608072929308))) (node (node (node (lf 1138699) (lf 1026915279752134700) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 7305658325498614562824) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1728595) (lf 3440941)) (node (node (lf 7674638256168252833928) (lf 1026920777310076982) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 819754100241744018) (lf 7305676342096147333132) (lf 819754100241744018) (lf 819754100241744018)) (lf 55531981545509) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 105559559307328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148527) (lf 765703203097755686) (lf 34638576148527) (lf 34638576148527)) (lf 69826438291503) (lf 9060286522)) (node (node (lf 15235063971) (lf 126450683084876) (lf 15235063971) (lf 15235063971)) (lf 44535120453701) (lf 1720444884563640382) (lf 85770363158556))))) (node (node (node (node (node (lf 548869) (lf 85767007830044) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1080989262411497548) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 17248944320)) (node (node (lf 1155211) (lf 819754093060210740) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 7674638242969750470664) (lf 130303739125901) (lf 130303739125901)) (lf 1728659) (lf 3309873)) (node (node (lf 5570207763) (lf 981884780365316150) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 7453376395475658784780) (lf 169328347742228) (lf 169328347742228)) (lf 1603338648727093284) (lf 3375481)) (node (node (lf 18143888236557) (lf 981890277923455040) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 909828290939273254) (lf 106115691372719) (lf 106115691372719)) (lf 16175194287) (lf 125351036928011))) (node (node (node (lf 1597575) (lf 981870487116922908) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1035947767908532314) (lf 1368103) (lf 1368103)) (lf 42336231399437) (lf 3293449)) (node (node (lf 385041) (lf 981883680853655604) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 891787499989942280) (lf 3154468903) (lf 3154468903)) (lf 122060489179290) (lf 3309887)) (node (node (lf 1220755) (lf 100063611977782) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 7453205264187376533526) (lf 105015777091751) (lf 105015777091751)) (lf 135805726941351) (lf 105562176487435)) (node (node (lf 1302559) (lf 1026926276613275712) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 891820490707484740) (lf 141300197744801) (lf 141300197744801)) (lf 141303419363505) (lf 8053686283))) (node (node (node (lf 2483200005) (lf 94562832302124) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 8855473108646722584676) (lf 12416508069) (lf 12416508069)) (lf 7449731143) (lf 3162391)) (node (node (lf 1433735) (lf 98964100268084) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7305577262904345001996) (lf 1450033) (lf 1450033)) (lf 69825364418639) (lf 3162443)) (node (node (lf 10256632915856606773254) (lf 8053653562) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 828755800259641370) (lf 12416639157) (lf 12416639157)) (lf 62129454227529) (lf 981879286095626284)) (node (node (lf 12819095707) (lf 119853210615880) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 7674737355146901635140) (lf 14161584323) (lf 14161584323)) (lf 2023603) (lf 125352782102539))) (node (node (node (lf 1237127) (lf 981879282807177260) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 675614717875765256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 62128917192777) (lf 3211559)) (node (node (lf 5436219409) (lf 981884780365168694) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 7453205258689818394636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6778806307) (lf 3424613)) (node (node (lf 1515657) (lf 125351037239354) (lf 1515657) (lf 1515657)) (node (lf 12953559197) (lf 7674737335355692335136) (lf 12953559197) (lf 12953559197)) (lf 1941733) (lf 864791188308672523)) (node (node (lf 12953329821) (lf 131949449314376) (lf 12953329821) (lf 12953329821)) (lf 56630687899719) (lf 16577773750) (lf 819740899189112860)))) (node (node (node (node (lf 548875) (lf 1026906483658915868) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 126451891093580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57729796874249) (lf 3227907)) (node (node (lf 1155085) (lf 8412535051706494795828) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 936849886690279432) (lf 130303739076749) (lf 130303739076749)) (lf 1613973) (lf 3473717)) (node (node (lf 10403094675) (lf 1080963973643862070) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571364) (lf 936825695286984716) (lf 846777897163571364) (lf 846777897163571364)) (lf 129757741613220) (lf 3473785)) (node (node (lf 18143888187405) (lf 1080969471202000960) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550622) (lf 1071957877524906022) (lf 105565935550622) (lf 105565935550622)) (lf 16040911023) (lf 105562445021248))) (node (node (node (lf 1335443) (lf 85769960816668) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8486529214475047567450) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 5436448781) (lf 3244301)) (node (node (lf 385055) (lf 1080962874132201524) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 999873891047030792) (lf 7449468967) (lf 7449468967)) (lf 745501) (lf 3440961)) (node (node (lf 10537312389) (lf 105557948629050) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841255) (lf 909828289865531414) (lf 105015642841255) (lf 105015642841255)) (lf 1108016365720846502) (lf 810733698323546123)) (node (node (lf 6375612447) (lf 125351037075528) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 999907981276201030) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011731837136) (lf 119856096346202))) (node (node (node (lf 13221568645) (lf 94566456180780) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 1080989263351119972) (lf 12416508041) (lf 12416508041)) (lf 14966989007) (lf 3293463)) (node (node (lf 1695919) (lf 8855419039062914973748) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 666609717644263436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14967062686) (lf 3178833)) (node (node (lf 12282224791) (lf 6443073594) (lf 12282224791) (lf 12282224791)) (node (lf 12953526453) (lf 828753601639006240) (lf 12953526453) (lf 12953526453)) (lf 13282196226605860044872) (lf 819754091852234763)) (node (node (lf 14966841503) (lf 125351037239368) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 999907975907491910) (lf 15235342531) (lf 15235342531)) (lf 135255098540210) (lf 774704904257503260))) (node (node (node (lf 1188959098322862084) (lf 1080958476085723180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452195) (lf 7305631303900850290696) (lf 11745452195) (lf 11745452195)) (lf 101553901350691461298454544) (lf 3326247)) (node (node (lf 14026940557) (lf 864791189114060854) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 6272640659568023879692) (lf 3557187619) (lf 3557187619)) (lf 15369789603) (lf 3309929)) (node (node (lf 85231410240267290920763402) (lf 8456503354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 8781587015776552484896) (lf 864795044384964764) (lf 864795044384964764)) (lf 15906676909) (lf 100064887046198)) (node (node (lf 1335331) (lf 131948912230476) (lf 1335331) (lf 1335331)) (lf 98531217821735768159698950) (lf 25233924200) (lf 819740902544556060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486714155036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8456699980) (lf 99517413499043) (lf 99517413499043)) (lf 99739700883462732043010058) (lf 3449251)) (node (node (lf 95118293082253) (lf 98962489425972) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 7305766411889671651336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1794139) (lf 3424567)) (node (node (lf 12013723795) (lf 1026920777310191670) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163456660) (lf 7674737328758622568468) (lf 846777897163456660) (lf 846777897163456660)) (lf 57731273252903) (lf 3219847)) (node (node (lf 86322065875085) (lf 981890278326222912) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 891813892698193962) (lf 1581121) (lf 1581121)) (lf 62129856913457) (lf 5771952139))) (node (node (node (lf 1089541) (lf 8043591158634331406380) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 125352379449440) (lf 12282290339) (lf 12282290339)) (lf 5436465227) (lf 3211535)) (node (node (lf 1187975) (lf 98962489573428) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 5903624713299868942348) (lf 12819243183) (lf 12819243183)) (lf 1826911) (lf 3162439)) (node (node (lf 1220741) (lf 1035933474257109050) (lf 1220741) (lf 1220741)) (node (lf 135802505322647) (lf 7453340372176197894166) (lf 135802505322647) (lf 135802505322647)) (lf 9076870067985174806694) (lf 85768349646859)) (node (node (lf 4228112407) (lf 8456339528) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 111063023288394) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153054011597390000) (lf 126452897726560))) (node (node (node (lf 11074183301) (lf 94563100852268) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 5460866824533992112136) (lf 12416589961) (lf 12416589961)) (lf 16040714443) (lf 3244315)) (node (node (lf 2214731789) (lf 98964100350004) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 7305586270103599759372) (lf 16174686383) (lf 16174686383)) (lf 6510338129) (lf 3342673)) (node (node (lf 1319063) (lf 8053686330) (lf 1319063) (lf 1319063)) (node (lf 34638576050203) (lf 909828290536620064) (lf 34638576050203) (lf 34638576050203)) (lf 16040681643) (lf 98961147199499)) (node (node (lf 10625756950164884652048) (lf 8456503368) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1613893) (lf 8121147479) (lf 8043591149838238384156))) (node (node (node (lf 1188989885118226438) (lf 981879283209945132) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055131661) (lf 738665112659066888) (lf 26941055131661) (lf 26941055131661)) (lf 131955422773392) (lf 3260715)) (node (node (lf 11879587985) (lf 100060658991158) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 747674510937079820) (lf 12148170899) (lf 12148170899)) (lf 1859779) (lf 3342703)) (node (node (lf 120407060603027) (lf 126451891093562) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 936849888569327652) (lf 35738356211759) (lf 35738356211759)) (lf 69826572574799) (lf 100063611633671)) (node (node (lf 11208532131) (lf 119854821228620) (lf 11208532131) (lf 11208532131)) (lf 126457193447558) (lf 17181802684) (lf 85768349892636)))) (node (node (node (node (lf 1335429) (lf 1080949679992700956) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 131949449314390) (lf 12148056197) (lf 12148056197)) (lf 14698504387) (lf 3178761)) (node (node (lf 774698310208405636) (lf 8043645206227906461748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 882780300735184904) (lf 3288719403) (lf 3288719403)) (lf 122610245001371) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 8855419040162426601526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 5903651740395191353366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 108203214782563847118798918) (lf 3408255)) (node (node (lf 846764701413228692) (lf 1035933474257371200) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421857) (lf 999895881279586352) (lf 106115691421857) (lf 106115691421857)) (lf 1657386792662138928) (lf 119856096297036))) (node (node (node (lf 4630585349) (lf 819749695282135084) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 126452293746784) (lf 15503646887) (lf 15503646887)) (lf 5302214727) (lf 3326223)) (node (node (lf 1302667) (lf 98964100186164) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 6493920523659648335884) (lf 16040452267) (lf 16040452267)) (lf 69825498701903) (lf 3293511)) (node (node (lf 12147990677) (lf 6443040826) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 936831192845123606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66528037642343) (lf 810742494416699403)) (node (node (lf 10805829783) (lf 126450683002952) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 1071971072872398928) (lf 5570601027) (lf 5570601027)) (lf 679987) (lf 8053850123))) (node (node (node (lf 188423) (lf 1035922479140896812) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 666607518621007880) (lf 101166211170440) (lf 101166211170440)) (lf 1712209) (lf 3244321)) (node (node (lf 3288473609) (lf 1035926878798266420) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 6272613637970259607564) (lf 132504104607917) (lf 132504104607917)) (lf 1585320401457250336) (lf 3318163)) (node (node (lf 1220745) (lf 119853210615866) (lf 1220745) (lf 1220745)) (node (lf 1414162721943142426) (lf 7305766425083811184672) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 130857723052202) (lf 98965375418420)) (node (node (lf 10805829789) (lf 125352782102600) (lf 10805829789) (lf 10805829789)) (lf 15369543813) (lf 8523800631) (lf 810733703289798684))) (node (node (node (lf 106507) (lf 1035922479141093420) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 7674593206973476683784) (lf 97318390292645) (lf 97318390292645)) (lf 5839151171) (lf 3457325)) (node (node (lf 1204243) (lf 1080963973643829302) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 765688909446594572) (lf 1482805) (lf 1482805)) (lf 57731139018789) (lf 3359091)) (node (node (lf 981871590655615114) (lf 1035933474257174592) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705591) (lf 828759099599880230) (lf 69823216705591) (lf 69823216705591)) (lf 13503521126143398363182) (lf 5100748811)) (node (node (lf 11476983971) (lf 131948912312396) (lf 11476983971) (lf 11476983971)) (lf 57729259987013) (lf 1720444884563509310) (lf 864776895194464284))))))
set_option maxRecDepth 524288 in
private def p22480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a41214271811609c25f9c08b17e5054603381508137021c04d417d811205f20bdc08902f50fde03583f687f301ac1fc4c09879630225ecc06917b119c633882668c87188438b86430245342627683d4996b32d40374d078102040c0c2816e9a0b13dc01a4cb18c0e17da33fc6fd0cfd31ce06f8c72994f0d9414946cb8546038c1cc82ce8d4f06cc030831b1961012e02580e901390fee03583fa8cb3329c32c43b78dbe1a9a1d8c3b70be60ec2336c6a90d95194e38a86528c27005c309866c9a0704040a34d018112072467b4cff837e034231dc14d023d08b6030822c816718ec0594cfd84e633ee02580e918c133e607d844d01a133de07d87f1889e03423f0c7e106f61fc267ac2d501a133ce2cc846a99e30e640ea4cef8106320a676c6b70c3d33ae1a6833a995332a40ed4ce98782106a332c6650165310e1538c4299c703ec31a4c6b8d721b2638b86c88c6b022c15980d080e7017405986350e2a187c039800518891aee0598c6b029118e605986350c721c54382861f0d76338c1f44ce780d20ad40684ce5881611a266fc1b30102337a671c00700e5338618d8c5299bf042466ec31b1905336e06f843f0c21335e21b805d0782335a66cc05d19af10141f54cd58d9e11aa31fc63f0165334e05986350e2a187c0394cd180ba0522667c37303a92ffe26d8bfe999b188c3694611880e01743084ccb8c6a02ca622cc450459332609f84908e031c6438085c0998701746614cc78c461a1203bc05d00ed33160b0819e998700f40374cc181ba0a846294cbf80ba30f265ec05d007e10340384cbb87320b4a65cc4db08dd314e02e8c6f0dbe19b41158011000a314a637c05d0c4e193c63746658cca08c2352c6f30d4919e636f86788d831aa436046378c6e02ca5ffc0b308de2ffc31a4cb7857216ba65acc8503a932ce311862e996304240a34caf856e0e42656c37507351a7638c869c9957017406e81ab03aa051c654c64b0cbd329e3798676994b1b5c354863299471c2c35746138dbe184a650c3a1071930962e985ea8d37309434d470b8e1a1c2a31ec63d0165303e17683028ce319c460782ce8d570e6c355869a993f30cc1804c9d8bba12f42ff4c9b85da0c0264cc1c70729325e34886b30e262f8264ac30119271a4435987130bd9324629d8bf0991f0bc41bf835a833303ac0cc471b8e3a1c6c61c4c8d85da0d6c34d871d0e0e17aa645c45101a1320622e84d08df702e405f86fa98af0bb4640467384ce02cc62b867299131c543384c8783ea147411946698e0a19a2642c65f0c471c143114c7380c231ca641c05f016631ac0a54c818602307c1ad4c7f8e3a1a6a63ec0cd072931ee61985ea8d0719cc34182d098e700ec0374c35986a17aa316c7170c5930fe61f82d0813f021c04f4c69810601840fa8c7304ce319633387170ce519966348668813f03bc04f461580c231ca0c3c1a9030e02cc04a86350e2a18aa305c6650cda182c30a861f0d7e319263cc6390165184605986350c72182c308861f0d763196632807298ef1c1435d4c758cda1b7c35f4c7383ea08b2638c3c109260fba637c06f0006051a049c093059e18b4341c7170d0531b6046844b01a1319e63380b28c971c143254c6b8c9631a6382863898cf18ec60581468d0f18543434c65800e0faa631c05318c3021c04f4199810e066437d46478e2a191a306c05f0c19317e02f803d01ba30f603780b3187a187a62ec6f30cb10276043809c989f313c3324c5b8362051a62cc7150cc9195638b86548d6f1c5435b4c578e2e18da62ac65b03ad05fe044817e8c1b042405986350c6e18e4305860d0c22196c32a864b03ae05c425c81488c9b1934379866a98a7051c0378c518c8e313e38a861e989b1974625c7170c85312630a866c988f03940ea4c458cda02cc30a863c830302240c04c4383ea08aa0c0c115030131061678c3f81661a0461ec7150c692fae1e285088df7014404d46198c321bea5f3cbe70bd11a660448180871f174c5f5438d871e032c1c6461b8c361a6260fcc1f0d3530ee613861d8c3a1c6a61cc5d30bfd306e60d869a986f0bb42f68c35860630ce384868b8e321a2a30bc70b0c2e30c6357839a8c3b187438385ec985f0bcc1884c2d82420c0a615c5d30bd930a60fd80348d5718743554c278bbe17fa612c61d0d560e72349c71d0d25308e0f28133033d308638d8c1f8e3a1a2260ec2eb0605306e38e87069833185c34b831e8d1b1c34346447b857a09c2238c471017a11ea60bc5df06f60c72141c1f9050609c260ac34f06c60c3a506cc15141a14e42a28a0e941b284c29d8a0c982b2824503853f1409304e1688c118cca303e38a868087e701ac1f94c0d8d7a302e379864c83fb030c064803483f707ec0fe85ce981301ac22983f2980f11740684c058386133236dc7150db5300e1d580f705cd300623486b717ff1c543674bfd857216425fdc08d078a2fea267c44d07eb01ac1e183f48997133c06684ca97f7112c2104bf9889a0fca5fbc36d0bed2fd61b385f697e707fc1384bf18bd6140c5f7c7090dcb1c64372433d8b9a17140e281c706792fb62948bd897d717ac5f4c5fd17cf1c1c5f2c71d0e352f8e2eb85ec97c317642f64bdf890a121c01a4bdd859616825edc2f106e60d625ecc1ff0576090a5ebc2cb04f52f5623184671401) (q (ReplayFast.packedGroup 6 0x12ac64b87589bdb021c0448dec9c0f15842b185650b2138162c185b09c071c243458c0e9c0312d4257879e8d1f1ba43474df586ca021c04582df1be937fe043808903451dae6a784ab0ed537f622185810dbe18f264bcc97181d37ee1bf838e9bf31c243458c9a9a9f02340448d4e85230b641484df78c3216726fac56d052d35a621f8d689be702fc01481509be317646f84c1998321c826f7cdef063d37c618f85ed1bdf186c3894ded86ce079c0d04deb98a2051a100c2010406173a04fc09f06da0272635c43f07820fbc635841a9bd3110c1e0851d07dd379e08486ba9bcb021422086e29bc70ab40dd8c789bc303b41408c609bbf071c0bd4ddd8bb617f26edc0f7038203426ecc0f71baf070c0684dd588b60fe213fc2b304fe374e0fc82709ba30e941c549e18a9215144f049db8a7e150c29d89da8e371c6c3834dcf8a8a141c5f7cbef0bd5373621284231589372e2cf8dc98c321c3a6e3cd7d17c135666ac83e89b8b03e40758aca9b8710e42028d5907d9370601c8dbf884a02526dec49b082d36ee29482429b7306c4084816e997732ec3174db781160af40684db58202042455a46bb80be1aea6d9c059006936c627985e50b9d36be14f81f304ea099a6d6c4470a260faa6d5c1c5022a05426d4c45907f136662298d989b4f0bcc1b583109b4b071c15e838a851b0a340768c6098770dfc61d4bfd88ba2ff26d1c4e30a0536860988310861f08641874d9f82720d441884d9d821e05ea6cdc5650bed36661e583fa9b2f15ac2db4d958e1230aa6c9c48309210d761ba835c9b230d4418b4d8f8c0a0b8c2d84d8d85e60c4a6c5c4b709493626275855a9b0f17d42f985ae9b0b181417183b89b070af41c84d818e1217b26bfc6050bed1ee624184a28f4b1e943dc4d7d99460e726bdc13f062935e6275850a86bf0bb41af47a589621e926bbc70b0bd90d86178837f06c1326615e8c989aeb018435f8c77189231e4006822c9ae7021422186e29ae3021c07580d09adf0f0c1f94d6d81de35ae02a809c9ad30f042038d5a9acf11640de849d099935960e180f90fe11c0e02f84930e0630340a54d6385460e641c24d61807e037c20680709abf13c42ad4d5d807e10046adc3eb1ab333b40384d57838a04540bd457f8b2a144c2bf4cb5873206b465a4d55836e0c6c0a34d258ace3492341c27503e61a0a6a9c05518c135460e784d29a0b13e46824d4f890612a21e7c3cf079a173a6a6c36b061d352e627822c8d4f0c6c353864d04550eae1d783ab0bed343e1d28d0e9a9312e40eb4d4783e2330c627822a9a8b0bcc1874d4388b20fea6a0c43b0dc534fe03381cb01a134f60288c6087530ea42fb4d3b8072102c2168071196732cc04a4d3987420e2a69bc019013934d6275850899ff019c67f45ad8b5a16ac2fb4d33855631e2698c0cf08e50a2e076805305163182603c2b7039e33da107c1cf180d024e0f982670126083a697c5911a5b13c42b04d2b87760fa2694c58501a1043608681508cbb075c04a862d0cb9349e15085150b2e15fa603c2c5180d349627585609a4719143174d218aca1582642cc8503ad347e1768358961b10b404a4b07960e145c5864d1d86021a2c356839a9a3711342394d1980660f82609cc130459345e09181490c8e190268ac493029531563718c5499ab1b8c66a4d13858a1642688c3970719343e0e083909a1b0c641c54d0b895605c2681c1fb044933e6311807099d3116c1fa4ce58306048a321c03b0c850efe1df850099bf0eec1f54cdb858a0a5622d80d085230a542fa829099b315a41494683853e1a0c1334cd1858a0e4236cc0eb18c1170636c85c09997191c62d4cc1872e0e2a65dc62300dd32e601d8c8d8c8601ba338c08304ea07cc33843c787920f1c2e74663836a1b8a147c053051e318213cc06f18a2316a049c6630ce9010e06c804304f2024a1a0c0f908e50ce619c85c70681321e1188c7598ea0faa306c1b50c1919c614f8670812701fc0494c4580c23112332c0610cc931c62ec8c8c830f035c0c34c69810a336a305c0630c15317e0d58c5e8e3b03846724719887632e238bc2a319751c560428ce88e1b0ab466f470580c6321a381c44118e11bfe0d58d028dfb01ac67c46f78356334237ac1ab19811bce21c8cd88de30a9c634406f80ba01ba03ac05d00e901c602e807082df02040b7422b80c208aa133c08304cd05c6040817082e702040b943eb80c60faa20cc08508310fa603183e887df018c1f743ed80c60fb2117c061045d08ce030823284630184118414b80be052a0a4c05f0291051e02f8146882f021420b409580fe0252134c08304d1106e042841a8d2f1c3434b46e78e1a1b9a366c7190d9919ee38c867a802f1c1400b46638e0a198a322c7050c891b8e38a8cca8c131c5430446c78e2a1bc2359c7150d8d1ac635986b08d471acc35146918d661a42370c6e30dc11b6637186d88d8b1b8c36246ed8dfa1bb2361c6fd0d851ba637e86e88c1f1c7430746eb8e3a1baa354c6a90ded1b5e35486d68dbf1b7c37a46ef8dbe1bba330c6f30cc11ad638b86b48b831c0c2e0460f8dfe170200bc60f002d18263048016996b037402e8cb4988701846214c5b8212017c62d4d078352341a23dc08b08f50a0e045828297f301ac5fc4421811a1082050c08701412fb60348bec8487) (ReplayFast.packedGroup 6 0x29c40d5805b150e0ffc15080e314b2318404e836d033e127c555844509261ca202dc01900b6009c1f084eb0ace2a7455245ab872616ac3ce8493155d16ae035806908c2118c3d487bb07ce1edc23ac5830a610ffe0208497020229c40d5818f0246190432386530e4a05c4555849f14d50f960d580e30d75016e71883930c8611d403283ff150a0a84552816514da038c0d581610202016c2d586ff152e076c1f283550e4d1bfe23a82a102ca29b407181ab0202031403280230dfe3554325865f03aa060c0c2817b14d51bfe032816514da2a641aa81ab0202016c39383e50e5607522d5c0650c860ffc1c98a85154a05945368399072e11d415080e30356058406280230b560ff454b8a950dfe075c0c1818502f629a237fc1ab0202019402d865f07ca192c04180810dfe2a0c53483191b4916ae0b28a6d073201942d58a988e5701940118183030a377c53545ab872e031c062834d07150f9632f865b0c961b8c1f2814887ff190c552839302c20ffc54d447580d2019458b8a7a87ff019423a85a9154201a403585310b560194080806900b60b6c12883530a1e0ffc5408a9f14ee14741dd804903e21cac3098e2487ff01941ff87c30e9629d2321ce310726058401d8aa502ca2c0406e864300de00ec0808aa68c8710142038b0f01ba00ec037818f0c852c06202840716d92a9655280651c6238dc5474aa58726101c20280c9016e11cc5de472583721006249814887270e4c552806b02c2019c5968e31175a03840808069170a019402d80251c722ebc0dc843b0e4a10045cd82a118e6187c371808300fe2e5c5808259050a11ea200caa507260584033806b165a040401d84011c622eb40708e39175e06e421d8725018a02dc1d281ed03063232392c06700d62cb40348b8500b60ce45d082ad06361c946334aa78c42312c5534b19893205c2553c0b70032339404e4aa582ca1002551c1b9028d2a76128850a88030e4c035840116d201ac06480b7081e11cc5b3440195462a5c1c9840f153a058406e803b080201ac0338b3c95472a74718839302c2019c0358b3b0202037465c46438202190a54ece3102c2031403580230306061454e817b16992a760b081830726103c0c7806b1a6e2c22200c1ab08012a5e26d8aae94fb063c06b809494df048c531c6450cad1db61eb8d928cbb063c32e43ad8082035c69143939c6201940358aa3151605945378aa509b601a4035806514fa019c5318a8b018e03141a6835507261db418d8a9682c3032405b8473075a058454d4a6d80d601945368a7107fa29ba54dc06b00ca2a745538a9a953b2a7454f83fd15592c5e1fe8a7e950b2a141fe8a86954f2a8c2048aa6953b100c54e4b159b92167252fc31b0de91006642806e82c3297c2068401162a05847224b15875a01ac5d34ab18c3e01ba52fc401075a01ac7188bc9178d29762b58e0a94b71c3c2f74401880e10041d6806b174e058458a43ad819202dc52d848f1562019424780c9016e297c52e43a9875a0ea252dc06b1c62123c58b806b00ca2c6452d4e6183e208aa0cac1950139397e2b9851e8d8b15cc1bd8ddc88231b142084e5d81be0a8437186bb0c3e000c0374e5b83ea311272cc68f0a0d1856153861488eb02dc06484749caf1c6c6124e558ada17da729c5d918f630725e4c40f17912c76384868b18392c662078b189563101458e4a5d88e6297254ec3ff15392a8655883ff15413946274850a8f87150c2a487c28d8b1b1438841878102061a727c6c90ccd33861568ce08e7b12cc39e4b1d880e11cc58e45358d160c1a298c5350b8614c2726c03918792e9e5d3840d08022ec25d3cba7080e2ea2725c00f07dd16b62d682609c9300ec0374d37816e34da691c18f1a45391e32381469c8b01ac58c4e438ba617ea552c06500d638e45524e4183e2389a557ce39155d379e1ba8c388f8b0f0420b47638362379a3a5c74b0ec6082c3e24e3f8d160c0271ec4e30a01380e70185ee9c77082c2834e39819203142694d23812a348c09147298e521aea71bc06b00ca2a2c2018a9094bf01ac0328a5f0806296a6adc015000a356a71ac4d3155d299e035806700ca299c2018a6294e701ac0328a73080629ba5e7c56b0a112abe0358065155e2f3c2078aa4955f10142018aae9a3b0bac68e4d5d87763572719c2330c9a052a718c0c9016e11ca717c39b1c5b1ac43914e2b8c4a1af420283e9000e01c2714c5570ab214b26b1c1ad1ac5389e1508c448c17182c1164e2583e2388e157822c9c4311a467cccf90da5387e22d83fa9c3b0f14210449d893a1a6270dc1b10212052a2dac2a7046516ce2d985f10b6938660cb8d9c8a1b0f7c02b850c9c2f35f42f74e1582d60d6a709c7090dca1402708c5d50bd10c162de83049c1f0f642a485009c1b07046db4d3d9a7a067a705c4e90a1138061bd839c9a5b02340458d2c9a970b1c2cf4c9794f22e0c2008b848f831b9c37c4291810e022c148476f84320c5a398c7310ede1e123d9cd4b00e11dbe2558d4f0f051dae5cc8b0504ee2e72398c7310f82353c25587b28e67118c2ce44a7811a022425347318ed61dbc3988d4f1c011cc66a78733095a1cc23b7cc970edd38262b585f6992f17641b380870112068c090813f186e1d7a3b5c4b30ed6353c64b84ab0e65325e6a7808701120d9c0d18121027e))) (q (ReplayFast.packedGroup 6 0x3b062b0858704e104a609480349d7f0bd417b803497d30be45f44e5d88a211ca5f4c2fb00692f1622784729353174c5f449778bf618042ed897706ea26a20c8c5d303212e7e0308e5c83bf05d40ef819e96e32e7c5e2839916e13af609883169d770dd41ac463980c618e2088c1110226173a5d3c1e5174d2e6e64d837517353ae62758a9f8ad22a7a75bcdf918493ad61ba8aa89d67122c25248df8bd6309446f4eb1917a11844574e599cb20c02757cdab033d38ae1058e2a9d5b03bc6a94eab87860fda528c53d14a138d61058e349677082c374cb3b0b7a1ba2754c37b07353a9e1eb83929d4b12c445c47278956219a279c4f30e4d348e27a80348e37174c38d46e98dd2140a5fcc6051a451b9e64e8bf90e411416373868d060e0c0409085bd0a0a1242751c213043e00d25f8cbf1040e3052744c3551b09296e2a28e888dd31ba452d4ea181ce16641528c3e9ab717646ad4e9f834605740d04e9d82d6067a433c4b110cd14161eb85049d3729c46108c9e852b01ac14a4e99896226ba1e7c3cf07f53a5e05e84d297d32fa42f64e95819a11ca749c35314f53a461a88a7a9d1f176c4df4e8d8596167a662c16519892d9e7328dc916cd3a2e2b58e508db3067c36c81a28a1f088c2874e898596185a743c2eb0bb20c7246fc5d511bd3a1628e8e269d07115426947938f2612c43cc4e8188ca119c4514e7f8266308e6118d53034539f609f8221062939ee09984909cf312c44604e75896222f2516ce75145939de0e0819e915b152c4564e75896212ac45a4e73817a1332738c4b10956241a737c2cb073528a62568a289cdb175c2ec8914989b048c62681d69cd712c450b4e698962284a6c4c1d1076130b60998d888b7f179411f84e90a5d11f623e85bf185938be71785fc9bef1c3c231854b1bed399e09083030d221c4c5f14dcb9b963092732c5730a7e1672731c5330a5e397e22d83f2962b119c2a58b15184930b661684909c8b21dc25688689c7f246c25689089c7338ec3e08bdc9c6f082c2a28e358ba638ae6128bf10e1216f471f49f5896212ac4fa4a2b896621724fbc9f7095a12ac50049f7945612c44fb44f58bca13d42e74e23898a12ec50c4a2d916e27e625688c8932f265c25584b113f1265e50184ad1459261e4c38989095a265a4c3c4ab0962261a710c9fb095a2892709c3d70921384627782150a15382e258882a9bc716ec59d4ddd9bba2084258882e9bbb12d42598a009b8f038c720481b9b8e12c4259881a9bb7376c4c484b51005376e25884b31001371e4fd84b51051208e4118a03096a20c2411c4b10966208a505ca390962282a6ddcdbb1b8722dc25a87d89b7712c425987d49b43120c02c80570921367e2b583d28c2f185c2f54d1d86f634726c4c1e70349356e17587011b0134ee2498acc8a3f0f9c2a1851f0bd91bae37587068a3f1c3c376851e9a6f082c648c4e30baa3242691c2e3076532de65b85b699cb082c61dcc3b17c132561758c9499ab014c0504cb98416327e1758300991b081c7284c85889230fa639c2c70525312e29d8e10932b175c4ca4c3b85d6327a557c365155d30ce0b6880e983f1a7c5fcc5d31aed2fce1b98dc68f3700643cd478d80321e325f5c1d317cf0dec6e34bc982d60d7a5e3c2db05352ebe2ef837b0bf92e9e0ef80d09737307c68f4b6d86ea309460d8d1e96d3303c6198c2487a70f4c5f54aab8a7e2c74555872096cf14fc7084b4d984217f259fc54b0bd12cf62b9853f071d2cee64f85ee965b15142cf4b1d8bb615cc2fd4b1781ce3352586c2dd05352c061af8c1f19351c6e38d85ec955f0b6414d4aad963a2f82555c70b18492aa62b98ddc954f06f40684aa586ea315a3aac0190ea92a86409854510212a7e10e850a953b119c2d04a9b81c2388254cc5df18750e4e29d839282c3035c0b04a978bb6397a54ac0e11c552a1e0308de2950b03846e1470383721c0a2bfc4470afd1a9e15686a693c314ec4f04a8381b62c32540c2b71bb529fe0e184d294fb036c69d471981ca1c6238bc0e30e2d1c5621f87148e0b0aac3824643886e190a320c1c90c8129ee1b58da094ef010453e4a7586c6367a539c2c31b7529c61bd8c26813f03bc04f4a6d8ad635e2535c5671b1112760e4849c94d30aec5f94a6794b21e1a532c51d0c152966040808306bd292615f80d093c711646b747578eba12c43ab46398c7200040078d5893bb356c11749db8b9614ca4ecc4eb0ace142a3e1c5a11b9217ba3ddcc5100e11ede13a86ca8c17356c30545b583ea16d23d4c5470a82152c524479d8a72151c2a289e28e9727744ed89d8893b047424e472b83e20ab4115472989061292393c4f500691bfe2e98be70bf519761e18bf88c870ef421184168c83115430ec49f09a116ae0fb8242872717542718e130bd5032628e8e228033019c03280190726032405b85ab0c3a11cc532461d8032299a2d5c067080a101c7188b3e832318742fd41618082197202dc19103ad00661c98161154a190c00c805b02ca29cc0b08393154a190c00c805b0192031454b87a9092638d202dce3100b50ffe24b84cc80b70594080806900ca2aa453f8a71087e0f040d5805b0292194436083ef0a2e2ab202dc065092638e455540198c862a940b2816102020e4c09080c9016e01a40328027003238c421085ab14fe) (q (ReplayFast.packedGroup 6 0xbc41ac4e3189e238c2089c10f022612926a2c3451a893cae2c18d5e9e530ab41184a65888e2992793c0d500e13c8e22683f88d572f6c1b986aa9e3b0f642804e019c5a38026e4cdc90b413c4627585671e2109be2c7826f0ab93c467728cf69c570d9c0d04201840209c21e4c3c907c1369e100847a998f331c1674b23835a2c8a6bcc3c1087e0faa653c01d194d0d6e178835a995307240bd4671957e2ae43388abc994f00c41f04c95806600c417e83c6982b06ac654814690cb020c14f82751881202e40a880d0976202a414cd7507d600560078015188917ee2b58d8e8aef159c788432180be0184190447f8ada329a00bc64b002e11fc76d44bf8aee12fc2fd47c182720c5a284c871105221c443285d70f8220d442b85490a8621ac436856b09d23a2c1038c95107e0b94284482f858616aa401c43708d51f0643887c1105e200a5f8c37b13512cb611e8394905f0884745882990de152c42b47c18f8221b2401c86b0a92215a3e0c54310ad1ce609f8da68b6315cc29f8dfa886316743e08500833306642b38803033210c44148565105a20bc2a285b10ad21f3a2d8c82f184a1c2434e85d31c561f6460a82270b9a1fdc3f5837f191e395c0b58499096e16c2218c803040e159c414882f0ba615944168dcf0a8a15a43e788191c561f641a7821f014210c45824737847e179439ac4f10a5d16c62528826882316142ae43cb83c60ece1c483b085d310442f4422786c63c720ccc7f7033220a479187090d1635e410382211e4d06664018f2d105e174c791870717ca1c3c30c87090dca1cdc39a83b3105a089c3e78e2b0fb20d3c1b182e90b3a390c2fe8b2d087606ec1b882c705920b341d886370c5a1fdc6fd87eb1e3a3c7c10381990a06368c6e784e710563114022823f15e10c3e20f84a285d320bc2e98f2d076620b43e78e2b0fb20ba41a78f230e121a742b88573105613c42ae87f704ca29a41ac837106fe1fac17985e506750ba62de82e917e1089e40183b3105a3cb441785d31e461c1c3498be50e121a7434587390f3209cc1b282d90b622abc149826504da1fdc794838f1552347c2b8882b0fb213c46af834f061e351418b82e90b8e0bdc3f58051063a00d411383cb0a6d3ca640187370e6a0dfc1c083830fd60d247948573105608fc12d4f298e0e2f9438786190b3a390c78d8b2c8b63081c10c8f2887670b8c3028f2d105e174c791870717ca16c42b885fd06e20ecc3e78e2b0fb20d3c79543b385c618141b283b306921fac6fd87f69e5b20bc79688290a761514415882d1c0b18141718e049e5b3c8c384868b1af2081c1108f289e570d8c1d94f298fee3c9e64d87d89e4b14fc6124f23985620ba790c34b03ce0ec278fc343185d3c761a18d449e37039c21d8c409e33016476f4f17837a05ea679c0e719e5334e02e8cd29e0700ec081818501ba05c478180708fe303d403281cf0fe13c5621f83c107d10e9e08181a902e1080e13882030ab50e7e1d3839f0bed34560dc8d149e2703d45e24f1189d61572784c06700ca3c22787c5d7186d3c361b38f0a9833177460c8c9c9c2b0bc470a4495869a0ce2240c1010902125263ac44703e231d2785c6051b353c260f3813302d13c1e176835a9e0b05ac647479980321e626e4cdc90bd53b665c28ec389262e2a307c2ed0c1d3af634582ed08fa183a6ecc70907ae3762395c2f106e60c72309c1f10c261caa718c5651db137f61b58ebc9ab302146fe4c6780be319a306c0810c1931d628e8c75019130a60d58eda952b102c01f80708def2a542028c0b0dee004c0018d58809b01346144dd98dca141a187c369061d35f61038506961b15ac285479b9afa17aa3c6c2b91bb11df604b8b0c8eab15745348536813f15ac04f836b0442142c2e58d7a829b053419f46018b8a171c08f42d785ae161c2d9409f8ad6027c10e8d788a1f13a4284c5e5047e398a172c4ed07ba142204fc50f05ca15ac70886010be616c42db8e5d09d63b0404f8e3101f214245fd8edf091e05dc0ce46018ad635fc77e86008a1f15ac1ef850e8c0315ac27585090a160f741ef8207042a367c2418601006a123c7614205846e0812172c2d705ca0b8c2b584eb0a12142c1ef8d53040e08546cf8ed50906107478286018eaa1e3400c879b0c021df2782cd4f1dbe03442478eb302ee070c0ce4f038caa1882780c5270b9d35fe1b38d7e9dff120c24386989dfb04cc6ff4efb837a1a6277cc4730b6536c61798db0969b0dd45a68c9a9def0f9c5114ef584ea0e6a779c3dd090a1242778cef112be12b44a74ef189563b76258894c9db3160c2ae4aa584ea347a300c37517362a9464d826502d61a242ae84a517ca15c425b86009b3f3b5476c8d9f03f23b72777c85109622152773ca691dcd3b7e0468ede9ddb17cc2d84eeb86ea0d6a774c44f09a53b9e60485309d6705dc7594ee585660ae42ae4ee384fe157274ac2b304e12a0e05c8e94808b01145414ee1838e1a6276fc3c500693b7606782709db704040a44ed989d615ac2ae85610b0a367e6cf84209ce702e4739476389261d8a76bc37507393b56275856b14d615840fc8ec09da705d42524e5d8b6e39742d84def8ba637bc6154ed18bca2fa42e74ecf86ea238a766c03b00e13b2e2b58ec114d53b2619f8ec78232173a762c403081e2a2a761c1770db1) (ReplayFast.packedGroup 6 0xac43388ab7037a070c55a8acd08921b2c01e8ab9048a351c06f8abe8d97070c56684490562017c0d38c3d01be1a161258abe8ce30edc56740c598be073c5668449038e2ad404081a7019a295c06e80c50ec50ede12583b68c73316c55a43b78d0a2b4452b80dd1586069c06680cb157e0a8c1cc8717063231bc1db86871ac61b2c16982730b2629a42c88abd0a520d5c5638671156a18e40e48acc8e2f295c5618399054603747b68ab9007a331c13a8abd17da2f6456385110aae35a4564468594ae0374561824b157e165c38b86851eda188c6618ab88497092c560463981ba069c2038493088a18e41518245157d38362cb82d29a8f02040d38d47197d1d8e3b18ec7158d031606680b9018a0aac15882a5157a2b0c55f8e0d0396092c0b44ec7810232fc01f8db79ade2b1269dc05d055e1454693cc4515631b8c0028ab0846701ac3cf80d11b6e0a7416082b7157a2aec55f81f5046608b433786a91a4d33ce157843508b211342298581159a2b2c564840f01c233cc260846e879f038466941f383fe2af40fb8ab9005600941e7852903e634ec56343cf83fe2af40fb8ab9006600ac0128e1f158e124c566845d041e073c1e78a7f1f3a03f270dc2ab15a20a7c55f81f3079d16ae20380b1014e0a74034879f0782386c2888bd9048616ac55e802f15720a7c01e8abf00e2187c35b83e91c662acc24983cf041e2b32719c1cb02a1386e0538d691a8f00f47d349dd880e145c4ee4cff828e06ac0b28ab699b703dc67f4c89849a3e1455f4c5f849e2b02608c40d07f70fec1e18ac484671e7c28b8515158e336c5684011836e017c18d8c1118f2320c334801104653046005800d1c652c5e2cc80e7053a0b0415e8abb157a3dcc55c861518223dfa542c2330c9a386a2a6c599162d13fe5598333158507ce0418529158e018c56780d3017a02e405d80b503e6295c07a80f11f462b2c55b8abf0872166c14f82751f3230fa0f9c529158e2b3c069803d080e01c430f8c8903e636bc55f41f381f62b2c0f98439087a2b1c2948ad083e703dc55b80fb1596034c05e80b9007a144404181f3158e2a1427f82a905562b0c56885230a4e15347da8ab28a9b0ccc0a881171d8d13fe02e8c5f0dc62acc0d481ad156a2b0c1998daa83e703ec56580bd007a2b3c2078f890a22081c30f862718b21bbc0f98abb0a522b44567840f0b2a15346b784fe83e707cc153822c989f313c03843cf81f62b2c7d780d301e6295c07b8ab71a8e2aec04180bd01763edc5638fb10486317c1548ac3065e0cd41e74fb781ee2adc0798a5701f62b2c06980bd01721bdc7dac4931f67134c5664fb1806602f41fd4faf886e10e45648d99158d351e0d582a71a8e338418c8fad95823eae6508ac299830a7c13a8cc1198d3e462498f8c82ab06e40d78ab3156e05547c88a5697ff10ec5ff4fa99a722b027d3cac1048e2ae27d2c25515713e8e03280f301a13e860c1817a9f3f020c1548c7899c70a841538abf19c62af27cec45109a536ce1e38db29f372b041958ab29f3306ac7cbc15915653e562018ace9f27145c5674f919f062afc073803d00e2187c35b8f6b15a2117422b8acd15923c54249815715653e3e01e8f889f1b05445594d3b841e34ea3f8c4450fe22b327c5c01104553e26070807084af095c5604f8781ce166c2374f858afe2b3a7c1c4051f03058c52b4f7f84ea0b427bec3cf158d3dee0de8ab6864f0c9c5604e5b8106396a7bccabd1b4a2ad27b9cf751ee53dde0b38ac09eeb039c157840514c91fc621f843915922b2c04687f09ee7295c12ac25515813dc66048ac68f67000400687b29edf30245644cf3810a10dc039457f8b320a940738403087215fc36386cf19e53dae55f82a501ce10145328abb1ed63db61238ac09ed72afc20285990872039c55c803d00e218a436b8cf399e612c42374f6982b62b027b3c51d0776111c1f74f6586da025c0d24d9d826636727b1c92b134e0dcc4b94f619ec223d41bf89349ec30dec1ba88ea9ebf16ac1314f5d97c224aa7adc8f306fe24ca7acc0dd03a92c6e1b785f6884f3d6458d842715953d662168423159133e60708cf910053d5e07186829007108c4014f519ea20a626a4c1b11816317433081491a9205c2652cca508d51cd62c187348027004c1f44ecf86ea0dec47444d189a2353c0684e8f86f63b3a3f4c905096a1fa2667c9d7096226da3f2c5dd1d1d18c647b84b50fc905be084862f0c5618c432586530cc2316c667816e9eab29bc0b84c1b842a27623d7c3471b191e865f08c1b17b51e7e6a787af0f4212ac3cf47af895a12c43d74f51803600ac7a84f5386d637fe09f8dfe9c0338045384f5185b608927a7c5c70b9614b24edc5c713b513fe55c84ff15893d3606080bf0721381e06180c1011a022c703402d805a006c1f04f4b83e20ab46224f499a5e157a7a3c23f05b60d3412d4f45843237f2654c4a91952128a7a1c89312ae30ec4724f41896212d43fb4f3f811602346924c05893e301279ec1f1045d31ee2ec8c7b193d33b62de8300906333b478a4199833220c279dc0f705353ce60708a949e6f109454d4f358bb21e6a799c78d0b5d34662b484f10ab931ce1b98bdb07360994639401f803e34623c6c45d0f193cc622e84551abd3cbe2fa81a0998f331c6614c4d820206ac6264f2d86fe)))) (q (q (ReplayFast.packedGroup 6 0x14ac2888f69156606c404080c5158e029c560824f0c22295a296c6011e9e14b42e4811e818b3da4559805f014e1d8c5428511181a031455d852915a22b3c6458ab5010206c465e863d0d0e1b7c6378ac304962afc2cb8d4706f61602637ca85018a2aec11e8c6e997b2a140628abb047a008c014807301a60524068844d1595322e08d811d023103167b48ab30062322c0dc80c51599322e0538c0d150a14447b48ab30ec60c6c5618c1518df1d8c18c839580e60e5260ac2b7057a2afc55e80df1cb53036018843507e5301e7b48ab3004600a40398c0701f62b0c673831b15752ffe0538bd9157a020c6694a8580620fda3b1c76308b22b347b48ab3086a06e42268acb029203fc05384531592021463346a78d4e2b42326c64d0b6929ce1258aba9053195c33481f50f770c6c11547b781be14747208fa48ec700c41f9470d978a2b2a353c233159d18e656485111b3116a67c18a6514ad14ae011802900e6034c0a480d108a22b2a292c07309a50b762898ace8233149429585ce814f00bc14e82dd0b522b443538243014e2acc08b81190985029e14e85a915a200bc16e86a70486163431c8ac701fe029c37bc0730e4a3eca053c029053a008c03985a915a200bc16e86a7048616340688acf0a2218e456380b1014e194460586c10c4a1aa420186711f651aa656580f514ae101c03b46a785ba092c55f82a318dd18e616e86390b522b4231cc0310c7116a62d482dc8c7314a470f45a9854a1a12291c14b181a3c52261c5231e010b7655d82a1157e01cc014829d09860ab4561802301a20a9c55e802f08f60b746c144c380462aec2618acb054e2af41508abf055a2b0c1578ad1014e0a7407f807308ba2b341ca8d0f07220c6417d8ab7072e0e842aa84db1d920cdc60a8ab289870abc568807308a2338a200c1af17fd00ae28a82af045a19bc36b86a919e5009601780731f1a1444012823915750096012814903de00ac03982af0802020c0428abd15920acc0fc845315723e8c52b822d18b2187c6614401855e10f40a481ef188900960158025037206ac0db8acd156e2b0c22c8a80876f0abc249851d15090dde0db805f0292187c00586e3055a0a8c3428aba859f144429486f3158d095e01e81f3848a2ae20dec43d056231e20d3c2b91915031622c83f280eb31242da4073818a01cc03a8acb0153103c567407380ea2b2c0398437159202a47b8407380e603167bb8a5680e701d45658149018a2aec03980810002002c55a81c5038e2acc56187bb1aa901ce0de8ab700ea2b2c0a48257018a2aec0d381f300e62b341568ac30396071c5598ab51b6a01dc31281891a9106f603a8acb0292095c0628abb034e058c0de81c114ae2ad45618081055a01ca0a4c0e101ca052212bc51104ad096e23486d10d92106212bc0a9158e03341fc41bf8106021455e8557159102a60628abb01522acc0e58ac3055a01d456581bf156e039412b8a57080a10e4305851d15a201d456580a9156606fc55b80e5038a2ad404081a7018a2aec03081cb15860ab40e68acd04ae295c2028bff0b26033406585110b21095e0548f9684ab0ff469540a980ea2b2c21c80c51576069c0548ab701ca09542498acd039e07245618ab51b6a0ab418d808118cd095603a8acb01522adc0728439018a2aec03081a704ae2b0c0e38ab50102096c12a8c7918ee3e541f64255818a2aec1508abf00ea2b2c0548ab70872039437b825484b703147c98aba84af01d456580a9156e10e407280c515760ab47c98010815301d45658439018a2aec0b181bd0386070452b8ab5159a2b0c07084930e1901d60548abf00ea095612b8a568153031403a8a5704aa0b1c0b3825a80eb2b3c0628abb0152037455b81bf037a07045598ab515860c6c31c86a70c9e302c0028c490c4a01d42888f28815302a40628abb034e0b3c5638517080e20a41568ac30802314403b42cf98122b2404280c5157607cc56680a9034e34ec56882cf197a330c0378ac5157200142678511188a389c1538abf065709fc55e42cf818a2aec03081a7019a02e430f8de505422afc2d48478815302a40f98acd088a2b1c2208f6e83e7031455d81a7039a073c5598ce11585031634280c501bf038c06f81499f022ada062cd63034e2b04127824714ae2b3c55c805d198e1d8c3138acd0d0e052456182a31bca2b240628ab3037e2adc1cc87b71a8e2af42ab8ad0818b2b04127814915860a8c52b8cc70c4e1a1c5678763159a188c02e832b048e2ae46b186530c8e03141db8ad1156e06f41bb8db5059e1c9413a8ac717da2af20a4cd630c8e0cac0d381cb038e10045598db5158e03140a48ad103e629ca1bbc1a7037e06f40e0863915662ad46da8ac306ee0dcc0a4808102e6130c63c4401834e072c0e381cf156636d42008acc9ac7187c66386ca9a8f0a947064cc7959e1a1406680df1ac201dc562840718bf35bc563432b9eda0caa03ac06f00ea0384206840715962b142678ac686572ae419586848c7306fc0de86388657317c52b803d0632037c037861f0c8e331c560832b159e2acc13c83b71ef62ad2663c1cb038e18e631c8ab298df0c9c5614763839a073c0e18ab3076e2ada221c44708863dbc563467189260fb2062c6710382031455b46cb98be295a338cc5f0d96020455a81bd0ce22ada365ca571586) (q (ReplayFast.packedGroup 6 0x31aa08ec0cf049e047c5668f69156603fc052814901be2b2c55f8c0702961924364811c849f001c55d811f159a03145638073049e052406f817315962afc0678c0705720acc2668ad1157a14742da8e4f0239093e0628ac71ed22acc0038abb023e2b340648ab501fe008c014824f0356051455b816307de295c1ca8ad1159214741e083571aca2b2c37986bd181633fc5604357819e29fa127c0071576031456383ff1586093c15b82bd058a2afc55e8ad1010607d4742424f86ae001c55d824f06320ffc56180c5158e3e4c0038abb01922ad47b48ab300be029c0178e5b188a2af40f8847b1b4a2ae413f8273072e310455f424f818a2b1c003824f15750ffe0628ac71ed22acc0038abb0636093e1278ad1037e3e4c05380070cca2aea127c24f000e2aec0628ac7014e14743328357823e2b340648ab5004600a403980851592115424f8e7301a1093e08f8acd01922ad403980cf049e021430e8ac8849f001c55d8f691566017c0538c790cd2093c56882bf18862af2127c0c5158e029c28e8230800f047c566800705762af404180a7056a2afc06f8f691566017c1608ac3036e18fc336811d019e01cc26a411d81922ad40628ac7092e127c38a8ac8800f093c08f8acd02e6032455a811d02363da455980a701fe00bc0038a5702c62adc0d5835715a2130c0df82430632319a1abc0c519122b1a003c0c5158e3da4559824f023e2b340b980a701fe00bc1ab8007035606dc55b8ac307de2b446878f6a87df117453f439588aa30121abc11f159a032455a8031010a2b2422a82dd893e1082003c05f18ce18fc65f83190d82001c12185110de5093e08f8acd02e6032455a80c5158e3da4559805f014e008c0148073159635942278ab701a206ac266849f15920214371861f0d522b3a0b9c023005201cc069814901a2113c565411f82e62aec08f80df0d09047e0648ab5049e0b7418c8c99157a020c08f42dd82e62aec12782c11ed22acc0dc80c5158e124c0648ab5023a046c05380ff005e345432886c105ba320c0418085001e2af456483ef0a22090c2ac83350b9d0b760628ac70a560b72127c173157603145638023005201cc127835701a6052406f8acb157e069c15a82dd95a20b7429643579586031456380ff1ed22acc12781b90926029c64181bf15a217e43d6424f82e62aec7b48ab3037203145638493014e0c641258abf1582037c127824706ae295c55c803d00e218a45ff8cd30d8214447254357849e2b3c2038a5682e70d5c55f80c5158e0e54568851d07fe3da4559807302e614b418c86f687ff03145638f69156603fc15982b7157a2b0c18d864d1a290e560df8357157e0ae4295811e86af037c0b9cf69156606e40628ac70926029c00a851d15a206fc08fcf691566029c0dc80c5158e124c07f86ba802b35d400a83ee819305cc0648ad1023e2aec7b48ab3036202040628ac7014e03fc011802900e60ae4295835701a203ec56584391582319c18c831b1f550d5e0648ad11ed22acc0d88081018a2b1c02f80a7086a115c22e84510c7e2b245668acb0d820f042498f9507d105ce7b48ab3023e2aec1ab831b15860c6455f817307290d5e55f8173023e2aec0628ac71ed22acc011802900e60d5c56183ff086a10e43f880d11b8a295c37a8ab687ff2afc06f86de876f1174269435782e6037c08f8abb0dbe03145638f691566008c0148073086a10e40688acb01ea371452b8a5f156d05ce06f80c915a2047c55d8f69156606c40628ac7014e03fc03982c5057e2b0c55e831b06ae20a436f8173088a125c6408acc8193047c55d8f69156606c40628ac7014e147422380c9076e2afc06f86110636305456143b78192033c0628ac7023e2aec7b48ab3036203fc03982b3056e2af456181f506ae0c6c1db8705159a199c32a83ff02e503260628ac7023e2aec28e8f69156601cc30080c901be14b455f86f786363ea456140c9818a2b1c223811f15763da455981b10102017c053863d18921bdc55f87b701922ac452b46f79ed22acc08f8abb1582031456384470362029c040805f0c7a312428e82511c4a2ae2308c0c5158e111c7b48ab30362029c040811f157614743324601818a2b1c223811f157614747b48ab30362020405383190cca14b60628ac71ed22acc07f8023005201cc069814901a22b2c227844b159a1c0c564411f818a2b1c7b48ab301fe008c014802f00e614b408f80d30292037c5658abf056a339c0d38cf70486112c5688acd06322b2456785130e05047e0b5852d023e3da455981b10102031456380a70c022b44560824f159e295c28986108c0302047b48ab30362029c02f816b0a5a047c0598c0b01fe00bc16182430632051a08fc0c5158e3da40118029005e01cc21a8447088a2b4456682c30486034417d811f091639ca296c16b1ed203142968763159605ac30082c10e2e3da455980c5158e03fc011802900e6114456780d10d52187c32386f68ec708fc1258abf02d6180416087171ed22acc0d88081018a2b1c02f80a7087218f43438acf0b3634441694717818a3da4295852c8c03180456746df9ed22acc04081b101fe029c633460182d603145638f691566008c01480730a5a0b0c2958601086a10e40688acb1b8a1aa407d80f5156e187c55f864718b60c6438b46019ed203140b5852d0586) (ReplayFast.packedGroup 6 0x3da45598ac3036e00440698f7719c2295a008c0c7158e037c0088459018a2b32008c0c7158e037c0128ab3036e2b0c008807303622ad4044806b03722b3410786a6804b052c5658011018e2b1c012806715760a847bb8a57000e01cc0a8831902aa187c62c822b046200142888d9907ea2b240158ac482ab052c56580c7158e3ddc52b8f391b6d037e0a58acb0022031c563802500ce2aec1508f7714ae037c0aa8ac5007e102c66987b3010a18e20aac0c7158e0f0c0638ac707e6031c5638453159202141fb851102b5052e00880c7158e01ac012806715760a847bb8a5701be0174039844d02962b3c3cf80d1057e2af4041815518f2396c31185111ac2133c56241558296031c563806b089a01cc3cf80d1058a05520a5c14b159d05ce0d58ab682b70044012806715760a847bb8a5701be0174693414b82962b240428ad1018e2b1c2268011004a019c55d82a11eee295c06f805d00e6165c28a8233158605546ac8d730cca0dec3408d4682ab2b0c226807303763eca0a5c0c71ee1004621a80c7158e01ac039844315a20044566843b08822b2c5648c6d1b32162c23c40c7818e3ddc52b802501be019c55d82a11f260af45674149889e29fa063c445159a031c386411f888a03fe0088acc818f00940338abb05423ddc52b80df080a10e47c9860a80cf019c15d8abd05862b4401280df159e165c7b686831571019e034807300ce2b2c6368ac901fe031c56340ff80ce2b2c0348073089a03fa063c067159601a403980c7159a113c07fc79f01a1031e0338acb00d22b3c0128f7714ae01cc3cf80d108a22b4428982a518d203160638ac080cf01a401282c71eee295c0398acf0f3e103c06880c502e62b1c2bf8ad102aa117422b8243159a2b2418c814b1f36124c2918f1500061b043148066818b3ddc52b8acf004a037c003807301fe2b1c294845908a62b445668ac9047e08e40a880c5023d03fe012857f0b1a2b42063c15b018b06e45594025804a2afa033c4051f1100960128ace8057117c2058427077a00a67c4861f0d661062012ca73004a1e7c03985150a2e2b4456382b905290096012806700d22acc55d802900561dcc18d8fac805700947bb8a5700d62b1c2038069157603fc18c802b1572094456040299eee295c012806b158e101c0348abb00ce03fc4ed80290632179419f8251157200ae79e803d189d00a656080250052031c0398d3880533ddc52b80691576019c07f8ab3158606dc670402580522b443cf8f7714ae01cc0f88025157614c4015863501a22af406282b701061854561866918b2187c03b8f7714ae103456289e308862a1c566402583e200a4568879f1eee295c0398ce7004a2b1c1228ab901fe093a012c2b50f3e001c03986fd08b2114c1f88acb159a2b240a4803703fa09040124149810a3ddc52b82b50f3e01cc37e8acb081e16540a4805d1f1233e43148623158a1b5c38c8ab7091a04640ab8ab3037206f456183a5065e0e2a0f8c1f114e5093e7bb8a57080e00f421a800700e635a40388ac90c3e115435b8acd07da19c47cd8f9083e300a4568879f1eee295c03982af005618d40688abd018a185462c861f03e22b1c22382bc83e33ddc52b8c111eee295c038803f07f500ae157879f1eee295c03980cf086a093c15e8ac70dfa2b2c2ca802b03ea2af413f81f115710af6203860a849f3ddc07f8a5680531e7c7bb8a5700e600a415c8acb01a2052422d8457158e2b2466b86bf189235a401e8ab9048a2aec30a832a837f0a9463c41a788720ff466f4155858e2b4422b8ac908ba2b340428063029210d40fb81ff15722af414f81550c7a19e46d74173957e166c06f817303ee07fc55c8683157905ce2298ac908b22b3422d8ad101be001c121814b0d96047e207811e829706e40dd84fe823f017404282a5086a15346698dcd006e0f0c0fe411d93c602a45628d99007e2b24567824b157e166c67c40ff81ba2adc064c165158103160a48acb01a634c2053c4071b5901d60d78de4805303ec0d3402399c22aea008c4350a49001e01880c5158e032455a8007086a111421f811d1599001e0648ab51ed22acc05380ff004600a4039811f159a093c008807515a206fc22e80d1000e2b2c6e28d01156e0f9455f40078022047c5668173049e001c55d80c5158e3da455980a702962adc0d58f930029052e008811f159a05cc0628ac702c63e0c52b814b0d8218a403b414b818a2b1c7c1807515a2047c566824f08ba032455a80311e2a047616e8ac880eb004408f8acd0046032455a8075157e340456580c5158e001c55d851d02e6093c7b48ab3014e00540d58ab702c616a203ac0c5158e001c55d851d023e2b340088173049e3da455980a7004600a400a81ab156e058c6b28a571eea2b2a008c24f000e2aec0628ac71ed22acc053811d00ea0d5c568851d00222b0c15b82bd157e2af458b8615159619bc3608de91ece2b245fd8ac480eb033c12780071576047c56680c5158e3da455980ff014a052406f8acb157e301c15c82b302962b4455e864f0a3a01d21abc24f000e2aec7b48ab3014e03fc16282bf15862af40db831b19dd047612780071576047c56680c9156a3da455980a701fe127c5648085023a0d5c56882c5158606dc66e435781922ad408f8acd093e2b2424b824f000e2aec0628ac70a3a))) (q (ReplayFast.packedGroup 6 0x24cc1b38e9103ce225c0d2808f00aa253c055809f14d625ac20a8463086502ae4b383e119ca107c42685690ab502a604d806f03060bc41bf80a9185637c438d8709028a050c262868b0d3a02ac4648f0f1e0e326c0b8804714dd02a62e2806f013630ac384869d0151031e0718c3e818b3cb464782670cb205c2055c5c71d2502a6647837f02d6362c38d409b80de179404d8c250e121b9405489210156210c59d888d016f0dac2e385c5027e124418a83d71af902c62b48d19052615c46a540ab8bca01bc04d8c250e121a7448a856917ee02ac30288f31c6209944748ecf06ba395c0b584b7098a1ca448d40ab8bca15a45fb89250c0e179447d806f0136309438786190e121a7405585710b3a118c48440ab86da17942e38d1911d209940998e9103ce22345e4819e815300ac2f2809f00de026c612870f0c32210c49288fb121211c42318bbd17ba0d54479409b8bca02a404d8920815317942a488fa813723ec04f854b124901ce757816880df01cc46c836b00de171c73e407380de159c2f2892905d6174403785ed0e121a2c646830080df28e450d8be30e121b942e285c70bca24a44cb806f11b20dac09f8315040e12441eb85070a92275a037ca1b00de12441eb8be30e121c4c372868b0d3a1ac40398a4319ca1514442850706da081c2b485f70c0e0b64149826512de0d7c0b584a5033e12a422a8a7e80e73394442836d0ada17dc64f8605040e268c639896e80df0bac7338a1a80d7152428340678e7a1e6201ec0ef013500de2e585c3067500ae2b7821d1ca1009621d81bb0dc5008e07181be802303946a0400f86c63c7a005c74b13c21e744f3400780aa3b7a002c59108ae1582001c00300162aec0028ac305461a12002c00b1576092c003831900162aec7bb8a5700062afc152829f000a2b4455e8ac7159e2f642d585271c522b22003c00b15763da45598f7714ae0324001801101a6001c0118abf053e0a8c0028abd15862b1c56781ff080e01dc007861f19962ad2011c00b1576000c7b48ab30022008c55e8e1b03e5008e0118ac300162aec7b48ab31eee295c064801101a6001c0ff800f156a095c13c4023802203ec565800b15763da45598f7714ae000c05880af01a6095c037861f06ee391a007cddf1eca11ea005cac100060ab456182a1157e32840018acf1eee295c00880d300162ae4661861f18b20ab456180b1017a0c6419483231e7a27742888f7c8017000c1508251157d001600182a315860a7c55e82a515a20a8455d832717d9000e00180051592047c7b84005888203fa001cf691566000c0b980031ed22acc0dc8acd001e001455d800b00460094197802b158e00446e28f7714ae3dac1f78ad0805700446e28f69156606e456681b1156a3ddc52b811d1ace0462012c01100063da455981b1156a003c0028abb0016008c55f80d301763ddc52b800700e6009455e8cc11f4d00966ef81e91b49000e00780051576002c0118abf1ed22acc00880d31eee295c02e8c3d006e000c01f803d18ce2b1455c831900d5002e7b48ab30022034c05d8f7714ae001c0398083010202ac000800b157a2ad403781ff1bbe187c23d86470ad2051c7b2839f1a1900160078f69156600440698f7714ae00ac1cb80050c4a019c3308ab703563d6425981da800b00440698f7714ae01bc01280010009019e1d18ac08057003c00880bb00e60e42012c0111ed22acc0d58ab71b8a06e456680d31eee295c54a8077158a3e0c4f18ac6800b009455f8f691566004406980bd1eee295c02e86e318f230f45cf861f0cd2001403b822d07ce14441fc8ac6804b003c7b48ab30022034c7bb8a5701ee2adc0d58c5315820c641d08023010602047bc40239ed22acc00880f7156e06ac07d8acb01a602f47bb8a5700ba1b8c61e861f007e01dc562840518bd003e7b48ab30022034c7bb8a57158606dc01186850022034c7bb8a571ed22acc56181b7004600947b48ab3158606dc7bb8a5700ba0044069800f0dc6187c0158ac500ce00dc01e8ab900d707dc00880bb016e02d47bb8a57000e090c28880351dbe0f0c5648ac718d22b3a033cf6915662b0c0db8f7714ae017400880d3001e30f2015cf7714ae00fc015400f95863da45598001001a003c55c802b0c3e31643dd8f6d157500ae00880d31eee01bc52b400f858e3ddc103825d00222b0c012802b156e371407c8f7714ae020c55e800f00020b1c0698bd90a222b3c2cd840f00e2187c31386b70d8e1a1c37782cf05a6153c56885b30b022f9c3ba402b9eee295c0408ab50002001c0398fa1196900967b48ab3158606dc00880d3016e3ddc52b80070632009455d802b010602140058abd159207fc0338ac51e322ae40a38c511985019e015800b00020c647b48ab3036e00440698f7714ae019c55f80fb1596102c6f5807080cf00ac0408ab501062af400583191ed22acc0088f7714ae001c03980671b8a2adc1cc8fa11955019e00880d300ce189c3438acf0b360b441398a6880cf3ddc79c8a5680570c647b48ab3036e00440698f7714ae01743718c790c3e196c325806700563ce456240679ed22acc0db80111eee295c00380731596371407d8ab7157e316c1cc8ab51f423d62015cf69156606dc7bb8a570022034c05b80b5000e2b04192832d00562ae401e80a919a500ae0fb8db2804b) (q (ReplayFast.packedGroup 6 0x134600c84d08d07006467a468180323c4233cc0190f1919ce00c8ba68ce3006476f466f80323afa336c01917d1199600c8ea28c6b006431a466380322a0232cc0191ae1083e00c820e81a300640684035803200d2327c01917bd193660485368c7b081c557463b89e21d5231cc2650ab918464a085451289180647f8545120114361ef850d09210c3e00c8489061e00d22fcc4b1136117de00c8d04811f099404745d78ad217da2e2cefb034904a600c813b025116ae6fb8b3e8777151459d41dd87760f6a0ecc6051b2d02960ee80a503b10fa621c83e88a67173424843518ade2fda174c22113b10a4e1b98ef517b504761b6829280d302940384067827e0dac026c4910b9a0c4200cc0190f25009e1aa836314ea04741a88c2f0b9a171c2e582f7040e009c751804d05d23c243cc806700d214cc2eb85e90b8a16aa2ebc5d70bb21da22e2c7090dca384c28345ab89661cea299c2610a660b8c0054027823a0d542d58363185e087c2fc8601004e171431c861109b2151440d461186aa047410f85ab0c2118e61aa8363185e0b8c6c28bf903c6058c5968260804f0d542d5811d043e18046ee811d043e0d542d5860106c630bc01385d70bb21fa2013c11d043e0d542d58601004e081c1a885f9103617a46ec85d08b8b002c2e282e31d12058c130435186c604e41a88c2f0e6108062ad8561057e0802313c627127611944a2462788c2119c4aa46118c023772305c4b1127518061b1813906a230bc36c81e7034a09e66d582788bf30bd453a45c5848602ec06782c3056a3be2277c4ef03ee142a19ec089154d06fe044833d0b8a06fa223c5d7088d17465ef84908b8b173c244c48b091200d21e8c3d11b6111be21e859908dd066625884b50331170e0fa82a704cd16de2b484f904da15722dac5b5036206ac0db8b408b6b16d40d481b3164916d65918b1e8b570da43b744d989b2207c25989fe8a3f020433144cf8a3e133c3fe45a9897612e44e245a7935e12d44074125824a06722d1c083053e31e223cc0fb08f1162e041807f15f902a62e68485090e3a8c054452f8b8e172c2974587840e326a2c0c53d09c63c72102c26d09f208122bfc2fb0c7515661b9869b09a914c625985308a5712bc295454f9d1e25222a6cdf90bdd149e1ba85268a6312ac25888168a5b12c440e452b895a2062294c4570841149e1ce8ca3184914961328d188a47163c6af451f8fc2133e267880506fe1f8a27fcf41129e12cc3fa44f589661fe226cc4b1096a20b226ac37306b5133e1ba83730fdd074e0e98ed685530ab41548b7a89872f6412182c30aed12360c28ed688ff3d847b1447b86ea3c1a08bc1171c65116e1bf8c9c85d330241f980cf1cbe172c2e385cd05d1111e2ec85d31231110e25689ac85d3156c2b482010ac504de2a582e8824f049c09b8034886706a4781443183563d62213c1b5163110561b3877c882710fc3e2440d881e3e3a0edc60503b5095621c825487ff0d4c7a242df85be11fa1fdc0391e4d0e9e0c283a687970d2c1e543f58ace34d20c0c5651e5501960e28180809b019402643f19c8625da1f7c5651d810fb621e8ea08793175c28f43b785f213d21d2c9b9139a12f44e343a38ab6158422d8a4887433d7c130439981d635aa0cac0eb03290e4632586691f1635521bbc1f908f50d5e02a83c507c10b4615782d0868f3b5c6518c2a865f15b45fb432d8d2e0c720f4c36705c207a41dc432b86fe0bc460c43298bba0dd46568e2d0bfd0c9e0908e9c864b105421943238e560c563788bda860b0b0c13042dd8baa0e4c1eb8c4b0e123af438342d380fe017406a8e4c85a3111c28e8c86859f15842ad82bf0b2102de2b980b685833ccc2db42bd810619ca15dc85d0962215a15bc2c104850ace51587ca852b12dc394427999f605a207ec37101f909be72b84d91c2d052e105814a84bb082c372868b19da140a12bc37518561c6c38984d90d623b5a128c20b049f37e46154037806e14ba125c375193909166828d208473151c2a289ea8467073c1db422d8356075a10cc5a70b4617da0ffc2ed1cb107ce1b9837f130506862208dbc80a30684028819e83e30bcc6d88d2283b70d9472a41bf821e05f2005c00b0f5206fc2a48543148d06fe3d48a4d09f61ea4528417380d615245f7415b8a8a0e3a0aac3531bf9052e372868b060a140a0a1c56d04362f1a09acc9f18422eba08fc5871a5104761b18d9082330d8c11380571e3d03fe1798347026a0c4a07ec26506b103e61b6819e81df0da410c8d4481bf209c25a89f28193023422a8dd6816f14e427184308157159453583c90ab5026e1538e5a811f15c42bb406f813601bc2e885c7011e256c1bf80ab18561c24345869d1936230c1b5813f0622385466240ab8306081c05488c306fe0bc438d8df1186e06e402381011a2d02a61b58d7a811f02a42e28ef1015612dc75984a31da6171473d83c500de30ac38486e5127e04cc3c28799083a023c4b383e10a9201546d080b7112e2cec426836d0ad2069414d829905662e9a047c94f082a01bc2e28c2b0e1e186436187090d9a39ec1eb893f0f0a1e642e1809f07be159c4b584711dbe152c231826f0b42104c21980d1174e0b1c036808f01f902ae037809b015204cc2e28ef118561c1c5f287090d9a39ec1eb893f0b86171c0c88a710ae2) (ReplayFast.packedGroup 6 0x1dd67628a8f080e2eb23b9c7d5095a1f5a3b1c4b30ec51dbe61d8dba8ec712d4484435b86b6259a274c7ed096a242a120c5d30bf9031e0d780c6825b2284258889c80af02f4173405380a6015c0d2403789d2090401b812d0ec6143e28787698ace0b92096c22102591d8e3b1853f11591d8e457854311b913a6274854b0a7e00dc3b183dd0a1e27944ec8207049e250a3b1c3f5006d13a612080370f3e159c4ec83f505ca384410384e90ec6150c4f4824f12891d8e529824f12e91cee243852c825b04b42fa8d448a5b088c10a803489db088c4ec4339870e0ce2274c4e907be1a121c4c89706ea22821a5c5851c39053e1a58389029e0ce2096ce110f3e0d1417982210a160c4c276812c848300dc04f86f5048200dc04f85430a5a1cea3aac2e303b1090601b856b14ba3a2c02c84e90bca1e7c12046d9817a03340f6424185ca398c12086848c2330ac38986b10e121a741ba824f154a32b201bc6d90c22150c4e786d9141600dc36c825706b712c44a840378db200dc1ad474b89661f6a308c6d90c2225c436c86111496184401b89a514660dd43738a1c8e771cec415473d8962284239dc4b513f914b6259852c8db3184429d854913ca18442a4853b13a2250c2a4853b0c2200dc12b897e806f00dc78686d88e730d9c61647318a86292a38bc473068203ec1d8470d81723a5a382c05503491bde24185ce8de72304377c4b111b11a1632786848dbf17d477646d9903605062a486f4825b050409646a789a6072425446318ce604bc0b44611806e18362f2823f0e6915661ad899c8977120c2ac43039d4a234211cc1cf01a100de181853b0a8a00dc25d8a3a806f0c0c2a2854913a608fc4e08239069a00da300c3430e7114be73a88d4825b04b401a41f18bca08fc1a6814d01fe07c20a6c2fb02990c0e181852f0b4f12c450340378bca12f40c8871b0ae20dc401b452f8a5e12ea2accda11a0514be2a5823f0bca08e44de86e703e60dc42b8852f19d512ee2588a0c86b712c44c543478b2e0e6a07fc21f01fd0c0e4e7854b146907ce25e819083a702641f041898d960316062818903a607cc1a38c2b0e121c1c34e84bb0ab20dfc1ad813f02da1c3401383028ab31bbc25dcc2b0e0e1fcc54c813f10150d1e0c4871483e7062431841d3831207cc318871518561c6c1a387090e0e1c4c34e813f0d620d6c405816d12f6074c4e34347925e1fcc5f5893e8313062478680c486070dfc61587090d3a229c1278ce51a3e081c42d826505bd0a5620f855a831307cc14a8303068e06244be8c2b15321c1c25d813f12f5109e1d284bb098a26ea054cf53015106260c18188868f07cc14a8303127e1b9c49e43039292277c4c18be117e61c240e8869d06b604cc0b5819f01f20dac4318ce5116106261788be115322fc41a38df10e121c4c224869d0d623cb47758cad053e062214ac1f3120623ec37388f8818b0314365413f86fe2f9463f8c27096e04fc1ad418d9c02156425b813f82d61ca2062c427018a04fc55085450ded04fe21385a6818b109c09f86f3052a18c438a837f0e0a395c38484b70d3a0d6c0b587290e2e0dfc72b84b70e0a1c2434e835b02d61ca434582f1018a12bc0c68303114d0a564ef88fd11560dfc6388e5702d60a543864427884e184411c86010c1a15144e98c2b153212ac38484b713961a7478287288c1b0dfc4e786e71379109e0c1813f0c16109c36c8ccf06fe395c06284b7115e31c40b587290dbd03161bf82f10bb21c146fd8e570e121c1c2bc84b70d3a1a4c7968c8f063e0c740b581b5021207d439480c48b8b15c434e85251a3d109e4ef88fd11560dfc6388e5702d612dc39486a68313038c30640c59cae0d6c24c88a71c6e031209fc60b027e109c0c482390e622a842a2837f17c2171454c4731827e169a0c4c02703111c5640a84b5136d171638484b70d3a0d6c0b5816d0e2906260f984270bb204fc30585e90e121a741ad816b0312395c25b87290b8a1c5e408816d1395171659e809b0b89062634e835b102a260c0c48f34884f18c409fc60b03061b6409f800b084e08e209fc027027d1c5639489ca827f1b64305813f06d607cc2ec85e90e121a741ad816b033e07445f989831cae12dc394849912f518563788e8681370dfc17885d317e22f845f987090e0e1c4c54c81af0d3a1a4c35884491e5a0c7465680e30135109e2ef837f05e214442f68df115321c24383869d0d260d6c1ac831d021218543338655084d1c3661989c88c03180447e423993be08e44f447058bd630942ec89028a9f16342c780d083e7153c476854f03e624ba2a7c54f06e63a3c481464d8c9a357a381cca700311bf625988a885bb138c16e40278272009a37bc4b313a51bd637a84b5096626b237ac80d0962201a379c7f30ddf12d449d45c58ffe12bc4bd41a38b8a068a36fc9cb095a26ca36cc8fb096223da305c60b127d17e62fc89d08d9726d425889d48d8f22a425888a28d873a644e746118c22251a182c2b906091aa60e38e768d4f273c25589c88d070b8434145d18966204a00cc0190ba10cf600c833c837f00640df448980321222054c0190151049e00c8126874700641d142c180320b02122c0190489032600c80c889e7006427941f1803207c208fc019023d001e00c80068d3700646d9468780323c62342c0191da1))))) (q (q (q (ReplayFast.packedGroup 6 0xdae25a87d0862b01ec6ed414182821d8c2ec807b1bb6009c6dd83150dd22cec2f587090e0e1a741b5869307260c8c27f431580f6009c6dd84b1096a1d8c6ed81410bb22cec2f587090e0e1a7434987f70e560b7418a4379827e224a1b5c68b07ae13f475e847d0e020bac47241c7984a1c3c30c86ed09c60e4c73283fd152d06666c9895e80f7276403d881a82972cec442407b8296151403d84d88297208c1c88397184a1c240cc814b05b21bf4025835504c5052e1b586e506f212cc0e3814b0f990de6372886913e6052e0a583791c750e460138dba80f70d54171860500f6159472e4373809e364a03dc07b05c2098a18fc3d50a921cc218dc5830aca363a018c4830061071e18f81c6855b0c6c156436b895614aa0dfc5cd037d005e02f80168037006c318436981ca1002187c4a7061d0ab6156839086a7007c17e401987ae00621a5c5730e650d163478e3a867f04bc38243138fba11ec3fd430d89d6159c2b0834b0aed0c260f383b8860b007409e81a285ef057c1d041e183c20eca0d9ce0319360d7c68f8047020606cc7aa42f5911212c444642e98e4e3912161c2c311b10b9e2588834858704fc44b42b588c63a044544295924a25ac09f8a4285070a9c049423b812e026411bc54f044107b66218c650b8503fe278864c817f24c42588932812309943d0402d90ea02444f8402783da00b401380bf05e6179407f421f9dee27aa109ca09096228da09cc463067d00b609c802c82ab10441f740ef846e08ec002402d83da00b407782e9185e36342fa8213043e0a0c14a815484bf097c01a429587c2329c338830484bf122415a4243806a107c1224221884e022c2fb8295006908061eb8e3c83fb117416741ed868a02fa0a9c2f106e637c2098cd770d3d019e03382431d9e3d6a033c067096204c20a8c66f1bb904ee6cc8ce90ab502fe1a9802c80cf04ec258899306e6244a026c033060900b60338139044201341b4836b0be617d401380bf005a007c65381530eea179c16185cb06120b9c10081ed009e05440b441ed8db229fc78b87291c3905463cc8150817f04e401381fd04be02d405f8df303da05a4129879c8443088458685cb06250b0e34d83128507097c2488213043e172205cc4f90171097e299831283fb054c248413182620dfc1bd8930826323941ba88ee80cf01341b480670442087c109830d0bea04c40aa85c9092105561f08ca70ce213dc0fe41318442087c109830d0bea34b42788019194e19c42b08523050502e62fb81550116109a033c13906260bdc17a85cb0b8e1734013804d06d217d410084910ce2013c12f8c090bea18ec2c784910ce2013c1318c03017205440b44057899e376c41184b31d9d0136026805700cd04a651e84b1141d015e010805709ee04a42ad85690ac629a40198271009a02ec6308e9504c2058c09881a48253177c0264057809a015c033cdff0251015e02680570786019a121c96f13460dcc49441fd859e033c00241558bee15542a880c103f9015e026805714f60ffc17a813102aa019c0168e7f043236ac1d0826102d20b0c12185890ce5015e013804d02620ffc0aa8a7b00ce00b473f8dab00ae0e8667d81630349015e02b816913b608f42c68672860b13dc1f74057860a164402b83a08bbf0f14033432d8bbe17f4196872087ab27944f5853b13bd0ad620f83d484bf098c15a825e8edf2f543b7404d9bba04e43e08221040e01340c4479d80f63972026c447009a0f5c0b9881a8b931724703864e8eeb38c40c085831dcd0fbe2b283ef0ab50b9e33883ef015500c601887748173032c05c82e68f33032c1388e310486097a002c27100091dd620f8ca883fb13dc21381fd0b21158e27b8562875f0ebc71544df88ce137a332c66507611dce70e82ce8edf279c4da846513a91db66048dd514d510462088420880b101453c46fd8ad22aba2d4cc091cbe158a2afc55f0a2a145c5d9455f970a144c5c74405970a10145c44005800a157215fc2bf04e1109e2ae855f011a17da1d2c427074a16a44eb4003807600e400146eb8eea2a445de840517611a062308a128ccb033c63e41cb8eea072a309c6eb0bd5123623d848d181d14de103827c89e7326c47344af86fe2aa21bcc1210ed907960f28f64852f15b404580871ea20a5a18fc4b5095a12c441341f18ee612d40f8414586f2051418f446f8dfa1f4a1c4c2c715390d8e7388e3e869f0e2446c433f88ce27ea15ac2b5048502a675380a919910cc617283f6838f1dbc40b417f81ce11ba013c363004d045e0e3817e82170cc408b40178216005a030c0610c2505be0d9816e802306bc008433b855e299213ccf3f0d0107c625788b483972ea45d883fd1779009e1a78279004d054e2e68487090a199418940ff847e0cec19f81cb01fe1ebc657815304b103fe1a285e5047e0bcc19d8f4d068a0bcc2f2823f06760cfc0e5814d01fe07c433284f3079a334429b4793826603e23c6c9f51c4101ce1b3835503ce01ca3bec77d12491dbe25588188cdf26a4411414386da02640a143178ede1d8a188c8730962221209dc96f09622562094c13b043e084c094413b86d6353418b813b0cdd04a61b581290cde0c423b1c7630fce12c43f54785896a382a0cfc355033d055611081548efb12c4487427984421f020cfc3670266079c0d28279033d) (q (ReplayFast.packedGroup 6 0x38c0d782ab0ae6321207ec93d05da044c27d89c50fca26fc3cb879512f2270c0c4853b0bd63adc0c887090e1e081c42c83490d3a18641b2813513822fe407e82de826b14ec55585730b3a056c1938dca824f009c4524113824e27140aa89c1137a04d413981130ae21e5c3ca89c30ba615146e5838f0dfe17ac15181bb0e1e18642ce8f1b06ea24f209ac127138a26f4089857110b2009c452820b03b223e409a89790086270a0ecc859004e229409389bd138a270c0c8c0371c69049e287812682ab160c089c1131382270c0aa818103e10556089860d1381044e4e18027114a044c42c8155077626f20aac5bf024f009c45288f905d6049c384868b0602054610389d8824f270c61589c4822715a40158112823719cc0924113938603142f2823f01fd043e35886910d46123202bc56b021e0f4c02b842107ea276422b830d04fe16ca02bc56b021e044c2d985530a16015c0fb858309860924123808d1b321bac54f809f19aa049c32081550701015e08781130b66027c08d857103b2015c0a8411b8ad6043c08985b30aa6046c0c84155806e05544ea41918a160234093411b8236027c6ab84948237043c08985b30ad6160c2a9850b179e12842f3811a82f304045514003800601c2089c9d903221904087808d0ad607ec2f98d8708ae154c5e7825302262fd41d483ab1aae123c0b4411384a615ac2f98cb7051209fc6d082150486074c0898179022a0dbc068830b01ee05a20fdc1fb13b109e64e189d513d626044a38219897a0ca20c8c56b09d6142c2b583d3011a07ec2f9819104f107ee10c856b03f509e6252848b0a5907ee2758ee283230b8c24f89d90ad6043c70485af0aa60a240468bcf078a009c160828b06de0494296410f87ea27642258e1d03220d04239872901ea07ec0fb8687021e0454123816883f7112c23980fb01ea07ec1a6826083f70fd41e2844b09d6276470e848303221ca408d83f308ea179a08dc5cf03f6046c343419193b213ac541809f0ad609e425b8a9f07660b5c36f85711bba064441142d79b3616946e9855c8543018c042843f18f109c61508e608303160c0c0877505b616cc22581e508e507e60fc82710176033c23982d6844b07e40138224834f10b460081a681b303642d143ef886e108c38e43ed81ce33f461f43d58d66190a009c6470d6e124c22280130e490f2601f80711e7203745a843b984d60a621d9c0bb1a610e8e1b685d687432204258886e87132cec3794381974a2e745488bb117822c14151844503760b4a153c037071d07d60fa82a705790c4e1c48312867315041a542e59cca135c58e4155813e1742077c0ef06720012018c09f006215ac17285fb1c220cd42758154866b15542ab8eca806315ac17186050bf6365c72e845100621c5c07a833504c1049e111821505ca049c327857f0a590c4e61287110dc2395c18984de86f3114c1d140318906159c27586f70062143433641fd8ad2107c0fe81d286e71c8c64e432f8966342a17cc5e51c6229a439a420585f20812193c38107063c6a192c13d06e50c3e7348a4084bf364c09e812b0bee097a184c76f14821a044f342058422081210fc21f14a90c167358a4485eb174c4ca42e984da074a14ac0990609006600c850683cb04cc0f2426f999a01da127c68b0d3a02c20fec1fd0ab5010e013804283a73acc18741c78c0a0cba021c0430367152427d80c482e73bfc248414b86ce0d5418440b1981e0c9c783404386d6010c0a581f106ce060c0b988c1142a256450185ef0e1e1864384869d0d160b7464d8a11040e12ac0588265036505ce258814b008607c437785ef0e121a2c27d896f05ba326c6078a3f040e04844cb806f1b2632540e986fc8087052c2b4829504e63094384870f0c32010c13784b10d1613ec06281c708ce12ac2ce8571049e05cc4a9894d1abe3d0c1748c1c849f15a448688e5120e357c1278c0f05d3081c09086fd06ae364a14acc2500861c1c5f284b11112224c22d88b284df0dac0a5827304de22f4487895502e7309438386930e121a740b9426f8962010e61287070d261c2434e814b04e609bc021890902e6253a021c36b0296010c14a417386fe0b7430a8d1e8087309438786190e121b3437285d3072e07c40c184fb0ad203141ec8e0f08c61ccc0b984e11b9215c42bc8043064a156a14acc250e0e27fc14a8a2884df0dac0a5827311aa223461287070d261c2434e85d3112e0dfc178826e858712c445a414b8586052c73c8b3b0621052e0a588d885870b0c5168b3b05d10b0e16182f51676309438384b107410bd6612870705ea12c41bc43a1909204fc41f42c3984a1c1c1618b3b109a04fc42142c3984a1c1c16182f486d73c340f8431d95ee1474584431589c60f22189c3711b1109be79685b10de20c720f8c02700f6081c18b407b93b201ec40d4091812238c20a0c7090e261a2c34e86b1091901ee013807b03e2050401b8823184a1c243898dbb1bb613fc345869d0d620dd4246826f103107c601381f1028200dc18a83a11e820b74411878516da0dd4132838f0ae234620f8c3a1062a0504139803706d612d40f8872f0e5a1f7c2418c2506ea149c384870f0e26395c1c7869d0c321ac425b8449035e15c465684a501c60a941f6816b187e3994189852506b90e860a08dbb006e2cec25884b50f9d) (ReplayFast.packedGroup 6 0xdda004c16901ea2e240698469084a2bc407681f716fd000607a8b89171610ec0048af101d203b40758b7f016a29e45a780f5171205a4069805d0da61b3c3118011000201c205ac16901ea07dc5c4400981ea2e245c5843b02d2034c05e807f00122cac02f81b90dc6072a004c0f517122e2c21d816901a602f405d80b500122d3c0788cdb14f22dfc01c80710c521b5c0fbcf871719075653c803901ea2e2421d81691e6d002603f80f517122e2c21d81d50d6600440048c0905122e1a0eac16901ea2e2406980bd03971b3c0b6c469085a05b20b4c0f5171202f40b48b8d081205b66b78b8282d303d45c48b8502b7100c5c6412f82b22caa093c55716f504765c280fb880e2e3207ac0fb01ea0982086c151187503be2b4836d0536336404c82e8812f17c41b680971e763d9203cc2c704ca01e2053c0dd18a901e62b6811c80ef228446a82cb107101ce45f84b111ad01460418d3280370b6400d836705ed006e00d835505c60b84028807303960b646a9873880e7113c23c405185c20b8c028844f08ed0146039812703ce0d5417082d505c62d6407e8b5b0b2a01445ae407380ee0d5403980791516006e6f6801a80f301cc053808506aa0b6417082d505c601e4126825301fa03bc5fe8511046604345d08bad170a2dd40d6843701ca3d2a077c07906aa0b6417082d501de116408681cf1bda1a0a086c45903ce0d9c1da84d1039205b2077cbad176216545d94073814e01dc093835503060b8416a82e3072e0f0402880af1af201cc35e86bf0cc231240868c47035a06ac0778a88815f0f8c057824d04a6157c5bc8b8d18ea2f0a057ca930a262a42039c1cf05c60b541708355024e029c02883c100ee060c1cb8d790d7a1afc3308c49015e043462381ab01de01cc53040ef81fa03bc0ac8b34821b2a3c5df824d04a62e247128b76815f0c640578c47151e2efc12682d1171102be18c80af035608c4086824d01fa2e3c5c480ef8b2a03ba086ca61066629e2028c23317fa11740f38367076a17c4696854f1a5e07241d780511bc1006e0f3835506ce0b6417082d508b2006c34140a780ee049c1aa818305c20b8c1cb80a7165e2a345da81ab049a03940ea80fd176e2e1c32f879f0b2a0ab45dc820f1745029e03b812706aa05645464077824e079c1aa818305c20b541cb806d03ee04bc0ad80770c4a198405381d5035a06a40868b4b1746022469f820f08b22ee45d5833b00e60ccc5c3410d86aa079c0fb815b00ee189433083970306029c05281d5035206b430f86b318b204bc16c810d0996125c2588412821b01b41aa80730632134c22c8ba116920ccc19b849d1b4e2e146218b96814f0d540f3812716ae0d540f381f702b601dc310862d030605a46e080a7021a1174341808715c104360f3835516b9029e0c1835503ce07dc0ad80770c4218b40b48dc1014e2d545708459010e1a0a053c0770c3e1adc0f383550782029c5ad4073821a01ca0b4c35503ce2d62097c06d03ce0d5416c82e102d204bc0fd80dd01aa03846308ae883f7079c1aa806d02d207dc093818305c201dc30f86210d6e18b40fd8243040602240cb8683041e092422c8b57058237045ac42c195ca0f040538aea8407090c0fd80770c4218b430f812703ce060c16c82d505a63cbc11982d705be080c16042df9686370456e4203849201740d88d730556080c5a98dc115bd0b5e0f3835516ad0b4e0f3835500da05a409782d905c23182121c0770c4a19841aa8183072e075421881a9164201dc312866103060e5c21881fb0c4218b430f86b703ce0d54036816903ee049c1708089032e1a0c1078459165e090c56d8ad70782029c56c4243807202542128b3083f701dc31286610c4218b430f86b706aa01b40f3816903ee049c0c182e105aa0e5c268845908ba07ec2da8197048610c40d68ad5166e370459c42438492090c0db8b2705832ca46e08ad284872d845af83c1014e2d920fdc35505aa07dc17081e709a2117422c843500ee189433086210c5a187c359806d02d2049c0c1839703aa07ec0cb824904862d845af8b6315c60f04144c425083109265b58aed007236fc5b7424380ba0ac41698d7315cd07ee1aa82e103ce0d9c1da806d02d204bc16c816c83f3165423541f780da079c1aa836705b20b8416a80cd0037073c0e481cd076a006c0b6cc61075d056e06e80e116b1049e0f3835506ce0b64170808d08aa1a0c0e781c9076a34f41d74113892e132a077c1591665002e0058bbc80633ae460d83491e7e00c4287856709d603bc00283871dca055c1d8410f83f22c3207ec9b30962274a01ec127021e25e407e89bd138a056c0fb88090bf629b4103803d11f2327c3448be518fe15c408987e5127a0dfc647860302d605b425b8729137100f60ad810f12f20b8c07e89bd0c0a365c0fb81fb14da088c01e856b1c2217ec42c8349066a270c01b876a83f703f475c89bc83ef03f44de809f02b507666cf8a6c82b727044e289c3022626fc792870717ca1c3c30c82e51375043e4e2893d02261f9407e89bd05da0dd40ad8b4d0bfa081c38f87230d3a1ac40878ebb195a202413282c704ea21642b7811c82b703f44de8113137e15c42b989c109d615dc1328b9b040e2c3207ec113137e1e5c3ca89c50fca24f407e89c302ab0dd429d852716da2cec1c78e570c2e))) (q (ReplayFast.packedGroup 6 0x5ac6b580f918c1011601f8b13031e011202dc0011789012e0008bc500062e1c00e8b85087e0f045c1804b0da2188402d83eb00c607440428b89079203944018a7900ca18dc04ec1ab025d01962c98511053a15d45c7845d0b21016e35c804b80062e1c000804b178a2e22025c6c90226190a01cc6a70995007622c83f3079a00fc4f18490800700fc5898039169e000c578818f01da0112001c039169e000c5c1803f162600040768b8901ca016c066843508a6115422b8b85171601945c783fd035e136c0eb8183030a012c04e8b4514f2007479c8d5d01e605f430f8719092e1b6c2b984c880b7036c0538a7919f6012c02d8039007e190407c40a781da2e2401c8b4f09ba03b45c4800317063ce431286610872018c02d8039169e0394046803f1626000409380d1053a029c30e8b44814f02040d48185014d016e01c8b4f01da2e24072803f16262e2c0d784db00b6019606d80031706197c3118f3914f231dc5c5815f04a900e601c844b068100e60018b83011a00045c4816314f201740708f390c3e02d45c2845300ca0344064833d03822e2c5a28b810876147c1588039055101960468b8902c602d45c2845302ae2cac0018b8314f23ce431180cb171229e4070805d000203645c081b704c2019431a8f9f16f502d605a843902c2000c5c1816314f23ce430f86470c46038402e80010e4a2e2c32080c9168a0a7404081b118f1058601f8b13020202d206dcc091709035639284930ca21b046954003807e2c4c06a8af118122e140768b89008a036c0c7818b169e2d140b18a79080a000c30f81571656004c1ca8b8a81ab00046a98eb906ad034e0c18d6a808b2e2406d803f162601040228a7901a62e1c65d8dc081a7011453c8b89007e2c4c0208c09080a0352022cb8901b600fc5898163169e05645958045170a10e40b08b8701a6010462640d3811a034c5c480db09b62e2c22a8641168a05bc230846501f905be02f803f162601040008095030e05bc14e8239170105860d5842509ba0582022c04502c62d3c0ac8b2b03562e2401f8b1313c62e2c60484db170e10940b04045971200fc5898041170629f40228a790c5e1914091803f1626040409740d38396164c5c480db007e2c4c02080d3170a30245c38425086e025431586330d661b5c23681d502c6278c5a784db171507566048b8717122e0c321849709962e2c26d80f182c62d3a069c593171200fc5898041087203c45c1842d07fa034a078cb89039600fc5898163169e0564595810101e22e1c21283ac81e3072c0ac8b2b02c62d3c0278b8902b60f145c480f117160f8422a8d5100ad072e5c4803f1626010453c81cb01ab10bc06a41cb971229e42078b8c834f2cac32e8b851e263b0a0d0c0011a362f1476c417f807e2c4c61486490c5a10a453b416d85720b145bf8b8101c633c20b4cb2b02021c920afc493025d049e01f8b13039a070c0e48b2b169e2d140c2822c822f060c025410b9e7233341f740f78362191c32986e318b636e414e837d06320e2c5c040f5971e0a945bf40d587f6035465940f381ca09ba011c00100460a8c5c7820f170100263cf843900021b4c150829d01a211745c7800900a20a942128b7b16fe378457840f181ca136c009865b045900fe0788b8901e603c45c4848f170603d40af8a79007e3ce431086b503ba0f6c5c283bd18122e1a07ac40b02be29e2079c48f08562e0a078c001091e03b468d8bc517161ee40af8c97074903b6000844b08e503ae41883fa81d30e5c53c80e1010203a41cf83ab17022dfc15183ce81d30154000828f16e6354c146828716fe21945bd40d98cc60982069c0db194a025205dc409171902d60ab8b2a80cb10f421d8b8f0cf22e2a01cc557171d00460d681ab1702042c5954009887a07e2000c70d000203d45c48b8b09b62d3c07880f704c100065c58001170a00245788065169e03c400881d5170d00460788a790072004407a8b89087605a454d80f716fe03c453c80f5171210ec0b4842d0aae2e0c5bd80b5022e19d205ac277053e018c1338daf03de2dcc343811701b206d40dc8b45022a2caa032c07f00c603d45c4843b02d2034c0d7806506d231e40748a7901e62dfc2cd8b8c80cb004407a8b89087605a405d8a7901e62dfc14f8b7b016a1b4c3688c770d92155c5c383c1084a3c540d0841709262d1424b8065165502ee07a8b89087605a406980e90da610bc234401181ea2e2421d816901a600445c383c1084a096a008cb8f01762dfc0798a7901ee2d3c031816901ea2e2400880eb0e3203a436940eb81762dfc07b8b4f035e03cc53c80f5171210ec0b480d3017a15d42bc81a7170603a436e84c9092e3872074c169022d004653c8b4f00fe03d45c481690022187c1fd40bb80fe018c07a8b8902d20a942cc817f06d21b4c5a7862301e203aa004c0ed01d20982000cb8b000200245c380bb15e203b409340bb971600040048b87017629e4079812796fe0a9414f8127171d045e31183fa817703d45c4843b02d2034c05e80bb0c521b5c0b640bb82d20fea004c0f5171210ec0b480090da61b4431186c90c5a02ec5bf80ed01e62bc4075c3fb14f102ee07a8b8905460a7c5c080bb15e2045c0758b82822f190c02284970936060c08b8b4481d702f46b740bb96f603d45c480e914f22e342068b73050a) (q (ReplayFast.packedGroup 6 0x234402d888d03e2010c2ec88a111b20dec52d818111a901a60c08dba80b720e403288d10c1a235402d88a111b2174c1a78a5a80cb0fd46e188b711b2174c03285770ae222a404f85ab11a9019603284eb07ae236408788d5116e174c45482b516ce04dc46983e300de38a2032c8b709d6159c46c85d31a4a156c087857111aa16ac454405d80ba22dc3028565096a2fd43ec405d91ae235445b805b13f209cc02883970eb61d7446c806500ba234a032c037184a1c3c30c813480bb236401b88b7096a1f6461287090dca13c42f286f705f6120c1db85690ebe0d2416c805d03c2141c11d863c80b7235c46a84fb072e00dc18c8a2d00b6234c2f288d9184a1c2437284bb116e01ec25a8349047e000402e850109ce08bc335866103ce029423882b516b1018e2418e7a80bb120c1eb8e7a80b7234446b88d500b622dc2158b6711b1016e1c988d680ab0db430385d680a325b4025805111d2009c086889680a3009c44b896d009624fc01b80510b7e27642b8894f040e01544b58de30b550156025809f09fd01464b68037009624fc4b4805112d615ac4ad833107ce0d345d8405192da00dc2ea85e90e1e186449f894f069625ba025c96d004e259c025893f0a92253c1ec889712de309471a83930e121c3c42689690dca18642b485e50a0e081c03d8181047e25ac027c7330ae203fa025c897127e13ec47481f10a92253c72983d902420e4c25689691de2066403784f10dee329c1a940498ae614fc6e54045863a2c42016c02d104900fe1b285d68077081c03d402983760e12011c4f10c7100762ea86130a41004e1ba82a680230dec717400997262f4c28e8bca80072e5428b8bcc8003000400183f3079a002401f8490800700245c1801314f200040018b87089a11645c48b8b08163ce4085803d0c3e12e41ea400980020f0c1f98e5f00122d3c0ab800108b22e2c0098a790cba2e240708b8f086a00fc589803b00062e1c0428b2b037200445bf82a5197d0046000845917162cac0dc801314f203845c780cd019e01740048b4f00062e1c042803f1626004430f86230c8e06f40bc8b8106323742008c01314f2038401f8e49162500060048b4f02ae00245a7816316562e140018b87007e2c4c53c803b0002004400e8f148023047453c400194f200045958b8500122d3c2498b8b038600447748404802300fc589803b00062e1c5c283c1087e016c0148b88800300fc5898b2b0202000c5c38b85087e00245a78001171200445c18013192e03540a48b8a803b1af43608c0b0c5201a476d4013801203c2008cb2b00022e245c28009169e0044578801300062e1c0d080fb01d500465958001171200245a78d6d0336058c2d684708003000c5c38009169e0004212842315e22e0c02a83991aa606540c18b4500220384009c16314f100460d8803f162604045c28009169e000c5c380110c92192c32a82a102e20a7424d8b8b0386196422e8b8f054a0aac5bf828116f500460d8845f007e2c4c0808003170e2e1421f806300122d3c04287251716070c0b18a79080a00ec03880e901ee187a004c03f1626000400481af00222e2402280e509b62bc400e8b831ad6060c0eb865f0c96008c5c2801302d1008e008804515e200745c1800100aa31841e183e100563aaa009c011170a004c0ac84048027000c5c383c10c4631dc0088b8901ca00fc58983e900263b3453c401d8022011457880091712136c0018b87088206bc211810b14f202ec07284690daa198408b81d6802300fc5898011170601240048003170e008c5a28103030a126c00e812280472a0c008803f02e5007653183a68027057c004401180222cac0048013003a000c5c3800102fe2bc4756847108e60b6c22880f4803b00240088b2b002600fc589810100062e1c22081af010a1aec1f280d716fe2bc475682db08e1004e249801c802300440ac8a79171a101c00e40118022008c5a2808900260714025815914f1012e0018b87001211040d7803f1626000402e803b01ba01c430f86250d6e1acc03a8661053a075c068844d170a0f0478a84b90835004e004803f16262cac0258a7900760374038861f00260072025c1a70079008e0048003170e00fc5898103093610cc1d38a790cae192c0ac8b2b0e4a007632e8b84802300fc5898183031e35b45784009971600745c280090022056c5c4401180b62e2a004cb8b00022f1401f8b131716002453c803b01ba01c430f86530c8e188c0258003170e00745c2843f00c602140228af100aa004459581010356051c37180230392073c5a28b8106fa341a008cb8b009601145788055010e00f400e8b8500062e1c21f83c1007e2c4c0048a7900760374038861f0d6e0fac2f0862300c6021400081cd004606a400881ad168a2e0408a8dab041e0cdc5c783c70a3200d40f78609020a041c2e084808047021c0018b87087e018c04280010dc60a7401180d116fe11745c780511bc22dea004c04b0002016c0228af101a6016c0228af117120394025809d009e01b40018b87003a2e141e0843f00c607440428065168a0724053845d171e02cc5bf80af171a35e463b800881670a942cc83ec814f021c072806d00062e1c1e0843f00c6021400084cd01a2125c14e86370c7e02cc62a86c90d82198420b83eb02da119405783ed16fd0196000804f007e) (ReplayFast.packedGroup 6 0x19a43528c430a4202b412080290dfd02b634289aa81471a3438580c9060100360068154812f003462a4085801a371a012c00d0049005e006801680c300340304083801a3902040c00d150d01fe0068c7880fb189c02840779d023ac2037c0971a3d01ae0138a2c808b327c279400f9aee1aba006c06b008a1c24052806f0f1602fc041800f0ef22f6c34f868d00d61aac02287090bb217ac34a872b0146003405680771896151465c8c1280ef020c007877917b61a7c06387c680df01ac6ca8045808a1a7400780810106009c3a8835d0ec9011634e807c801f01ac06b806f00860114013800f0ec21d3c3a887650a5e01fc04180b50d421a8c33f8723095e1e9401589d90a6e1cfa007c06f00d6035c021800f00d630ac04080830f8e02ec3c5406f80d6003c052404580d6003c0228077004e1d9406b808101061e2c580820714da036410581db0e99011606b80850bf61d5475c856b13b20fd4275831b105e04ec75687a5008a01ba042c06b01ae010c00786c30ee2176404285430aca38143d240d980d6003c03b87c6810b17ac035400f81ae003c0358043010a1ed425887a2816b02040418360810b3ae404287410e121a74041874d1e5a1d0a042c0b5004e021205ac7090cf6020c03f827d040e1a7452c806b008627643c3408580d6010c384867b00fe020c3b0853713b1003e03580d701b2005438480d701b21a7407487090d3a003c03eca590169003e38486e501b21d5c035803700fa0204042807f02320d0c1798227001e085c1038da30a061e9427085e50b9e03ac5a58b03032e06fa075c5e502220f4401a40e989f6020403f80830e86296439f81190686089c007822515f62d1c70c81970df5036638480310d3a009c533876081af035c06c40bb8176276206bc7090d3a009c06b40d980d62f842f780370ecd035e3a98a590ef502fe01387648177081c58040b580a212c43bf40338ad205dc05a8175006608dc0fe40978d460dca022c7a500fe020c022809715de2bcc2ab851315f101163d2806f00fe020c57f85570089025e03f85150a2e2c2c2ab858a80df021403f8b0715e901ae3df84b10f4d018e6fa808a80bb017425884fb0086018c0f8836d1dfa02a473d81890a920f5c1c985691cda01442f587090e261b9434e86b100d6081c037899f18e6248a037c05d09f6018c0f8836d1dfa02a473d801f194e06242a48e6d0bd61c243728e0f09c201bc07485ce80c7017400a804309f6018c42a884310ba17642a483d90bd60e4c38487070d3a1a4c191804a80c712c402ec0150086017441f88690a1217642f587090e0e1a7434985d910a221243d0872b09aa2fcc0a985c30352042433b8c5d065d017627d818903e20db477e83a300c6008404c813d01720c946d080bb034a025c3398165083a1ee402e8d43178a1baa031c1f1008613ec1b68efd015239ec1eb8063003e329c2b486710bee156c2b0857104ca02fc0f98315132601744a987a1121901760f883a30086017205fc98512961e8448240a9890e120c24280eb017200d2031c393002a010c2a48e6d0bd61c1c34987090d3a24244c4832300a101760c0860680a716dc1b680ef00a6074a00ac0151046005402e80630e7a00540c080a917c617bc0c08545144102a601380150e121a2c05480370a8a238465c892c8153009c00a838880c7017400a8a3f0302290c2a28b3b01ad017605480151a6e1bca00ac0bf0086064406c8601002a0e4c1eb80631459005605f8043069203640c8860100ba01dc3838be50e1e186401b85d3145a12c445d8181047e14bc00084bf00c60f5c3638e810626372409b84c1097a0b241668014817f03c401380bf01e2094409640f181e203ce01b81b281e3009c71a80710962095c44940d983e206441c840c181b201c2045c08b011a03040618f4881db169c51a40eb806615a427c826d01c903a601382fc81cb1574294856081c30d1465c40dd896221b206dc0270a5d0366607805081af009c03840d58906364c1ab84a881a7326c02840c98b7600dc2f540c78d1a054464f40bb8ad20ee205cc36d052902d627880b88167178c0a240af8cf615dc1328bd6814f054468e408f8d86023c04340a5806e17ba047c08f006e276410380a50bdd023e053808f0062181c07e898106a221841658278814f023c018860705fe159c75c8b1a814b1c243458c9b0c1502762588050811f027c37a40878d86276410389031202174c6c0868b1936238a03bc037184901d62b8873680e3235c034805b1d72017446840699b7601a402a805a80d301c403488d280e301c402d88d70a763ae446840718a22228402d82730eb623642ed88d711be1c2438387130d3a2f9434986b100e222345d78a710af6014476b8cad17b61cac0d780e303e901c602d80710a22235c46f87130d621c1c5f288d9114209cc3ad875d069e0a9c61c857b0afa014476b80c7195901c628888d711be1c1c5f288d911423ad4028405b80b6235a036c5eb0e121c3c33d861900cb2f5c0478e8c80b7016c46988d900ca23546dd8aab009201dc02e88d1096e2764111821503a628b2032cdbb00ca181402e88d10ad62fd202ec05d0085019641c805b11a6175403280370bd61c24372809f11a222a42c088b680cb2284469809f11a2312c38487130d3a1ac44468c910526014202dc83900ca)))) (q (q (ReplayFast.packedGroup 6 0x25844658c9b05da035a008c01113ee029438486e5004a0034069818113e6289c2c08028804b02943838be50962253412589ec802300644c3400f804e232a006c027001e233c00c899b13ee0034052870912ca1a2c176830101ae265a006c019001e266c48f8011146227dc4cb85d9004e233c3d88965001a026a007c019130e27dc032800f004a2cec4cb8c250e0e2f94389806b041202fc01e88410e8a212c009cc250e261ac43838be50e121a7423d8b6d0a4e379c6568013036a0aac0718449057900f603289f7132e003c0128c250e1e1864384869d0d16034c1b68569007a01b400e894d12c608fc2f2804f005101b600789f7132e3094384869d0d160094069836d007a1c4c3838be5017e239a012c00f13ee265c61287130d621c2434e8025004e0064069889f00da0db42b4808f111631cc44a408f80ca265c0138019113e27dc00e8895119a01d4009406d8032009c44f89f7184a1c4c3588837059632b444a4065932e004401388cb0032266400789f712c20dd40498b6c801f27dc0088019006e15144cc891d132e17641bd806510f2003c737406593ee00dc0088545123a009c46580191332265c1bd82eb04e6023c4b040258022009c00c89f7040e01942a28999004a265a032c20700ca01ae4fb801118f61ba448e80a50e121a2c64d896080cb081c4cb8027116a004446589f70ba6373c022c3d9005100964fb85d3006e151448e88cb06f602c464f4011804e00644fb8eb90022266c44f885313b2081c01288f1019231ea008c9d913ee0044022891f014a1c243458027119e081c64d8964808b276410389f7002201144cb85d300ca0364036406593ee3ae442080371d6e212a022ceb9004e222c41b80a5006e1c24387867b0c3205440324011932e27dc0138011021a233a008c37b13ee176475c8027008a029c41b8e6f002227643568571040e02ba022c9f71d72009c1658837018e27643908207175e165c63d4019808a00645128045003227d2011cc250e121a746fd80231e5900664fb80150032219c43b4019804e006403880270585006603589f70086029438486e5006e037c1038211043614d4090801881bf037c76e805081bf0b6406989f700860294384869d06ce0bb466c826506b20dc4790406b93ee010c01b8027132e1d643c180151d6e1d1c1038290808b01ac4fb8031132e174c4ec82071926011206cc0c913ed035e38986b10e121a7476b8cad1eae3aea069c53101bd008e2b880228193152c01440c580f6081c40d86e91b7502e601388da81670c640f840b18d121a2c5f286ad068e17f2049c5d3071e2da475b86170af2011c13a8092811f14fc2e9808f134a025c37881311a3d025e743832d0b8a1a52047c53f011e1bc4743832d0d2e165c618408f9a3e1aac35185970e460902040ca33002a21fa03bc37b0d2a1ab438f8c1701660e6c5388baf055e038c2638096808301dc03840298d9601043618029018a009c01b80150d8e1ba410380810c0e01ec1d182ba8103333c06283490d8603f401b8027014a1c2436386e9040e082400a869d0d160c6400e807b0c1617e40c18c0f047e00040f6822f1a3e0d7c3338383020619540b8832f088500f629381d1011d00a602086cb018a0104014808101621b2c052870717ca009c237803d01721fcc406824b0ffd02e6259804b028225f2058c0290e290206302803f0d96010404082b300531b2c02086c30302020401380b11066217c16e8028816304cc013856506da079414b80a90922007c65380b103be047c0a18220816304cc013836d052e02a42488ca703ca071c3658037030202943838be50996068c1d280b906ae0914055826b050215c42c2811f07e219cc3548b711305023e1ba80b08103005436140418d9613ec01380810632034c02080fd013e023c2374041814a1c3c30c87090cf600dc02089d9040e019406440d381020c6427d808f004e3ae441940c98062226a05fc6c50091020601384fb010202fc384868b13b2081c64f86c6817f1b2c01384fb17c20202004c7a105260a0c39540038006002205dc215046a096205ac0a50e121a2c01d8c9a815b010c40d401b8036052a051c0270605015e1c680571da9021e3458c9b1b75000e00185150a262e42041c0d300e10206043888680932ebc538844906f60bac35886910c360e6c1ce8c9f182e038c0d78082803b15cc29c84e30632029400e8aab00923244153870f04e21bb430c8669152e399421c80e7010102562428d08808300944ec4029908e009c4a386c3129206444484025806e081c051867d0df20194139802904ca09ec13e82c9059a0254018820701461c8401b82f50bd61c243458301060e16f417781930082009204ac031040e028c37c80370b3a15c42df80a30df200dc17a85eb0e121a2c64d89371cca24e2012c03700620bd42f5870f0dda085418c8599085e0254317862b0cd208ac29082bf0b7e26ac3c88241004a1bfa014c037040e028c33e86f900ca00c418c85770ae2167c2ce82c9059a0bd42f587090d160c0418382ef005209f4217819300820254317866904562e641238b7c8053081c01b80a30cfa1be40328d250aee15c4056859f059200a2056c56707a500a60188223042a13ac79f820701461c8401b831905ea17ac384870f0d161bb464d83010b7a0bbc13486750cee) (q (ReplayFast.packedGroup 6 0x4c04f8567196100063838be50e121a740008a0b002e0d6c02380130002156200bc0010145004e00080130012005c1b380191e16008c0288a35014a1c24345802701820484000887d00b6020c34e80370f1a364c611816b06be09d43e181390051008e004801706ce3c2c0008013004e0064052870f0c321c2434e868b006e12ac258800d140e0d6c43588b91936303c0908d9300ae308c2d0816b04ea0d7a00cc0310011005e00480010062206a009c0090026081c16c83cb1d7215a403182050dfa005c78681e7082a04cc04c8793004600d200bc03b00273ae405287090d160b6401380010106004c64d88c501721b9c1b88f210e95004e75c82d9000225744b986e706e23c8427a4007810e13fa000c0130002120c00c4001800213ec00b807b06da00cc02e8007038e0b640f38e7b03ca04cc790801f01f20cfc653802f1dc1001e0138013000e12c403440078052029438486e50026383c2de85b909c20004102801700f615a434e803706da13ec25684b1186a00340908491194e012c01e816b06be099414c80070ac100f606a8e9e8067004c6a78018802f01740098207006e029438486e5008a141a009c0170002010c10280330002005c2b480630152010c1b280130b2613ec16c834903c2079c73d879303ca0cfc6538035805e1a62019c0130a8a00ca00bc0130a8a005c019c4fb004e031200bc0010026164c02a40159b260032009c015000200cc0098181038e03cc3c78993130a263461287090dca26240f985710b6e261c00b820104bd004e0008033002a263c50a804300260dc416c8f20806700cc4aa803d01b500ce000801503b620042598988802b00cc00a8958806700540198035007b02d40f84035942a060416e8a108067005401388c0802b03cc612870717ca0054019802700e2092c4594033984a0bb406b8eb6802b01444aa84b30fea06044a98ea700a2000425987f50f0202a473d401393de1b9c4ff4001804e005400082e700b500060008013008602943848565004e1814345803717ea01ec2c380348003005400083a0803b128c00640018092004c0218027002a02943838709006e007402780530ba600040288465006500061a4869d0d161b9418c8c9b181e00f4106805710fe08fc00081ed06be347c081806080af119c0144053910a1194439401d80260054021801d05ba213a027c013008602943878619006e16742b8801509f6013c06e8080809f004c39b80428093004c0218027002a02943878619006e20f400e883b009201d42ce4049804e016c232883480270054009404788f6379c0b584b709320106394800c8027004c777403d89ca0efc307401380ba0294384868b006e009c188803504ae004c038403580a212c401940138e92004c041403390920974449402f82ee00cc01a40138412004a012c05f0eee1f243de87ab06561e22011c02f0e050066256800c802f120c6cc87b908b200e2004c0230012081c01383168013008c0048f3f02663bcc00b873b1cf5005e00481331de6005c2388f3f0046081c013802907be009401a801902ce058c01e8bbd0082153403e403d8266081c2a5852f043a33ec0ce8c3b02ee0d8a00cc00900460f7c01280470266005c2388207004e00a400c803d0a9614bc61d877c80333bcc275802900320874123823d1ba616a4375404782663bcc79f80350ace13ac772828b04fe34942bb80e508ae05dc08d403d9e7e04cc7798035040e087413081650bde1c243458083095600340bb81d3024a1c34630402598360022011c9d90011005e0048eb900120dac02b89d880130174011800911ea17644ce85ed0e0e12ac0068935027e269a004c027004a005c46d85d9007a30ec55687090e0e1c4c023869d0d261ac40048972802f00940118027009200f4383871317ca1a4c00b404986f601a437388c4804b009c012892b108a223c30888ea804b009405984e8804b008c01e870717ca00944958917124211fc64e4025805200942a18027009e00f404d87070e2622645f28048809f00a42a58973063e02445274025888e0db401385eb0e121c1c3898be50d62013c3cd81d107360b1c0358053004a236a029cc27071e12dc262857100a60032035c8c5049e2572027c02308fd005e5568c3b008e0bac2ec83210d622f9c5f8837b0e3637bc0248ea9182e112415281af0a3608a4071807f002e356a01ecc2b1eb9008e011819f0159008e05680431416071c01480430046152c0764023808603b40148043007a242c4fd8b150ad215cc502802306b500f6612870f0c320ce42588921146615a40118050804b093c4b940198ace13bc261401188e22eea007c541005100364cb800d13ee00f4007827303b20094612801100d628ba008c9f7007a0064008800f04e600340ec891d12c20bc44cc837b1c62099460f8358801f00f400789611d7201b2007c06d007a01e40278eb9001d01e601e80191d722662036c03d001a076443c404f86ea27dc2e9800d01a6013c75b8b6d0c2e01961038078809f013c03289f700d7150c0144065807a21ec75c8a2e809f0dd4176803d13ee004400685111c62099475d8b9b0d461a7410387230d5a27646f38241195a3b5c43c891d089206bc0428096807b27dc02e8011802200f44fb8025014900f6006809f01a50096384868b001a164c00c8999004e) (ReplayFast.packedGroup 5 0x3c0cf4003800600ac03080051cf6000c2b48017000a00a2007c015001e17c401f400f801e01ec00a80270006143c03e83490032016c00880708033006c0088018803701dc0288035041607fc022803a8023003c02b84b1002212f401140118be2018400d8010802b003c0358003002a00140108029803a3cc401c402180060d2400a80310bca08fc0a7814d00423a0c0204021800a36740bd8491002f0d5c39c40158692003c238801702262eea007cf0d00c1002e00285048007008403c83f70006159c2b2807d000e11c40358bcb005201d4023805f008a02da001c08506aa11c403580030062002a001c08500f2003c00182d9033e0182001c003002a079c030401586aa1992001c08500d611c401083f701160d5403c80150762344c0168bd9000500b603c855d000613e415b401580420d540f581e302ba058c53f80d1005a005402683e100b2098a026c0bb09860982016c06b08e200b2010c4f700de01a403380210ab601fc16781db009901fe00384510b0a1174035801d005b005c5e8402180de13dc0348067000e0d5401080790be215942b4847100d601fc5878bcb0e7200b2034c76d1b520fe47918007003a01a400b856500d62f42037c04f00dd00b6014802c810f082c01a40859afe0182017c071005e00d2007c00f00f5020e01a807d00e2014410581ff05f2001a040c08d001901fe05081e918c101a606680bd01860de200cc4b1008d001e03c800700f9005e03480170972006200ec005003900a61f3802880ef151c014400d89520032037c41f0019019e1ee8094805f03840174065813a0022025c0350962012a031c0490416012a027c49700c500960bb800c8003071c0218025038e010c1b6807300da12b40068001096200ba000c06703060bac00084b100a206340e8824f00ed010e0338023009200ec0218009008e013c25e8e9b043201940374053808612c4029402589620172000c001004901f6000821280e70004039407b80020c3a016c001005901e6000812880eb000410f406d80020c12035c001061101a60008e2280c700044fb40618002377202fc001143d01760008a1880b70004463405380022682027c0011221012e00088708093000445f4047800227c2021c001132100f60008a128077000450040378002208201ac001110500ce0008a40805f000449340238002285a00cc0011445005e0008a44801300044ab40078a7a00a2000c009000201ec10380a50e12009c00340139d660032002c4830019000600480a5002617d41b6800113b23cfc275809f0a1e13b410a80050c9e032c0678e7b09a6074c3b940138026002400080a48027))) (q (ReplayFast.packedGroup 3 0x400b807d0006017401d8051004e12b400580708007000c01384b1001212ac00c40038962009c00a800700fa01dc001803d0c1a010a000c015000e01f403b8011040e003c01d803d004e12cc03180371e8e0002007c07d002a01dc03084b1006612b4013800f010e01c200bc06d00220dd40324015809e009c0328005002a018473d83d700fa01b400b80190962020c017401980220dd403e80470092018c0054017809601ac03d801100fa38e403940158006018402a800f800a39ec653801f028619c400e80ab0b0a00e2005cc57001605ac390800e8023000c029400f8bba17fc25b84c50081000e02780610006) (q (ReplayFast.packedGroup 1 0x1da402780050006001c0128013001a115453f819d0e1a318a003c001009e0014003852c8007013c0028003000f02240404003825614b4000c06d00c2) (ReplayFast.packedGroup 0 0xc75c80008007018400089d90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22480 : (runProg 6 (evenMask 217) (s22480,get4 s22480 0) p22480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4980 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1822,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5295 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z6816 u116 116),Z1105,Z1105⟩,(R u57 Z2099 57),Z3545⟩,⟨⟨(R u1 Z389 1),(R (R Z5452 u100 100) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6994 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2581 u54 54) u58 58),Z3835⟩,⟨⟨(R Z651 u93 93),(R (R Z5596 u100 100) u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1568,(R Z7588 u28 28),Z1568,Z1568⟩,Z2850,(R (R Z4380 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5010 u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R Z5815 u107 107) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1919 u102 102),Z3352⟩,⟨⟨(R Z298 u102 102),(R Z5345 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1135 7),Z6862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2339,Z3594⟩,⟨⟨Z440,(R Z5488 u112 112),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z7178 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2635,Z3883⟩,⟨⟨(R Z702 u110 110),(R (R Z5636 u112 112) u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1637,(R Z7734 u28 28),Z1637,Z1637⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4528 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5214,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5850 u112 112) u124 124),Z958,Z958⟩,(R u7 Z1992 7),Z3412⟩,⟨⟨(R u71 Z325 71),(R (R Z5372 u102 102) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z6891 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2411,Z3651⟩,⟨⟨(R u106 Z486 106),(R (R Z5526 u93 93) u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1392,Z7298,Z1392,Z1392⟩,Z2672,Z4195⟩,⟨⟨(R u71 Z739 71),(R (R Z5677 u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R (R Z7766 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5256 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6754 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2041,Z3472⟩,⟨⟨(R u7 Z341 7),(R Z5416 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R Z6936 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2507,Z3762⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5560 u93 93),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1473 u61 61),Z7455,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R u117 Z2770 117) u125 125),Z4291⟩,⟨⟨Z787,(R Z5699 u100 100),Z787,Z787⟩,(R (R Z1761 u100 100) u102 102),(R u57 Z3032 57),(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4993 u100 100) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,(R (R Z5741 u102 102) u124 124),Z873,Z873⟩,Z1830,Z3317⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5316 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R Z6839 u28 28),Z1113,Z1113⟩,(R u121 Z2126 121),Z3563⟩,⟨⟨(R u1 Z398 1),(R (R Z5457 u102 102) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,(R Z7020 u116 116),Z1319,Z1319⟩,(R (R Z2607 u116 116) u122 122),Z3859⟩,⟨⟨(R u46 Z656 46),(R (R Z5601 u102 102) u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1585,(R Z7592 u28 28),Z1585,Z1585⟩,Z2857,(R (R Z4413 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5036 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z5820 u112 112),Z932,Z932⟩,(R u46 Z1933 46),Z3359⟩,⟨⟨(R u7 Z306 7),(R (R Z5356 u100 100) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z6869,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2346 u110 110) u125 125),Z3613⟩,⟨⟨Z472,(R (R Z5493 u112 112) u127 127),Z472,Z472⟩,⟨Z1374,Z7197,Z1374,Z1374⟩,Z2658,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5645 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R (R Z7746 u28 28) u116 116),Z1643,Z1643⟩,Z2914,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5224 u93 93) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z5855 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1997 7),Z3424⟩,⟨⟨(R u71 Z329 71),(R Z5390 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1186,Z6895,Z1186,Z1186⟩,Z2425,Z3663⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5531 u93 93) u100 100) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1425 84),(R Z7355 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2680,(R Z4225 u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z5681 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z7801 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2961 121),(R (R Z4729 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5261 u102 102) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),Z6771,(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2052,Z3501⟩,⟨⟨(R u71 Z361 71),(R (R Z5424 u93 93) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6941,Z1235,Z1235⟩,(R u121 Z2535 121),Z3780⟩,⟨⟨(R u76 Z593 76),(R (R Z5567 u93 93) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1544 126),(R Z7472 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4334 u107 107)⟩,⟨⟨Z798,(R (R Z5706 u100 100) u127 127),Z798,Z798⟩,Z1787,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4999 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R (R Z5746 u102 102) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1839 u44 44),Z3322⟩,⟨⟨Z267,(R (R Z5328 u93 93) u100 100),Z267,Z267⟩,⟨Z1123,(R (R Z6846 u28 28) u116 116),Z1123,Z1123⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3570⟩,⟨⟨(R u65 Z421 65),(R (R Z5462 u102 102) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u122 122),(R Z7036 u116 116),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2613,Z3863⟩,⟨⟨(R u46 Z665 46),(R (R Z5606 u102 102) u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7613,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2876 u127 127),Z4449⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5041 u112 112) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5825,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u46 Z1942 46),Z3376⟩,⟨⟨(R u7 Z316 7),(R (R Z5362 u100 100) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z6883 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 (R u46 Z2362 46) 62),Z3619⟩,⟨⟨(R u76 Z478 76),(R (R Z5510 u93 93) u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1379,(R Z7252 u28 28),Z1379,Z1379⟩,(R Z2662 u116 116),(R Z4080 u102 102)⟩,⟨⟨(R u7 Z716 7),(R (R Z5658 u100 100) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,(R (R Z7752 u28 28) u116 116),Z1653,Z1653⟩,(R Z2926 u116 116),Z4637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5236 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R Z5866 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2013 71),Z3430⟩,⟨⟨(R u71 Z333 71),(R Z5397 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),Z6900,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2451 u112 112) u127 127),Z3690⟩,⟨⟨(R Z545 u107 107),(R (R Z5536 u93 93) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1432 76),Z7418,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u117 Z2746 117),(R Z4259 u93 93)⟩,⟨⟨Z758,(R (R Z5688 u100 100) u112 112),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z7846 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3018,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5266 u102 102) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1070 u93 93),Z6788,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3517⟩,⟨⟨(R u71 Z365 71),Z5435,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z6961 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 (R u117 Z2544 117) 121),Z3818⟩,⟨⟨Z621,(R Z5572 u93 93),Z621,Z621⟩,⟨Z1553,(R Z7486 u116 116),Z1553,Z1553⟩,Z2825,Z4347⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5723 u102 102) u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1803,(R u126 Z3201 126),(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5005 u102 102) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1894 u53 53),Z3335⟩,⟨⟨Z290,(R Z5334 u93 93),Z290,Z290⟩,⟨Z1127,Z6851,Z1127,Z1127⟩,(R u46 Z2299 46),Z3579⟩,⟨⟨(R u65 Z428 65),(R (R Z5480 u107 107) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z7156 u116 116),Z1341,Z1341⟩,Z2625,Z3875⟩,⟨⟨Z689,Z5626,Z689,Z689⟩,⟨Z1614,(R (R Z7650 u28 28) u116 116),Z1614,Z1614⟩,Z2888,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5201 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z5842 u112 112) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1984 7),Z3385⟩,⟨⟨(R u71 Z320 71),(R Z5367 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z6887,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2402,Z3644⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R (R Z5520 u93 93) u127 127),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨Z1388,Z7260,Z1388,Z1388⟩,Z2667,(R Z4096 u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R Z5672 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R Z7758 u28 28),Z1658,Z1658⟩,(R u57 Z2939 57),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5249 u100 100) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z6726,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2021 71),Z3446⟩,⟨⟨(R u7 Z337 7),(R (R Z5402 u112 112) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z6915 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u46 Z2458 46),Z3722⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7448 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u117 Z2764 117),Z4284⟩,⟨⟨(R Z781 u12 12),(R Z5693 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,Z1724,(R u57 Z3022 57),(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5286,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1088,(R Z6808 u28 28),Z1088,Z1088⟩,(R (R Z2081 u100 100) u112 112),Z3524⟩,⟨⟨(R u71 Z369 71),(R (R Z5445 u100 100) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),Z6970,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3828⟩,⟨⟨Z638,(R (R Z5589 u100 100) u107 107),Z638,Z638⟩,⟨Z1559,(R (R Z7529 u28 28) u116 116),Z1559,Z1559⟩,Z2834,(R Z4367 u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5731 u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1816 u100 100) u107 107),Z3231,(R Z4973 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4984 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5737 u102 102) u112 112) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1824,(R Z3237 u61 61)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5296 u112 112) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,Z6821,Z1107,Z1107⟩,(R u121 (R u106 Z2115 106) 121),Z3546⟩,⟨⟨(R u1 Z392 1),(R (R Z5453 u100 100) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6995 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2582 u54 54) u58 58),Z3840⟩,⟨⟨Z652,(R (R Z5597 u100 100) u127 127),Z652,Z652⟩,⟨Z1569,(R Z7589 u28 28),Z1569,Z1569⟩,(R u117 Z2852 117),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5011 u102 102) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1925,Z3353⟩,⟨⟨(R u7 Z302 7),(R (R Z5352 u100 100) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z6864,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2342 u110 110) u125 125),Z3596⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5489 u112 112),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1368,Z7179,Z1368,Z1368⟩,Z2652,Z3886⟩,⟨⟨(R Z703 u110 110),(R (R Z5637 u112 112) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1638,(R Z7735 u28 28),Z1638,Z1638⟩,Z2908,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5215 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5851 u112 112) u127 127),Z969,Z969⟩,(R u7 Z1993 7),Z3413⟩,⟨⟨(R u71 Z326 71),(R (R Z5383 u107 107) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z6892,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2412,Z3656⟩,⟨⟨Z509,(R (R Z5527 u93 93) u100 100),Z509,Z509⟩,⟨Z1421,Z7302,Z1421,Z1421⟩,Z2674,(R Z4199 u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R (R Z7768 u28 28) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2955 121),Z4674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5257 u100 100) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6757,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2042,Z3491⟩,⟨⟨(R u7 Z342 7),(R (R Z5419 u93 93) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),Z6937,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2509 57),Z3763⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5561 u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1539 126),Z7456,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R u117 Z2771 117) u125 125),(R Z4306 u124 124)⟩,⟨⟨(R u76 Z790 76),(R (R Z5700 u100 100) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1765,(R u57 Z3034 57),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4994 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5742 u102 102) u127 127),Z882,Z882⟩,Z1831,Z3318⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5319,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z6841 u28 28),Z1114,Z1114⟩,(R u121 Z2128 121),Z3564⟩,⟨⟨(R u1 Z402 1),(R Z5458 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1325,Z7021,Z1325,Z1325⟩,(R (R Z2608 u116 116) u122 122),Z3860⟩,⟨⟨Z657,(R Z5602 u102 102),Z657,Z657⟩,⟨(R Z1600 u93 93),(R Z7594 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2858,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5037 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5821 u112 112) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u46 Z1935 46),Z3372⟩,⟨⟨(R u7 Z308 7),(R Z5357 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z6875,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u46 Z2351 46) 62),Z3614⟩,⟨⟨(R u106 Z473 106),(R Z5498 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1375,(R Z7217 u28 28),Z1375,Z1375⟩,Z2659,Z3955⟩,⟨⟨(R u7 Z710 7),(R Z5646 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,(R Z7748 u28 28),Z1646,Z1646⟩,Z2920,(R (R Z4613 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5227 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R Z5856 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2007 71),Z3425⟩,⟨⟨(R u71 Z330 71),Z5391,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z6896,Z1197,Z1197⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3670⟩,⟨⟨Z519,(R (R (R Z5533 u93 93) u102 102) u107 107),Z519,Z519⟩,⟨(R u76 Z1426 76),(R Z7356 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2683,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5684 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z7825 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2962 121),(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5262 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),Z6774,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2053,Z3503⟩,⟨⟨(R u71 Z362 71),(R Z5425 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z6944 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u117 Z2538 117) 121),Z3784⟩,⟨⟨Z599,(R (R Z5569 u93 93) u112 112),Z599,Z599⟩,⟨(R u126 Z1545 126),Z7478,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2809 126),Z4340⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,Z1788,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5000 u100 100) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R Z5750 u102 102) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1844 u44 44),Z3325⟩,⟨⟨Z268,(R (R Z5329 u93 93) u102 102),Z268,Z268⟩,⟨Z1124,(R Z6847 u28 28),Z1124,Z1124⟩,Z2207,Z3572⟩,⟨⟨(R u65 Z422 65),(R (R Z5463 u102 102) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u122 122),(R Z7097 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2619,Z3864⟩,⟨⟨(R u46 Z670 46),(R (R Z5607 u102 102) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1604 u127 127),(R Z7625 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2878,(R (R Z4470 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5196 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5838 u112 112),Z943,Z943⟩,(R Z1947 u54 54),Z3380⟩,⟨⟨(R u7 Z317 7),(R (R Z5364 u102 102) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6884,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u46 Z2364 46) 62),Z3620⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5514 u93 93) u112 112),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1384,(R (R Z7255 u28 28) u116 116),Z1384,Z1384⟩,(R Z2663 u116 116),Z4092⟩,⟨⟨(R u7 Z719 7),(R (R Z5660 u100 100) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R Z7753 u28 28),Z1654,Z1654⟩,(R Z2927 u116 116),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5239,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5867 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2016 71),Z3441⟩,⟨⟨Z334,(R Z5398 u112 112),Z334,Z334⟩,⟨(R Z1207 u20 20),Z6902,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3691⟩,⟨⟨(R u76 Z574 76),(R (R Z5537 u93 93) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7429,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u117 Z2757 117),Z4263⟩,⟨⟨Z774,(R (R Z5690 u100 100) u112 112),Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z7848 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3019 57),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5267 u102 102) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R Z6791 u116 116),Z1076,Z1076⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3519⟩,⟨⟨(R u71 Z366 71),(R Z5436 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z6964,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨Z625,(R (R Z5576 u93 93) u127 127),Z625,Z625⟩,⟨Z1554,(R Z7491 u28 28),Z1554,Z1554⟩,Z2830,Z4350⟩,⟨⟨(R u1 Z817 1),(R (R Z5725 u102 102) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1813 u100 100) u107 107),(R u126 Z3203 126),(R (R Z4967 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5006 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1897 u53 53),Z3339⟩,⟨⟨Z294,(R Z5340 u100 100),Z294,Z294⟩,⟨Z1128,Z6856,Z1128,Z1128⟩,Z2310,Z3589⟩,⟨⟨(R u65 Z430 65),(R Z5481 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z7158,Z1358,Z1358⟩,Z2626,Z3880⟩,⟨⟨Z692,Z5629,Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7690 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2897,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5203,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R Z5844 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1986 7),Z3386⟩,⟨⟨(R u71 Z321 71),(R Z5368 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6888,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2404,Z3645⟩,⟨⟨Z483,(R (R (R Z5521 u93 93) u100 100) u102 102),Z483,Z483⟩,⟨Z1389,Z7273,Z1389,Z1389⟩,Z2668,Z4098⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z7760 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2941 57),(R Z4662 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5250 u100 100),Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),Z6741,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2022 71),Z3469⟩,⟨⟨(R u7 Z338 7),(R Z5407 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),Z6916,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2463,Z3750⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R (R Z5552 u93 93) u107 107) u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7451 u28 28) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R u117 Z2766 117) u125 125),(R Z4285 u112 112)⟩,⟨⟨(R Z783 u12 12),(R Z5695 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1734 u42 42),(R u57 Z3029 57),Z4946⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5287,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6810,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3528⟩,⟨⟨(R u71 Z370 71),(R (R Z5447 u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z6972 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2560,Z3829⟩,⟨⟨(R Z646 u93 93),(R Z5590 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1560,(R Z7568 u28 28),Z1560,Z1560⟩,Z2842,(R Z4371 u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5732 u102 102) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1817 u107 107),(R (R Z3232 u61 61) u64 64),(R Z4974 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4990 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5738 u102 102),Z859,Z859⟩,Z1825,(R u126 Z3305 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5297 u112 112) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z6831,Z1108,Z1108⟩,(R u121 (R u106 Z2117 106) 121),Z3547⟩,⟨⟨(R u1 Z395 1),(R (R Z5455 u102 102) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6999 u28 28) u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨Z653,(R (R Z5599 u102 102) u107 107),Z653,Z653⟩,⟨Z1574,(R Z7590 u28 28),Z1574,Z1574⟩,(R u117 Z2854 117),(R (R Z4396 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5027 u107 107) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,(R Z5817 u112 112),Z915,Z915⟩,Z1928,Z3355⟩,⟨⟨(R u7 Z304 7),(R (R Z5354 u100 100) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z6866,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2344 u110 110) u125 125),Z3610⟩,⟨⟨(R u76 Z467 76),(R Z5491 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1369,Z7193,Z1369,Z1369⟩,Z2655,Z3915⟩,⟨⟨(R Z704 u110 110),Z5638,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1640,(R (R Z7739 u28 28) u116 116),Z1640,Z1640⟩,Z2912,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1995 7),Z3415⟩,⟨⟨(R u71 Z327 71),(R Z5384 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6893,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2413,Z3658⟩,⟨⟨Z512,(R (R Z5529 u93 93) u100 100),Z512,Z512⟩,⟨(R u84 Z1422 84),(R Z7322 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2677,Z4221⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z7794 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5259 u102 102) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z6759,Z1023,Z1023⟩,Z2044,Z3498⟩,⟨⟨(R u7 Z343 7),(R (R Z5420 u93 93) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),Z6939,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 Z2515 57),Z3776⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5563 u93 93),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1541 126),(R Z7459 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 (R u117 Z2800 117) 126),(R Z4311 u127 127)⟩,⟨⟨(R u76 Z795 76),(R (R Z5701 u100 100) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1770,(R u121 Z3059 121),(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4995 u100 100) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R Z5744 u102 102),Z884,Z884⟩,Z1834,Z3320⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5320 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z6842 u28 28),Z1118,Z1118⟩,(R u108 (R u106 Z2164 106) 108),Z3566⟩,⟨⟨(R u65 Z415 65),(R Z5459 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z7025 u116 116),Z1331,Z1331⟩,(R Z2611 u122 122),Z3861⟩,⟨⟨(R u46 Z659 46),(R Z5603 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7595 u28 28) u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u117 Z2863 117),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5039 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R Z5822 u112 112) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1937,Z3373⟩,⟨⟨(R u7 Z309 7),(R Z5358 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R Z6876 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u46 Z2356 46) 62),Z3615⟩,⟨⟨(R u106 Z476 106),(R Z5507 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1376,(R Z7250 u28 28),Z1376,Z1376⟩,(R Z2660 u116 116),Z4057⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5656 u100 100) u102 102) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,(R Z7749 u28 28),Z1650,Z1650⟩,Z2924,(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5228 u93 93) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R Z5860 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2010 71),Z3427⟩,⟨⟨(R u71 Z331 71),Z5392,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,Z6898,Z1198,Z1198⟩,(R (R Z2449 u107 107) u112 112),Z3672⟩,⟨⟨(R u76 Z522 76),(R (R Z5534 u93 93) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7378,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2689 u20 20),(R Z4251 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5686 u100 100) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z7826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2963 121),(R Z4926 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5263 u102 102),Z141,Z141⟩,⟨(R u117 Z1056 117),Z6785,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2054,Z3505⟩,⟨⟨(R u71 Z363 71),(R Z5431 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z6945,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2541 121),Z3789⟩,⟨⟨Z609,(R (R (R Z5570 u93 93) u112 112) u124 124),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z7481 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2813 126),(R Z4342 u112 112)⟩,⟨⟨(R Z808 u112 112),(R (R Z5717 u102 102) u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,Z1790,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5001 u100 100) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R (R Z5751 u102 102) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1871,Z3326⟩,⟨⟨Z269,(R Z5332 u93 93),Z269,Z269⟩,⟨Z1125,Z6848,Z1125,Z1125⟩,(R Z2212 u44 44),Z3574⟩,⟨⟨(R u65 Z424 65),(R (R Z5474 u107 107) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u122 122),(R Z7150 u116 116),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2620,Z3866⟩,⟨⟨Z680,(R (R Z5624 u107 107) u127 127),Z680,Z680⟩,⟨(R (R Z1605 u93 93) u127 127),Z7626,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2884,(R (R Z4477 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5197 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R Z5840 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1977,Z3382⟩,⟨⟨(R u71 Z318 71),(R Z5365 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6885,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u46 Z2368 46) 62),Z3633⟩,⟨⟨(R u76 Z480 76),(R Z5515 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1385,(R Z7256 u28 28),Z1385,Z1385⟩,(R Z2664 u116 116),(R Z4093 u112 112)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,(R Z7754 u28 28),Z1655,Z1655⟩,(R Z2929 u116 116),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5240 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R (R Z5868 u124 124) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2018 71),Z3443⟩,⟨⟨(R u7 Z335 7),(R Z5400 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z6908,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2453 u107 107) u127 127),Z3692⟩,⟨⟨(R u76 Z577 76),(R (R Z5539 u93 93) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7446 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u117 Z2758 117),(R Z4266 u100 100)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1706,(R u57 Z3020 57),(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5283 u107 107) u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1077,Z6798,Z1077,Z1077⟩,(R (R Z2079 u100 100) u102 102),Z3521⟩,⟨⟨(R u71 Z367 71),Z5437,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z6965,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨Z629,(R Z5578 u93 93),Z629,Z629⟩,⟨Z1557,(R Z7524 u28 28),Z1557,Z1557⟩,Z2832,Z4359⟩,⟨⟨(R u1 Z823 1),(R Z5726 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1814 u100 100),(R u126 Z3208 126),(R (R Z4968 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5007 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z5802 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u117 Z1911 117),Z3341⟩,⟨⟨(R Z295 u102 102),(R Z5341 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,Z6858,Z1129,Z1129⟩,Z2334,Z3591⟩,⟨⟨(R u65 Z431 65),Z5482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z7165 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2632,Z3881⟩,⟨⟨(R Z700 u110 110),(R Z5632 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7695 u28 28) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5207 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R Z5845 u112 112) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1987 7),Z3388⟩,⟨⟨(R u71 Z322 71),(R Z5370 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6889,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2407,Z3647⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1390,(R Z7276 u116 116),Z1390,Z1390⟩,Z2669,(R Z4114 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5674 u100 100) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z7761 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2946 57),(R (R Z4665 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5251 u100 100) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6743,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2023 71),Z3470⟩,⟨⟨(R u7 Z339 7),Z5409,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z6917,Z1222,Z1222⟩,(R u46 Z2469 46),Z3753⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5553 u93 93) u107 107),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7452 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R u117 Z2767 117) u125 125),(R Z4287 u112 112)⟩,⟨⟨(R Z784 u12 12),(R (R Z5696 u100 100) u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,(R u106 Z1746 106),(R u57 Z3030 57),Z4947⟩⟩,⟨⟨⟨Z194,(R Z5292 u112 112),Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),Z6811,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2083,Z3530⟩,⟨⟨Z386,(R Z5448 u100 100),Z386,Z386⟩,⟨(R Z1282 u93 93),Z6975,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2570,Z3830⟩,⟨⟨Z647,(R (R Z5591 u100 100) u112 112),Z647,Z647⟩,⟨Z1564,(R Z7576 u116 116),Z1564,Z1564⟩,Z2843,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u65 Z847 65),(R (R Z5733 u102 102) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1819,(R (R Z3233 u61 61) u64 64),(R (R Z4978 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4991 u100 100) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5740 u102 102),Z864,Z864⟩,Z1828,(R (R (R Z3315 u112 112) u124 124) u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5315 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z6834,Z1112,Z1112⟩,(R u121 (R u106 Z2119 106) 121),Z3550⟩,⟨⟨(R u1 Z396 1),(R Z5456 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7016,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),Z3858⟩,⟨⟨Z654,(R Z5600 u102 102),Z654,Z654⟩,⟨Z1584,(R Z7591 u28 28),Z1584,Z1584⟩,(R u117 Z2855 117),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5029 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5818 u112 112),Z917,Z917⟩,Z1931,Z3357⟩,⟨⟨(R u7 Z305 7),(R Z5355 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z6867 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2345 u110 110) u125 125),Z3611⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5492 u112 112) u124 124),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1372,Z7196,Z1372,Z1372⟩,Z2657,Z3923⟩,⟨⟨Z705,(R Z5642 u127 127),Z705,Z705⟩,⟨Z1642,(R Z7741 u28 28),Z1642,Z1642⟩,Z2913,(R (R Z4547 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5223 u93 93) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z5854,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1996 7),Z3422⟩,⟨⟨(R u71 Z328 71),(R (R Z5388 u107 107) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6894,Z1182,Z1182⟩,Z2418,Z3661⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5530 u93 93) u100 100) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1423 76),(R Z7333 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2678,Z4224⟩,⟨⟨(R u71 Z745 71),(R (R Z5680 u100 100) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z7798,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2957 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5260 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z6762 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2047,Z3500⟩,⟨⟨(R u7 Z344 7),(R Z5423 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1232,Z6940,Z1232,Z1232⟩,(R u57 Z2516 57),Z3778⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5566 u93 93) u112 112),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1542 126),Z7469,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 (R u117 Z2803 117) 126),Z4319⟩,⟨⟨(R u76 Z796 76),(R (R Z5705 u100 100) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1773,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4955 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4996 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z5745 u102 102) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1837,Z3321⟩,⟨⟨Z247,Z5321,Z247,Z247⟩,⟨Z1121,(R Z6843 u28 28),Z1121,Z1121⟩,(R u108 (R u106 Z2177 106) 108),Z3568⟩,⟨⟨(R u65 Z418 65),(R Z5461 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u122 122),(R Z7029 u116 116),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R (R Z2612 u116 116) u122 122),Z3862⟩,⟨⟨Z663,(R Z5605 u102 102),Z663,Z663⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7596 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u117 Z2864 117),(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5040 u112 112) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z5823,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u46 Z1939 46),Z3375⟩,⟨⟨(R u7 Z314 7),(R Z5360 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z6881 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 (R u46 Z2358 46) 62),Z3616⟩,⟨⟨(R u76 Z477 76),(R (R Z5509 u93 93) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1378,(R Z7251 u28 28),Z1378,Z1378⟩,(R Z2661 u116 116),Z4059⟩,⟨⟨(R u7 Z714 7),(R (R Z5657 u100 100) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z7751 u28 28),Z1652,Z1652⟩,(R Z2925 u116 116),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5234 u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z5861 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2012 71),Z3428⟩,⟨⟨(R u71 Z332 71),Z5394,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z6899 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3689⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5535 u93 93) u102 102) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1431 84),(R Z7413 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2691 u20 20),Z4255⟩,⟨⟨(R u71 Z751 71),(R (R Z5687 u100 100) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z7830 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5265 u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u117 Z1062 117),Z6786,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2055,Z3506⟩,⟨⟨(R u71 Z364 71),(R Z5432 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),Z6959,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2542 121),Z3799⟩,⟨⟨Z620,(R (R (R Z5571 u93 93) u112 112) u127 127),Z620,Z620⟩,⟨(R Z1547 u93 93),Z7482,(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u126 Z2816 126),(R Z4344 u112 112)⟩,⟨⟨Z811,(R (R Z5722 u102 102) u107 107),Z811,Z811⟩,Z1791,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5004 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R (R (R Z5752 u102 102) u124 124) u127 127),Z895,Z895⟩,Z1893,Z3333⟩,⟨⟨Z287,(R (R Z5333 u93 93) u112 112),Z287,Z287⟩,⟨Z1126,Z6849,Z1126,Z1126⟩,Z2295,Z3575⟩,⟨⟨(R u65 Z427 65),(R Z5475 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u122 122),Z7153,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2623,Z3868⟩,⟨⟨Z683,(R Z5625 u112 112),Z683,Z683⟩,⟨Z1606,(R Z7645 u28 28),Z1606,Z1606⟩,Z2885,(R (R Z4479 u100 100) u107 107)⟩⟩,⟨⟨⟨Z35,Z5200,Z35,Z35⟩,⟨(R u84 Z945 84),(R (R Z5841 u112 112) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1981 7),Z3384⟩,⟨⟨(R u71 Z319 71),(R (R Z5366 u102 102) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z6886,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2401,Z3642⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5516 u93 93),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1386,Z7259,Z1386,Z1386⟩,Z2665,(R Z4095 u112 112)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,(R (R Z7757 u28 28) u116 116),Z1657,Z1657⟩,(R Z2930 u116 116),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5247 u100 100) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),Z6713,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2019 71),Z3445⟩,⟨⟨(R u7 Z336 7),(R (R Z5401 u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z6910,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u46 Z2456 46),Z3696⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R (R Z5540 u93 93) u102 102) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1461,(R Z7447 u28 28),Z1461,Z1461⟩,(R u117 Z2761 117),(R Z4271 u102 102)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5692 u100 100) u112 112) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1712,(R u57 Z3021 57),Z4944⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5285 u112 112),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1079,(R Z6804 u116 116),Z1079,Z1079⟩,(R (R Z2080 u102 102) u112 112),Z3522⟩,⟨⟨(R u71 Z368 71),(R (R Z5443 u100 100) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z6969 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3825⟩,⟨⟨Z632,(R (R Z5579 u93 93) u124 124),Z632,Z632⟩,⟨Z1558,(R Z7526 u28 28),Z1558,Z1558⟩,Z2833,(R Z4361 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5730 u102 102) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1815 u100 100) u107 107),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4972 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5009 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z5814 u107 107) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u117 Z1914 117),Z3351⟩,⟨⟨(R Z296 u102 102),Z5344,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R Z6861 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2336,Z3593⟩,⟨⟨Z436,Z5485,Z436,Z436⟩,⟨(R Z1364 u28 28),Z7173,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2634,Z3882⟩,⟨⟨(R Z701 u110 110),(R Z5633 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1635,(R Z7730 u116 116),Z1635,Z1635⟩,(R (R Z2900 u54 54) u64 64),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5211 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R (R Z5846 u112 112) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1990 7),Z3390⟩,⟨⟨(R u71 Z324 71),(R (R Z5371 u102 102) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6890,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2409,Z3649⟩,⟨⟨(R u106 Z485 106),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1391,(R Z7285 u116 116),Z1391,Z1391⟩,Z2671,Z4191⟩,⟨⟨(R u71 Z736 71),(R (R Z5675 u100 100) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R Z7762 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2947 57),(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5253 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6746 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2030,Z3471⟩,⟨⟨(R u7 Z340 7),(R Z5411 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z6934,Z1223,Z1223⟩,(R (R Z2479 u44 44) u64 64),Z3756⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5559 u93 93) u112 112),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7454,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R u117 Z2769 117) u125 125),(R Z4288 u112 112)⟩,⟨⟨(R u76 Z785 76),(R (R Z5697 u100 100) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u106 Z1758 106),(R u57 Z3031 57),(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5293 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z6813,Z1103,Z1103⟩,(R u57 Z2097 57),Z3531⟩,⟨⟨Z387,(R Z5451 u100 100),Z387,Z387⟩,⟨Z1288,(R Z6980 u116 116),Z1288,Z1288⟩,Z2576,Z3833⟩,⟨⟨(R Z649 u93 93),(R Z5593 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1566,(R Z7578 u28 28),Z1566,Z1566⟩,(R Z2848 u53 53),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z5735 u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1821,(R (R Z3234 u61 61) u64 64),(R Z4979 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22480 ok22480)
