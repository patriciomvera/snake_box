import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38828 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440987) (lf 8191291207615796346916) (lf 155653)) (node (lf 2886000675) (lf 1053928081825431576) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8412580087702768582708) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 1103503964563554326) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 123154362794008) (lf 8191246189211708604484) (lf 1155085)) (node (lf 101166211170440) (lf 1053965465221333016) (lf 101166211170440) (lf 101166211170440)) (node (lf 129756332376204) (lf 8412670160794827784246) (lf 129756332376204) (lf 129756332376204)) (node (lf 140203907735787) (lf 91268592222216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 864790088797028359) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 8486457122796149047324) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109332) (lf 8855464081656258527296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798647) (lf 8781541968785162420236) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698143899) (lf 1008922871206674439) (lf 14698143899) (lf 14698143899)) (node (lf 136902151184565) (lf 8633941012189639344172) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 1053968763756265558) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 7969849206241004863510) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424615) (lf 891813892698193962) (lf 1335443)) (node (lf 55528894275619) (lf 864790088797028376) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 1008905279020646452) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 16443277380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 819740903148535836) (lf 8781650087062056714310) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 6715389547731715719196) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 8855419040162426601526) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762365821102) (lf 1071957875511640072) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339626131) (lf 1035926879670681652) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 8855419025868775440412) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882133) (lf 1035944469373567060) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437688) (lf 8191075026037589147668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321998758028) (lf 131950455947350) (lf 86321998758028) (lf 86321998758028)) (node (lf 434221) (lf 1035922479141011500) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 9371972930014716657754) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 118757322850326) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 12752191550) (lf 10000343173)) (node (lf 15369347237) (lf 954868679756480536) (lf 15369347237) (lf 15369347237)) (node (lf 5973352519) (lf 8634085131775761973300) (lf 5973352519) (lf 5973352519)) (node (lf 130307900137643) (lf 5903624711100845686792) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1140957193) (lf 1080949681536499740) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 8043591149838238384156) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 9150666024534118629430) (lf 15101206673) (lf 15101206673)) (node (lf 132506990543024) (lf 122054918258696) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 30238650343447) (lf 100064618528822) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 9371999917527620468764) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 9150593983432754987092) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271870) (lf 114359142055956) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966579355) (lf 1053965467167572064) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117039) (lf 9150593961442522431532) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709957996704) (lf 9150639026026098540640) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178801) (lf 891813892027105312) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3383707) (lf 972891881070067792) (lf 1368199)) (node (lf 15503581351) (lf 1080980466318344216) (lf 15503581351) (lf 15503581351)) (node (lf 15772246211) (lf 9150666023434607001652) (lf 15772246211) (lf 15772246211)) (node (lf 1941733) (lf 82472499068936) (lf 1941733) (lf 1941733))) (node (node (lf 11879587985) (lf 94563771711495) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 8855256896282189807644) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1116998268757917760) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 87970325725196) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 981890277923356679) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 1026940568519524438) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761))) (node (node (lf 123705863954589) (lf 1080992560946429963) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389089) (lf 9372062976718496792620) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 9372063008604333998182) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 114359947362336) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 12349390886) (lf 1106053)) (node (lf 11208532131) (lf 810742494416699416) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150449850652492824628) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 1103490770692259866) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9887652997285959254020) (lf 126450682494987) (lf 114362363281476) (lf 9887652997285959254020)) (node (lf 58827026571307) (lf 1035953265466703896) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 9150539923744552026166) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 828759097586614280) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29138736029715) (lf 954862086109429812) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 9371900838335818137628) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 8855473088855513284672) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 5903633724897170210836) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1026937269984591883) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259563) (lf 954857684774584364) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862875) (lf 1117021358502264918) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 7969876227838769135638) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3391851) (lf 882806693846089776) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1008905279020367896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912860231) (lf 1080962874132316212) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 16443293766) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 85770967367708) (lf 118761215164496) (lf 1433745)) (node (lf 3288703013) (lf 8043555121041219354652) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 8634085132875273601078) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 107761266884616) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 1080962874132037643) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482931) (lf 8486511165991677591580) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 1144030862041071700) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007277) (lf 6494019607249497178132) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 1008926172358901850) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1144008871808516140) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 8855491117547673960538) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 972878684917268506) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 972885284000301124) (lf 11074117765)) (node (lf 99517413499013) (lf 1026926274868150296) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436383241) (lf 8486529193584326639668) (lf 5436383241) (lf 5436383241)) (node (lf 1071986469458690250) (lf 7674512142180183867400) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731785) (lf 1144000076319801372) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 8633886960198017777692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 8412670166292385923136) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 6715425585324827770924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034163412) (lf 9150611997831264501844) (lf 15034163412) (lf 15034163412)) (node (lf 3162371) (lf 7969687076654419230742) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104918) (lf 1035953265466703883) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 8855464070661142249516) (lf 17114325175) (lf 17114325175)) (node (lf 6913040483) (lf 8855473108646722584676) (lf 6913040483) (lf 6913040483)) (node (lf 3309875) (lf 1071957877122252832) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 14497022040) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 123151745466392) (lf 11879637157) (lf 11879637157)) (node (lf 14027415749) (lf 864791189785149494) (lf 14027415749) (lf 14027415749)) (node (lf 62129856929895) (lf 828750301493461000) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 981879285827190828) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8043645193033766928412) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 8634058116775067467840) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 7453250294686092181516) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233353) (lf 1026926274868150283) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1144034160575987798) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 6494019608349008805910) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454621) (lf 1117024658043895920) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624272032) (lf 8043600170231632674868) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 1103463281693196296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 130852622024736) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8191291208715307974694) (lf 1597573)) (node (lf 11476983971) (lf 981879282806915096) (lf 11476983971) (lf 11476983971)) (node (lf 6778691653) (lf 8265096207105371308084) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563297027211302) (lf 16443015204) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10537279629) (lf 136348770959384) (lf 130855037943876) (lf 10537279629)) (node (lf 11611234467) (lf 1144039658134208536) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 1026920777310191670) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 855785093397463048) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29138736029701) (lf 981883680853491719) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030833297) (lf 1035913683047989276) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 9150639008433912496192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050661371723958) (lf 7674521155976508391444) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214830101) (lf 1053958868151468043) (lf 2214830101) (lf 2214830101)) (node (lf 12752142506) (lf 8486457131592242069548) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 8412724223781565628506) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490073) (lf 7969885235038023893014) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 7969876242132420296752) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 1080962874132037656) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 113263053914246) (lf 8412697181293080428596) (lf 113263053914246) (lf 113263053914246)) (node (lf 58830516477995) (lf 1103512765488545886) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 1008892087498440732) (lf 122060286967896) (lf 1695883)) (node (lf 97318390292645) (lf 8633850931400998748188) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965263) (lf 8855464076158700388406) (lf 7583965263) (lf 7583965263)) (node (lf 202317723467824) (lf 8191246156226359771144) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 954848892909928580) (lf 1116991671687872523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 9371954881531346681884) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 8634058127770183745620) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640414) (lf 12349243412) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672799) (lf 8634058105779951190060) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738332016672) (lf 9372026973210245202010) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162407) (lf 8191327230915257237530) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 909835988728627270) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1116998268757737496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 9371972909123995729972) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071985919098699946) (lf 8781316786604770230280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436219409) (lf 810742494416699403) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 7084369465202851627036) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 9150539929242110165056) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7231799293808627335180) (lf 2023669) (lf 2023669))) (node (node (lf 100065692762246) (lf 1116992771199516683) (lf 100065692762246) (lf 100065692762246)) (node (lf 30239992635415) (lf 8043591158634331406380) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 9371981933915436531796) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293443) (lf 7674566193072293806102) (lf 3293443) (lf 3293443))) (node (node (lf 53328528777241) (lf 1144039658134208523) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833759) (lf 8855473077860397006892) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 9150639028225121796196) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 7674728328156437577760) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 98965106622488) (lf 15973417070) (lf 106507)) (node (lf 12416508041) (lf 139646433148952) (lf 12416508041) (lf 12416508041)) (node (lf 13624713357) (lf 8486367065097252634678) (lf 13624713357) (lf 13624713357)) (node (lf 69826572574823) (lf 8191075019440519381000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 8633941003393546321948) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 8412724209487914467392) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523817079) (lf 891813890684928012) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573015638421438472) (lf 1053947873035026439) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653868811560468630) (lf 9150404810258172526636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 1080987063388209238) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 882806692101259286) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079196) (lf 810733698323546136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 8633895980591412068404) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1103490769752735756) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 96768029491236) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 118758396592166) (lf 1597575)) (node (lf 15235113123) (lf 1080958476085461016) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 8855392017465150701620) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1103500668712976446) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11610988677) (lf 810733698323546119) (lf 8781587036667273412678) (lf 11610988677)) (node (lf 15771984035) (lf 1144042956669141016) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 1116992771199778870) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 936849886690279432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122309) (lf 1026919677798285319) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607889) (lf 8265123215508996046876) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038389123694614) (lf 9372062987713613070400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 206716307161176) (lf 828750302298767380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86322065875085) (lf 125353386082390) (lf 86322065875085) (lf 86322065875085)) (node (lf 104465551409306) (lf 9371900847131911159852) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144037465621479582) (lf 9371954915616207143002) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277083) (lf 8191291199919214952470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 130853695766576) (lf 2483200005)) (node (lf 99517413499043) (lf 954863182198259736) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 9150566944242804670516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 7305541231908302716936) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 6715425576528734748700) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206735) (lf 9150620988537844842550) (lf 15101206735) (lf 15101206735)) (node (lf 132507124990160) (lf 8191291192222633558024) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 954862087519248516) (lf 864791193073483830) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557187621) (lf 8634112140179386712092) (lf 3557187621) (lf 3557187621)) (node (lf 5973385241) (lf 8412724220483030745172) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388927) (lf 7674737328758622568468) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819112095) (lf 1117012562409111563) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 8412724198492798189612) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 9371972933313251541088) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 7969786161343779700768) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3187075) (lf 13289062470) (lf 319495)) (node (lf 10846928735012479320070) (lf 1008922871206674456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198019) (lf 9371981916323250487348) (lf 13893198019) (lf 13893198019)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026940557) (lf 864785695783780396) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8264961085922410414108) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 1026926274868330560) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 954868683447631936) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 8633886968994110799916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 9150666041026793046100) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 6272631657866327261206) (lf 3482023) (lf 3482023))) (node (node (lf 87045020344130017658339344) (lf 1117019159478976523) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592289) (lf 9150638997438796218412) (lf 4362592289) (lf 4362592289)) (node (lf 15772459235) (lf 9372063007504822370404) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 105562444922904) (lf 114361960628286) (lf 1155211)) (node (lf 12416589961) (lf 1117012562409111576) (lf 12416589961) (lf 12416589961)) (node (lf 15906513037) (lf 9371810780636921724982) (lf 15906513037) (lf 15906513037)) (node (lf 69826438324327) (lf 7305649318299359805448) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 1116987274648551468) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 954848888681562140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 9150593972437638709312) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 7969876222341210996748) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194837147) (lf 1116998269764829248) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 8043645201829859950636) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 1053967664244621398) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 999900282413105174) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 85767678558232) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 7822284277342989189172) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 16442884116) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473751) (lf 7674728330355460833316) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 114360215797796) (lf 286725)) (node (lf 3422871587) (lf 1080949679992307736) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8486367063997741006900) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 16442900502) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 123151744958475) (lf 108864805060676) (lf 80999653353768227677749252)) (node (lf 101166882275464) (lf 1080987063388209176) (lf 101166882275464) (lf 101166882275464)) (node (lf 129755929673868) (lf 8486457137089800208438) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192090831) (lf 6494019600652427411464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 864790093561856052) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 8634031075386093895708) (lf 16174686383) (lf 16174686383)) (node (lf 1098995421161226388) (lf 9150611986836148224064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 114358605185036) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1008922873824018516) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 8855301941074556616748) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 1080990361923141718) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 104463671476246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3457383) (lf 972878685991010346) (lf 1597587)) (node (lf 55528894341157) (lf 954862082686615576) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 1026919677798563892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071983720075411622) (lf 1103496271203270726) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 864776899422322716) (lf 130855172161606) (lf 1187979)) (node (lf 26941055131661) (lf 7084324429206577840156) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9150566945342316298294) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762097385646) (lf 8191210127429340741640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525670547) (lf 1053941277911760948) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 9150566931048665137180) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603545) (lf 1053958868151484500) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521802424) (lf 87970862596116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87971467526284) (lf 131950724382806) (lf 87971467526284) (lf 87971467526284)) (node (lf 434205) (lf 1053936877918928940) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 8634112174264247173210) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 122055857782806) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 891820490707484740) (lf 11074084997)) (node (lf 12148056197) (lf 105558888153112) (lf 12148056197) (lf 12148056197)) (node (lf 5436399625) (lf 8855446060660679245876) (lf 5436399625) (lf 5436399625)) (node (lf 131407411962059) (lf 6493920521460625080328) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 1116978478555529244) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 8264952078723155656732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 954868679890862144) (lf 16174948497) (lf 16174948497)) (node (lf 974947) (lf 130851011411976) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 981884783385329718) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 9150666010240467468316) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901657) (lf 9371954912317672259668) (lf 8120901657) (lf 8120901657)) (node (lf 140204243140798) (lf 118757188632596) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095703) (lf 1117015861950873696) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117023) (lf 9371954890327439704108) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 9371999954911015813216) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211569) (lf 972878685319921696) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3408255) (lf 999913478834339920) (lf 1630343)) (node (lf 15503646887) (lf 1117009263874179096) (lf 15503646887) (lf 15503646887)) (node (lf 15772377291) (lf 9372026952319524274228) (lf 15772377291) (lf 15772377291)) (node (lf 15906676909) (lf 828747002958528520) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 94567060389932) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 9371765730346996776988) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1144019866924793920) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 981890280943468608) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505339063) (lf 7822239236948668891180) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 1053962166686400598) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454623) (lf 1117021359509012586) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 7084369478396991160372) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 9150666053121420951658) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 8191327234213792120864) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7674728331454972461094) (lf 1138821)) (node (lf 11476967587) (lf 864785690750451736) (lf 11476967587) (lf 11476967587)) (node (lf 5704818755) (lf 9371810779537410097204) (lf 5704818755) (lf 5704818755)) (node (lf 13208400242012121219142) (lf 1103492969715548186) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95117487743109) (lf 131950455947288) (lf 8191327254005001420868) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 1053967664244621336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 9371900852629469298742) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 7305703361494888349704) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46730922074131) (lf 954862082686615563) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686381) (lf 981870486714236956) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 9150620994035402981440) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 6493929535256949604372) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830107) (lf 1035944469373550603) (lf 2214830107) (lf 2214830107)) (node (lf 12819259547) (lf 8043735273822407524396) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195679) (lf 1144042956669141078) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 8191237156723686408214) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3441003) (lf 891813893100847152) (lf 872488965)) (node (lf 10773348927599370608674) (lf 1026919677798285336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6912925767) (lf 1116991671688151092) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 1103500669920936016) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 981870486713761799) (lf 122059750096976) (lf 1695889)) (node (lf 26941055082509) (lf 8264916049926136627228) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 9371954895824997842998) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 7453376393276635529224) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117110136348821) (lf 1080962875944468532) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 8634085118581622439964) (lf 12148170915) (lf 12148170915)) (node (lf 8120901719) (lf 8265123246295321624660) (lf 8120901719) (lf 8120901719)) (node (lf 1999084) (lf 855785094202769428) (lf 1999084) (lf 1999084))) (node (node (lf 6375612447) (lf 1008926169741606923) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 8265123224305089069100) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315920) (lf 9150639022727563657306) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 12349292570) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 999906881764573252) (lf 13221601413)) (node (lf 125906229502117) (lf 1035933474257109016) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973254153) (lf 8634103146174271488052) (lf 5973254153) (lf 5973254153)) (node (lf 1071986469458690218) (lf 7969660047360073564168) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473609) (lf 1144000075715018763) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 8855247889082935050268) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 8486457142587358347328) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296204436) (lf 7084360466799689891884) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354476007636) (lf 9371972926716181774420) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1053967664244621323) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9150611975841031946284) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 9150621013826612281444) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 8191210140623480274976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907717) (lf 9059893259) (lf 1071975470918910040) (lf 9731907717)) (node (lf 12416508069) (lf 125351037157400) (lf 12416508069) (lf 12416508069)) (node (lf 15906513099) (lf 8043645207327418089526) (lf 15906513099) (lf 15906513099)) (node (lf 69826572574827) (lf 7231844327605877866504) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422724115) (lf 981879282806915083) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 8265006121918684200988) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 8855419045659984740416) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 93467883945996) (lf 2007253) (lf 2007253))) (node (node (lf 10330573015638421454868) (lf 1026926277485690944) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925142) (lf 8412535047308448284716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244874) (lf 1026943867054456918) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454609) (lf 1117024657037197323) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624206496) (lf 8264961099116549947444) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 16442785800) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 7010528450110397169700) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 114360350015526) (lf 1138823)) (node (lf 12013854883) (lf 1008900880973791256) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 8412670159695316156468) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 1103503965637296166) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11611021453) (lf 139647037456408) (lf 111063962566726) (lf 11611021453)) (node (lf 15772000427) (lf 1117019159478976536) (lf 15772000427) (lf 15772000427)) (node (lf 6375989323) (lf 1035927976699150390) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485263) (lf 882806691161735176) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074117) (lf 981883680853491723) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953460881) (lf 1053928081825906716) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 9371999937318829768768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 7969669061156398088212) (lf 2039929) (lf 2039929))) (node (node (lf 10477894764999764770828) (lf 1117009263874179083) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12752142490) (lf 8634031084182186917932) (lf 12752142490) (lf 12752142490)) (node (lf 140202699612319) (lf 8634085152666482901082) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522841) (lf 8191246163922941165590) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 107763951239216) (lf 1409392645)) (node (lf 11611185315) (lf 1116991671687872536) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 8486484157588052852788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 6051162634893771505672) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 1008892084880637963) (lf 8781650096957661364312) (lf 1302663)) (node (lf 97318390292621) (lf 8855211860285916020764) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150611981338590085174) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 108860778528776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087519248530) (lf 1144013269854748679) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466531) (lf 8634103132980131954716) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 8855419056655101018196) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 7674701299961603538964) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858207) (lf 1053962168632688730) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 8855419034664868462636) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401054597152) (lf 9372063002007264231514) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211559) (lf 7969732118148251156512) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3473785) (lf 936857586492899398) (lf 1105927)) (node (lf 1368103) (lf 1144019866924613656) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 8634112153373526245428) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177963) (lf 5903633718300100444168) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940489) (lf 810742500255236140) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 7822239228152575868956) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 9371900858127027437632) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 7674521151578461880332) (lf 2007267) (lf 2007267))) (node (node (lf 100066162565254) (lf 954868679756480519) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8855491114249139077204) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7969714098252183502870) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 1053968763756265483) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588483047582) (lf 9150620983040286703660) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181459523) (lf 9371999957110039068772) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 7969876233336327274528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 98965375057944) (lf 107764890763326) (lf 221195)) (node (lf 12416589989) (lf 1008926169741606936) (lf 12416589989) (lf 12416589989)) (node (lf 15906463885) (lf 8633941017687197483062) (lf 15906463885) (lf 15906463885)) (node (lf 62129856897071) (lf 87970057289736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3422773267) (lf 1035922479140667403) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446957) (lf 8855301932278463594524) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 8486511185782886891584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 972878683977744396) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1053947873035026443) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 9371765739143089799212) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1117015860944044118) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 891813891356016662) (lf 3162383) (lf 3162383))) (node (node (lf 8265006124671624773776) (lf 819740897712504856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 8855256909476329340980) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1103489670777962516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 972878685588357156) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 130853024677926) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1116987273641295896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369674949) (lf 9150539922645040398388) (lf 15369674949) (lf 15369674949)) (node (lf 131407143297191) (lf 16443228222) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611119757) (lf 810733703893778460) (lf 8191327255104513048646) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 1117024657037197336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 1144014369366655030) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017742) (lf 972878683709308936) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83417800140907063963435012) (lf 1026919680147488820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 8412697168098940895260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 981901273039814740) (lf 1777753) (lf 1777753)) (node (lf 25233924184) (lf 7231844334202947633172) (lf 25233924184) (lf 25233924184))) (node (node (lf 88521223348365) (lf 125351037157387) (lf 88521223348365) (lf 88521223348365)) (node (lf 532533) (lf 981879282807259180) (lf 532533) (lf 532533)) (node (lf 9371954918371161129118) (lf 8634103167064992415834) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293467) (lf 114359276273686) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 882809992917844030) (lf 4630683653)) (node (lf 125905692565667) (lf 100061329932312) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436399685) (lf 9371927873127721943092) (lf 5436399685) (lf 5436399685)) (node (lf 13355938164155175485482) (lf 7969624018563054534664) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 7084360458003596869660) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948559) (lf 8855491097756464660534) (lf 16174948559) (lf 16174948559)) (node (lf 132507124990128) (lf 114358336749576) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237015) (lf 864791188308672523) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 9150620974244193681436) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 8486511196778003169364) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 108861583835156) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966595743) (lf 1144034161180262490) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 8486511174787770613804) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 8855473106447699329120) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244331) (lf 96767761055776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3219847) (lf 1071965575314260038) (lf 581639)) (node (lf 10847144907794593103878) (lf 1026937269984591896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 8855491096656953032756) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 7674521149379438624776) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 954857684640038919) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8412535038512355262492) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1035933474257289280) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 8191048000041778364428) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 105562176667712) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 8855247897879028072492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 9372026969911710318676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795))) (node (node (lf 87046200935750735069642768) (lf 1117019160754192486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 9371999926323713490988) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7969885240535582031904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 116557292929048) (lf 8781587032269226901566) (lf 1269899)) (node (lf 828759099600830600) (lf 1144034160575987736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906414733) (lf 954863182332723254) (lf 15906414733) (lf 15906414733)) (node (lf 61030076833839) (lf 7969732104954111623176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8043735265026314502172) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 9371954901322555981888) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 107761535320076) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537361555) (lf 1116998268757737483) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034719) (lf 1080989262411497558) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293455) (lf 12349259798) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 1008892084880637976) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 864790090273521716) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 134702523662358) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490135) (lf 7969876235535350530084) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286739) (lf 3490139) (lf 118758262374436) (lf 286739)) (node (lf 6644097059) (lf 1116978477548142616) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 8633941016587685855284) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1103475377529241626) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887580933094851559428) (lf 125353386082328) (lf 111063828348996) (lf 9887580933094851559428)) (node (lf 101166882259080) (lf 1117015860944044056) (lf 101166882259080) (lf 101166882259080)) (node (lf 129756332327052) (lf 8634031089679745056822) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507192090799) (lf 7305676339897124077576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 864790088797028363) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 8855392004271011168284) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070629994644) (lf 9371972915721065496640) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114800375) (lf 118756651761676) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043492070650799079562) (lf 1008922871206674443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 1144040757645852758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277077) (lf 7305793441184017317910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3539303) (lf 12349423658) (lf 1597603)) (node (lf 55528357404677) (lf 98961818288152) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 1035926877187522612) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 1103500669249847366) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 864776894657298443) (lf 114362765934666) (lf 1187975)) (node (lf 3020251173) (lf 7822194192156302082076) (lf 3020251173) (lf 3020251173)) (node (lf 14966972619) (lf 9371927874227233570870) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 104462731952136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136283283) (lf 1053941275965161483) (lf 117110136283283) (lf 117110136283283)) (node (lf 11289650596080848748562) (lf 9371927859933582409756) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 6510288983) (lf 1080980466318360660) (lf 6510288983) (lf 6510288983)) (node (lf 1121531563521802424) (lf 6272631656766815633428) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846491) (lf 136348502523990) (lf 2214846491) (lf 2214846491)) (node (lf 368669) (lf 1080958476085805100) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 9150621008329054142554) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 130851950936086) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 909834889216999492) (lf 13221568645)) (node (lf 15369412773) (lf 981890277923356696) (lf 15369412773) (lf 15369412773)) (node (lf 5973270537) (lf 9150593965840568942644) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 1116978477548142603) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 8412526031313100505116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 8043735284817523802176) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 81373255860236) (lf 974931) (lf 974931))) (node (node (lf 47832446984211) (lf 1008906381149601846) (lf 47832446984211) (lf 47832446984211)) (node (lf 1098979476296319140) (lf 9372026939125384740892) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930389) (lf 8634103163766457532500) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203706269886) (lf 122055723565076) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966579351) (lf 1117015860944044043) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 8486529189186280128556) (lf 12819292335) (lf 12819292335)) (node (lf 123709555343520) (lf 9372026976508780085344) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244337) (lf 999900283084193824) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3441023) (lf 13960151120) (lf 1122313)) (node (lf 127005875298467) (lf 1144030862041055256) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 9372062981116543303732) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941677) (lf 84671522357256) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 94563771711499) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 7822284264148849655836) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 8265123235300205346880) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1108019663920054450) (lf 90169349013516) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233365) (lf 981890277923356683) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322663) (lf 819749695953223724) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1080983764853276758) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7969741119849947774998) (lf 3227913) (lf 3227913))) (node (node (lf 106113677893777) (lf 1117021358502264843) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 7822239241346715402292) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 9372063010803357253738) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 118757993938976) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 7674737338654227218470) (lf 1204357)) (node (lf 12013838499) (lf 954857684640038936) (lf 12013838499) (lf 12013838499)) (node (lf 6778560579) (lf 954862082821095476) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219110) (lf 1103500666699710496) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9731940485) (lf 136348502523928) (lf 118760409858116) (lf 9731940485)) (node (lf 11745468587) (lf 1080989262411497496) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 981884780365398070) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 7969786148149640167432) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 29139004497941) (lf 98961818288135) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 1008892084881113116) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 9371981922920320254016) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 828744804740546580) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946378261) (lf 1053958868151468039) (lf 1946378261) (lf 1946378261)) (node (lf 12819194011) (lf 8265096202707324796972) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862863) (lf 1117024657037197398) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408153) (lf 107762206408726) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 12349472816) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 1035926877187244056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 1144013269855027252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 1103503968992739416) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 981870486713761803) (lf 8781650092559614853200) (lf 1302667)) (node (lf 3288702989) (lf 8412490002516081475612) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 8486529194683838267446) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 7674737322161552801800) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117110136283269) (lf 1116991671687872519) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 8855446047466539712540) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 8412697198885266473044) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 891813891221798932) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1026940570868416602) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 8412697176895033917484) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457315872) (lf 9371999951612480929882) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260709) (lf 107762474844186) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 13154844740) (lf 11074183301)) (node (lf 125905692565637) (lf 1053947873035026456) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973352457) (lf 8855464075059188760628) (lf 5973352457) (lf 5973352457)) (node (lf 1071986469458493610) (lf 8191020976244990836744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957257) (lf 810742494416699399) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 9150395794262824747036) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8634031095177303195712) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 1053942377423388726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 16644776148) (lf 8634112170965712289876) (lf 16644776148) (lf 16644776148)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 53328528793625) (lf 1080989263955099748) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 9371972904725949218860) (lf 17114325151) (lf 17114325151)) (node (lf 6778806339) (lf 9371981942711529554020) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 104464342564896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 98965106622475) (lf 14899675230) (lf 79174032212100)) (node (lf 11208532105) (lf 131948912230424) (lf 11208532105) (lf 11208532105)) (node (lf 14027415693) (lf 8265006136212335362102) (lf 14027415693) (lf 14027415693)) (node (lf 62129856929871) (lf 7674566185375712411656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 1008900880973791239) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8412580074508629049372) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 9150566950839874437184) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007221) (lf 7010555458514021908492) (lf 2007221) (lf 2007221))) (node (node (lf 10330573011789929414664) (lf 1035933476472012864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 8633895976193365557292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244826) (lf 1035951066443415638) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195149) (lf 7969786155846221561878) (lf 3195149) (lf 3195149))) (node (node (lf 864779649745649808) (lf 1144050653250650123) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115221553312) (lf 8412535051706494795828) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542276) (lf 1103466580496564236) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473749) (lf 93469494558756) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 8781587019075087368230) (lf 1204359)) (node (lf 15235080355) (lf 1026915279751708696) (lf 15235080355) (lf 15235080355)) (node (lf 14295802051) (lf 8486457135990288580660) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1103489672657010736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 774704906874748956) (lf 8191291226307494019142) (lf 95118293049477)) (node (lf 11745452195) (lf 1144040757645852696) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 1053942375477067830) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485231) (lf 891813890416492552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 1008905281637974068) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174817457) (lf 1080949679992782876) (lf 16174817457) (lf 16174817457)) (node (lf 103367511405016791359471638) (lf 9150666030031676768320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 82473304375316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223397525) (lf 123154362794070) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752076954) (lf 8855392013067104190508) (lf 12752076954) (lf 12752076954)) (node (lf 1144037465621479630) (lf 8855446081551400173658) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162395) (lf 108861718052886) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 108863462883376) (lf 2483134469)) (node (lf 12148056227) (lf 1144013269854748696) (lf 12148056227) (lf 12148056227)) (node (lf 126457193447558) (lf 8634058110177997701172) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545429098538) (lf 6272523563778688778248) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 1008892087766876188) (lf 130856380121176) (lf 1433735)) (node (lf 130304007577771) (lf 9150359765465805717532) (lf 130304007577771) (lf 130304007577771)) (node (lf 7584096337) (lf 9371972910223507357750) (lf 7584096337) (lf 7584096337)) (node (lf 132507191877809) (lf 111059801817096) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087049461892) (lf 1144013270459334708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466515) (lf 8855464061865049227292) (lf 1466515) (lf 1466515)) (node (lf 53332287332377) (lf 9150566961834990714964) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563509310) (lf 104463537258516) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829787) (lf 1080983766396960858) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719620923834398) (lf 9150566939844758159404) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179345) (lf 8855464099248444571744) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 90170691190816) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3506553) (lf 972886383511928902) (lf 73735)) (node (lf 56628540137507) (lf 116554004594712) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500754599946) (lf 8855473082258443518004) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726117) (lf 6493929528659879837704) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715085) (lf 864785695515344940) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 819740899860201500) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 981890277923536960) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 7969669056758351577100) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 954868683179196480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 8412526040109193527340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905995) (lf 9150639019429028773972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 8191075027137100775446) (lf 3326211) (lf 3326211))) (node (node (lf 53328528744465) (lf 1080990361923141643) (lf 53328528744465) (lf 53328528744465)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 9150666049822886068324) (lf 7181459491) (lf 7181459491)) (node (lf 3277117) (lf 8191237162221244547104) (lf 3277117) (lf 3277117)))) (node (node (node (lf 352267) (lf 100064618266648) (lf 108864402407486) (lf 352267)) (node (lf 11879620745) (lf 1026940568519524376) (lf 11879620745) (lf 11879620745)) (node (lf 15906513093) (lf 8855301946572114755638) (lf 15906513093) (lf 15906513093)) (node (lf 69826572574799) (lf 6272631650169745866760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 1053936877918584843) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 9150449837458353291292) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522401300) (lf 8634085138372831739968) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147479) (lf 12349177868) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404098780955983101962) (lf 1080969471201902603) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 7822284272944942678060) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 1144037459110920278) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 936849887629803542) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079184) (lf 864776894657298456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 9150404814656219037748) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 1103490770289606676) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408215) (lf 12349374500) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3359079) (lf 7010555475006696325162) (lf 1335435)) (node (lf 1351717) (lf 1144008871808172056) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 9371900851529957670964) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 1103490773510832196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 810733698323546123) (lf 118760544075846) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1144050653250650136) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 8412697182392592056374) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017710) (lf 999900281473581064) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980732527781374738436) (lf 1026919677798285323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 8486484144393913319452) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1008922871206690900) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 7674566191972782178324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87971467575444) (lf 126450683002891) (lf 87971467575444) (lf 87971467575444)) (node (lf 532525) (lf 1008900880974135340) (lf 532525) (lf 532525)) (node (lf 1144037465621381278) (lf 8855464095949909688410) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391773) (lf 8781587010278994346006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 891817192172601406) (lf 4630814725)) (node (lf 12148121765) (lf 1053942375476805656) (lf 12148121765) (lf 12148121765)) (node (lf 5973270597) (lf 8412724202890844700724) (lf 5973270597) (lf 5973270597)) (node (lf 131407546245323) (lf 76974940848136) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 1053928083772227612) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 7822230220953321111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 9150639002936354357302) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 8191327221019652587528) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 30238247673875) (lf 954863182198259719) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 8855491083462813499420) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120967257) (lf 8634085149367948017748) (lf 8120967257) (lf 8120967257)) (node (lf 140203773386943) (lf 7969930269934786052116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 8634085127377715462188) (lf 17114341567) (lf 17114341567)) (node (lf 123709958062288) (lf 9150621011627589025888) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309867) (lf 855785095008075808) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3416479) (lf 972888582535184458) (lf 1122439)) (node (lf 15503515811) (lf 1035944469373550616) (lf 15503515811) (lf 15503515811)) (node (lf 15772278987) (lf 9150639001836842729524) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 7969669054559328321544) (lf 1974509) (lf 1974509))) (node (node (lf 11879456905) (lf 954857688062918700) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 8486322014807327686684) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1053947873035206720) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 8781343810401557757964) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 105558888153099) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 9150395803058917769260) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 9372062998708729348180) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 828752501456273430) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 1144040757645852683) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362477601) (lf 9150666019036560490540) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 9371999958209550696550) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 8191246169420499304480) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1400971) (lf 9060401176) (lf 8191327250706466537534) (lf 1400971)) (node (lf 101166882275492) (lf 1026943867054456856) (lf 101166882275492) (lf 101166882275492)) (node (lf 129756332376260) (lf 8043735279319965663286) (lf 129756332376260) (lf 129756332376260)) (node (lf 69826438324303) (lf 90169080578056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403111059) (lf 819754091852234763) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 8265096193911231774748) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 8486529200181396406336) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 7674737324360576057356) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407060603027) (lf 1144019866924613639) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 8412580083304722071596) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 1117018059967332438) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 1071957876451164182) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 1026906483658555416) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8043645206227906461748) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 1103489670912180246) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 7674737337554715590692) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 130852890460196) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 1144000075715018776) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 8855301945472603127860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 1103486372645683226) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652990688889487364) (lf 126452897726488) (lf 8191291225207982391364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 1144037459110920216) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8855392018564662329398) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 93467615510536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 864790093830291508) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 9150539909450900865052) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 8634112159970596012096) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 130851279847436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1008922874092453972) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 9371810775139363586092) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123710025195727) (lf 1080992560946430038) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 7674728322658879438870) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 108863060230186) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 981883680853491736) (lf 55528894275589) (lf 55528894275589)) (node (lf 5839118407) (lf 1053941275965440052) (lf 5839118407) (lf 5839118407)) (node (lf 1108016365720617126) (lf 1103503967784779846) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 954848891969896476) (lf 8191327260602071187536) (lf 1302673)) (node (lf 24741897609229) (lf 774704903586414620) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8412724203990356328502) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 1053941278180196404) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 8412724189696705167388) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1117009263874195540) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905573990584) (lf 6493992585651732906004) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214846487) (lf 139646433148939) (lf 2214846487) (lf 2214846487)) (node (lf 1423172670111186972) (lf 1116987273641639980) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 53332689952801) (lf 9371981937213971415130) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 882806692369694746) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 936856486981271620) (lf 10000375941)) (node (lf 15369281669) (lf 1008911876090232856) (lf 15369281669) (lf 15369281669)) (node (lf 5973352517) (lf 9371954894725486215220) (lf 5973352517) (lf 5973352517)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 1144000075715018759) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 8486313007608072929308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670224) (lf 8265096213702441074752) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 1008906378532012043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 9372062967922403770396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007636) (lf 8855464092651374805076) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148553160883421374) (lf 130851816718356) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966841503) (lf 1144037459110920203) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 8634103141776224976940) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 8634112179761805312100) (lf 1859683) (lf 1859683)) (node (lf 3277107) (lf 12349341728) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1677860873) (lf 3473791) (lf 999917876880851032) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 119852807929880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 7822284278442500816950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 6493974564656153624584) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 981879282806915079) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 864776896133988380) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 8412697187890150195264) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 7010528436916257636364) (lf 2040053) (lf 2040053))) (node (node (lf 48929945329673) (lf 1008911876090232843) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 8043600165833586163756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1117012562409111638) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8191102048734865047574) (lf 3260681) (lf 3260681))) (node (node (lf 123705863938193) (lf 1144042957273284714) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624272048) (lf 819754093999734836) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442787) (lf 9372063014101892137072) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 122056528871456) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 108862791794726) (lf 1335429)) (node (lf 15235063971) (lf 94563771711512) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 8043735278220454035508) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 16442982432) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 136347495104523) (lf 122058944790596) (lf 95118293082253)) (node (lf 129204361732267) (lf 1117018059967332376) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1008906378532274230) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 96766150443016) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46731190542357) (lf 98965106901044) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607917) (lf 1026906483659030556) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 8855491103254022799424) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 1053958870097805396) (lf 18143888187405) (lf 18143888187405)) (node (lf 12013887643) (lf 8412670155297269645356) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862815) (lf 1144050653250650198) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424537) (lf 7674737329858134196246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1053941275965161496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127007486173379) (lf 8265123228703135580212) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 16443441240) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 1008892084880637959) (lf 130855843250256) (lf 1433739)) (node (lf 11068262641749675245580) (lf 8486276978811053899804) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 8634103147273783115830) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 7969885227341442498568) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 810733704834072708) (lf 1116991672695062580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499315) (lf 9150593952646429409308) (lf 1499315) (lf 1499315)) (node (lf 66526426882073) (lf 8486484175180238897236) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826438225983) (lf 999900282278887444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672815) (lf 8486484153190006341676) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 9150666044325327929434) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309861) (lf 114359544709146) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 1071964475802632260) (lf 13221666949)) (node (lf 125906229436549) (lf 1080969471201902616) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 9150611980239078457396) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 81372987424776) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436088337) (lf 810742499986800684) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 9371756723147742019612) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 8855392024062220468288) (lf 5704933395) (lf 5704933395)) (node (lf 1666396739890462770) (lf 828744804203675660) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 86871553228934) (lf 1053942377691824182) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307680295) (lf 810742496698466348) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644833497) (lf 8855473099850629562452) (lf 16644833497) (lf 16644833497)) (node (lf 3260675) (lf 7231844335302459260950) (lf 3260675) (lf 3260675))) (node (node (lf 35736342732825) (lf 1080989262411497483) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551833775) (lf 8634112148975479734316) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806307) (lf 8855491123045232099428) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 7305793446681575456800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 126452897726475) (lf 1071978769453793374) (lf 1138699)) (node (lf 12416589991) (lf 136347495612440) (lf 12416589991) (lf 12416589991)) (node (lf 15906463941) (lf 8412580088802280210486) (lf 15906463941) (lf 15906463941)) (node (lf 62129856929839) (lf 7969714090555602108424) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3422740499) (lf 1008900880973791243) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 8486367050803601473564) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 9371927879724791709760) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 96766418878476) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454856) (lf 1035933474257109003) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651826838) (lf 8855256905078282829868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489179290) (lf 1053965465221333078) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 1008894837821505680) (lf 774704900767711256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 8486322028001467220020) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 1103489670241091596) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490133) (lf 7010555471708161441828) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 8191327237512327004198) (lf 1335431)) (node (lf 12013887651) (lf 1053936877918584856) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 8634031088580233429044) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 134704671424600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10537246853) (lf 774704900767711243) (lf 114362497499206) (lf 10537246853)) (node (lf 15772016811) (lf 1117021358502264856) (lf 15772016811) (lf 15772016811)) (node (lf 6375989319) (lf 1080963973643943990) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 909828288926007304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 1008905281906409524) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 1116978477548617756) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 9372026958916594040896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 25233924214) (lf 6493974571253223391252) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397517) (lf 123151745466379) (lf 88521223397517) (lf 88521223397517)) (node (lf 11946770586) (lf 9150539918246993887276) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926708908190) (lf 9150593986731289870426) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 7969930271034297679894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 8781650074967428808752) (lf 4630618117)) (node (lf 15369281699) (lf 864791188308672536) (lf 15369281699) (lf 15369281699)) (node (lf 126457663250566) (lf 8855419039062914973748) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545428901930) (lf 6493884492663606050824) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 1026906486007955484) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 9371720694350722990108) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 8634112154473037873206) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 7969930263337716285448) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 1144013269854748683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9371972895929856196636) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 9371927890719907987540) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884026638398) (lf 107762072190996) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805829783) (lf 1117012563415990362) (lf 10805829783) (lf 10805829783)) (node (lf 12953575607) (lf 9371927868729675431980) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179297) (lf 9150612004428334268512) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 91270202834976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3539321) (lf 999907981276201030) (lf 188423)) (node (lf 56628540203047) (lf 981901273039798296) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 9150620987438333214772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941739) (lf 828744803935240200) (lf 1941739) (lf 1941739))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8043600157037493141532) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1008911876090413120) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 954868679756480523) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 8486313016404165951532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 9371999948313946046548) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 87970996813846) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 1117019160485757030) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592305) (lf 8855491092258906521644) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 9372026978707803340900) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 107762877497376) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 105562176487448) (lf 7969930293024530235454) (lf 614411)) (node (lf 12416491657) (lf 1053962166686400536) (lf 12416491657) (lf 12416491657)) (node (lf 14027366541) (lf 9150449851752004452406) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574767) (lf 6493992579054663139336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 1080958476085461003) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 9371810766343270563868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 8855446067257749012544) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 7674728317161321299980) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671595675) (lf 1116998268757737479) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297269) (lf 864785692227010604) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034767) (lf 1035953265466703958) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 972878684648833046) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453062800) (lf 954848888546885656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713411) (lf 9371765743541136310324) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1103500665894404116) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 7305793448880598712356) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3408231) (lf 96768432144426) (lf 1597579)) (node (lf 55528357404707) (lf 819754091852234776) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543813) (lf 981883680853770292) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846534) (lf 1103500669115629636) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 810733704162213916) (lf 122059079008326) (lf 647215)) (node (lf 26941055131685) (lf 6641602571436743295004) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 8634058111277509328950) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 12349145096) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840616371454885892) (lf 1035926877187244043) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691421747) (lf 8634058096983858167836) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 1026937269984608340) (lf 5973401685) (lf 5973401685)) (node (lf 136905708437720) (lf 7969714097152671875092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 87971467575436) (lf 128651921014870) (lf 87971467575436) (lf 87971467575436)) (node (lf 532509) (lf 1026915279752052780) (lf 532509) (lf 532509)) (node (lf 1144036915530023070) (lf 9150612001129799385178) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522845) (lf 8191327228716233981974) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 936853188446388286) (lf 9463472261)) (node (lf 11611185285) (lf 1116992771199516696) (lf 11611185285) (lf 11611185285)) (node (lf 4765294601) (lf 8486511179185817124916) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245291) (lf 5534689829625983565832) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7600842271574581133446) (lf 1080949679992307719) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 810733700605444124) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079633) (lf 9371999931821271629878) (lf 16175079633) (lf 16175079633)) (node (lf 132507124760752) (lf 118756383326216) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47830433718291) (lf 954863182198259723) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 9150638988642703196188) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 8855446078252865290324) (lf 6510288921) (lf 6510288921)) (node (lf 140204243271902) (lf 8191291198819703324692) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819095707) (lf 1035951066443415563) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117047) (lf 8855446056262632734764) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 9371981940512506298464) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391789) (lf 882806692772347936) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3359103) (lf 13557497930) (lf 1237127)) (node (lf 12282355879) (lf 1053958868151468056) (lf 12282355879) (lf 12282355879)) (node (lf 14698504387) (lf 9371999930721760002100) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 8191029983444245594120) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 8633895967397272535068) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1080969471202082880) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 7969714092754625363980) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 105562445103168) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 9371756731943835041836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 1008926169741606998) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 7674584207470803320854) (lf 3383707) (lf 3383707))) (node (node (lf 106113677910173) (lf 1080992562489983082) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389105) (lf 9372026947921477763116) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 9150666050922397696102) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 108862389141536) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1663115) (lf 119855827861528) (lf 130854635290686) (lf 1663115)) (node (lf 96768164659336) (lf 1035951066443415576) (lf 96768164659336) (lf 96768164659336)) (node (lf 114362766885004) (lf 8265096208204882935862) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192090855) (lf 8191102041038283653128) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013723795) (lf 819754097556504628) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 8412670146501176623132) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109380) (lf 8634103152771341254720) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798679) (lf 108861046964236) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698127515) (lf 1144019866924613643) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 8486367059599694495788) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701903) (lf 1144039658134208598) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178773) (lf 7674701301061115166742) (lf 3178773) (lf 3178773))) (node (node (lf 3422855203) (lf 1035913683047514136) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 8265006135112823734324) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1103490770423824406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391835) (lf 108862657576996) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p38828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a1d3c7d5074d0c963e383248eab1f2419240078eaa001a3a8c751000d1d3e3a780068e9b1d34003474b8e96001a3a4c749000d469e0648055234d06960d291d8a31306e48c4511980fa4462172c07d05c91c963738724a1bb018c86e45fb8dd217ea1a4c6ed0691099e0308266853701f414d45018dd614020aac05f02a9027603c809c829f017c0a745f98dd217e2300c6e90c0117f637485fc8bff1ba42ff45058dd6141227fc6eb09fd140e3758502868f1bb41a3434b8dda0d2a1a2c6ed06891c8e3738722820b01ec082418580f6061221ac063086910de0318436a3c31c1c38f50f78dda43da879c3fd21e5477e02290e6a177018485d41d98f4a07628eec6610e55469e8d38068a3b706dc0a6c05f0299476603980e9031205d28ebc5e5004d475607a815180be05423bbc0cb0eed474e395866106fe09428b8c1b702a7017c0a947b98cca0b12036d1710f7100fe01f805d00d947462dd81f08873018c21c51cf81c6131a8e6c5b7239706ec2ce51c98cb20b1a8e3c6810e891f5e40387d68fcb1b6c3a147d98afa2e6a3cac7d90fc91dae3b588590f2947162508480a33b01c406282ab006a020a3dbc007233a1eda8e1c023001a108a86fc04521bd1de617486a484b7016412d40a18ef202828e0c0e5093a02fa8dfc0e5093e02fa8bdd17b010d46f618080bea3770c0c05f478590661e123f0c85b0fc146e603e82dd017d0c4618880bea36f03840f7446780fe119a8dac06105be02fa8d9c22907360bda000c353000146be8d78466a36300ac04351af803202fa8b3c4c3017d1df63be80a08ee71dcc050515f862a0faa877d15f04b5210642e88410d9d1e2e02690ee8ed3015401780688003015400088070f6e0964002800322cd000602a87690f1600028b4c007014245a43a547bd900e1ef28d6c2e30d4946ae05e84c6a353017c0e2814e8fbb1f643ee517ba2f602823bac7750141469e3e081d8a34b1d943b751a389a215d42ae428b80ea0a2a8d0c6f122ff15e43ae42bd80f2035c15e917ea33f467c08681151605467e52f8117140146764038750a337133429d91528eb71d6c3f75199a21216b28cbc6f10e2d465643187ff90ba1ffa427c851109d1dee3bd80a0a3271fec40888688fd321743f4519183d20faa8c7c6fb0afa1cd28c6c3ed1077035441d485f90c2217c8a5518b894202fa8c4c3e101b607b23dac8490f691f063d2876590921d923bbc0590f81052e02b80a10eee052a8c3c0e30b7607d28c2c3f709091f0601680688edb216c3b642f98f820be28c1d0cb102546062f791638d9e458c409517f809202728bec1e907d945de02c9176a2f71dcc42c876aa2f319ac5e851778402096a8bac04121cd00060348001028d45ce04182f70eda45c642d87c2a2df01fc8b6c49b017d1e2642487888eef1e244248776907701e40cd883a8f0f21643c3515b80d202848ad87608f3320cc3cc47b18f620bda8b5c4a50b3d45a642d8774829b03d40a65167828e01a48b2c78710b21d823c0c85b0f01458e430883ea1e301fc87847538ea61eda8b0c86310532174414515f8f6e02843a9877aa2bb0bdc3e0c0a10f82456e42c87729077011c04e475990ce1ab4069c759107501b6069806ca2b31bc43af8732a2af12bc23e5155848a43fa885c52b1751433e37890ce8fa71a1c3a0475d8a7a12d488542158eba1f4a109c213042a1b928a9c4ef22a31fbc38c875b8eb621523afc75f10bd453e0e885aca29b0244242514b8de21cd23e5c85d0f95451e37691468ebf1d7c4258718a2931bfc2158510a28f0c9c1a35145817a16728a1c7090dce0dec39147218dce1c8238fc6e70e3d45063788718a27f0834013513d8b5a132c406913b8fd613ba89cc6fd0e691f3643087cca26f14cc38c513596aa0e8c55650998ce210ac84c513382860d62898c6e7070a1c8a421c8430d9d44be26186bc8fd721443f5512d8e0a1d02895c58d22391e463ad8790a2531f9c3fec8610ff9449e3fe886110951d5e3ab87d106b14496367880110a2210a891c51122431f9c3f9c8610fe5447e1c9839506660a6a88ec319060a02fa88dc09103ce067a88cc21905d20a6a88bc1e50122067a88ac7030a52444e0a18512a2231b4c39542e585ca0a6a887c65708c611f2886c7310d56217c4308834a2171c542d59109909e214440651078a3e40c626584ec9df33be41559030a20b0e4c1cb807d04160b9c14d5103877a0e4a880c07f09460ff423350ff8dda0dfc1a247b18f6221643e050fd895207142cb50fb815602ec0f750f988823aca218c063086143de1948344a1eb02c405b8026841b083410786e4a1e7018c2518430a1e3129423350ef868604ba876c6b90d820b8c875c4ad017d43a60dd85968e4b1c1c39245af8af216ba873c0db21cb017403641f781ea04c20f8c1f7014e07c2393c6e70e4d438e24f84c6a1c30b8c35145998dda09143004433893a018c1fa84328b2b166405d8594a1bf017406f806ca1bb127421850db8dee150438c50d98daa1caa86bc7170bde4356426881590ba2052869c6d521a3199439550cf8e2e1ccc866c84b2197218442f50c98dea14bc38c4105820a0612863c6f70e314316667839d1729430e1cf83a517054306579839d156542fe26e84df004d42f617986b0a17708441728266a17315d485bc4d10ab5) (ReplayFast.packedGroup 6 0x4a063789150a4ff01cc03b9227099a44ee89d8800a4fb19643955279a21e49e293dc5a7039614cc2b489dd0de205fc0cf80470e32041c2b489dd0de221bc037807700ea213442587e91052432c277873509921b241d48571072603e4199802708ca49e631c89d2a4e314cc93885aca4e70c541f652718ad227742be899ca4cf213438c52658dd24772931c80b101a1fa442784ef0d8a1c62927c1d70b6549360948502a49317742ed8026a47714cc27784ed020e1024774c1a3090a072c25785b29db7136c2b545698ad2200c4118edb249a1cac4e986e9249d3b6e2b488031046200442786611392491c4e9926724913b6603b80750c6d0c4617f83109d8f48dc39f456980e601dc93184c90ad218f62b089b08ad318f491d89bf24ca498c36d873f0d121a2c3a1886f00de01cc03b807100ea13842718439133a15a425f85c10372489476d8ed90a1a053c76345698db61cfc344868b0e8615a40df80bf098a0e342e092251dd1498e039807724e2262c91389b124e622ec31e923b137e4994437806f0ada05e493b873f0da2498a93bc68b0d1202fc93784c50b8149d634580bea4e7498c37683a3123d49c63759262a4df079c0f080bea4c718f491d89bf24ca1cac931865f136223cc2b683a524db05fc45d526b909e431a934c12b0691499e37787050e2e2762932c07300ee15cc2c489b1133a13442b1463da4c618f44d85245848a0d1231ed23b137e162431e856b24ca491439f5265a47626fc2c4863d0ad6118c22d869f05de1d0c922c6d124c918f691d89bf0b121b6c3a1873f05de18f4231845b0d3d18f691d89bf0b121b6c3a1873f05de199c264863d131601dc03a926713a61a7c31b84a1105616f43f5851b09da1024922847ca4cf1b54430463da47626fc2c486eb09b615ac31e92658dde1c144ec923b137e162423189d324ca20ac427872b08d616f428d8714a4cb491c8ee89c88c7b48ec4df858909b615ac37587430e7e0bbc253869f0c7a1caa931c07300ee1584268899ca4c326c4913898aa4bf0a4c325523ba47601cc03b925f13a61cac37686eb0dae1ba448f898b13920e8c1cd9247117625bc4179103100a05fc91389b0a4bf48ec926d24d0e561bb436b891f074223cc92ec2930721493639586ed123e0e6c926525b874a0e8c479891f052649661948390a4af0c3c35e523ba476495632e89d4a4a7082c14d52518cae19844e9924fa48e2722926c3bd12dd492e1bf90f6a4931964479839d074225bc48f8329077a1d0431f8390a48f01dc03a9228a4771a9c91d92458cca195c479839d074225bc48f8329077a1d0c3a0839105d212b434f52438c72490638a923f909e20aa91ec30707cd48ee91b899d0e0a276437786dd00e648ec4b79103247a26c40bf88bb074a1994479523d8a4e48d291dc99d0e0a2764293870d12961b7436d8077218e21343ff90b913620e7c45d923982fe15b439d8392a46f1b443955235a34648ce4009231909e1c62917c3bd0e8148b626280bea45701dc03a865b0ca627244e992298b9618e2913c4cd0ac1489603c80d5017d488e88b80bf00f2067a8c2d18508cd47f607191fca443177c32443b38ef61f5c1d9521f80f616342c480bf002a061290ec6650905486e2b28104828f06bc1a98146a3df19548f751ed8f061eac3a691ed023d48660dc81f4a42f1ad426351d78bce475a90ac5530b2d484e24f859ca4231bac395520f85c20c6a906c1b903d9100620083ff0dc9482e344873ea4131d8424687728d9f1b3c10a8358a40f195c32752058bb217e2901c65324031a0432646b78d6e1caa8ffc0c1005601528fec5b903e505d60768174a3f7197439551f987a60cbc1cb51f7877602fa8dfc2e1038e46fa875c1c721d5037606e90e4a3eb1a0c05f47a383b602143b687a2a3e70fec21151d9895a4762875c2ef21d547c62548436a3df176432751ed881e08b28f5c7830edd47a62ef8624a3cf194c32747c18f82076a8f2c3f523c712a421851d98e7a45928e0c4230cc212028d8c3f5086117de2fb872aa2f7198423e51738dce1caa8b2c2ef0d4543e601082508f0b1e143a750ef86c2430e0e1815285830b04395420d841a0942860c47b0e55010e02190e4829b070c0a648618cae1caa42ec73d05de0f4a42dc7fb0f911d963b2805490b30fd42114851a2ca01521fdc3fb07f21b92424c4e10ae1211e40785aa908b0b44421c0c5006a0aac421436f8f6a09621b3c3670dba0dba421c07122e520fe038917a907b0164877483380824392416c0632381209e03891b080d3113487c405580aa01a20bac07302e9096602c8258810f01c4043408980e20222041c0710105115e03b8456885b016c216414980ae05220a3c057028d115603b8454810b01c40424821a186430240bc8511085204642888208fef21443fb47d190a21f423c7c8510f1d1f7e42888168f7f21743df479d90ba1e723a6c8490e991eae42487aa8f0721243c1477390b21dca3a4c8590e911f6e42c87de8f3f1f6c3cf47938fb61e4a407c811101d201640888048ff720443fd47ef90221fba411c83d1059207641e8822903320f440c47c790c21f1a403c861104d1f56430881c8eab201c3aa47af900e1eba1d3c833074d0c9641983248f4f20cc3d3474b90b61d2a3d4c85b0f511b3e42386ce8f93211436747c7907e)) (q (ReplayFast.packedGroup 6 0x132c2b448898b924602437c51d106315f48c7879f8b5a18f640788688ad314748c784ef0fd621922afc30707d90afe1c1834684970e143934239847a0d1209cc6f1233504ce09c800d0265064e03880730ad227742af89d90c7a22ec125883110461e7c433839f074a0e8c4b788f3123e0e0419490f7068e041c0c981cb07d20fb41d483b7057e0c3c4a5823913aa1bf44e988498cd61cca125d2510c7a22ec2af89d9073e0e941d1823912de23cc48f89d307020ca492383450496272211cc63d1176157c4ec886f00de0e7c1d283a312de23cc48f838124b60ca41498347068a0eec1cb804d047203dc01381850bca1194327463d8c7a21244d8855f13b215a44ee807300ee146c948896f131626fc2bc9279100220143ff87f710d2202c2d681cb133a2224268918f222a0ea44a592b986f60fa24c5c55f13b221244d8929112de146c2b489dd00e601dc0f48545111226744c586fb0b02489c93f8805022a21a448f873507024ac61d483e8a523146c2af89d90ad227740398077252226fc2a28889133a262c37d84cb0b02489c93f8801100a04543fb8869123e144c39a813b02860ea44a58709065e0ddc1b552918ad2277428d807300ee15e493c87ff101616b40eb88889093157c4ec86e710921caa930c2e707a521263328848a457136c27f4849a456157c4ec886f00de23cc1ce83a112de247c1c08121024e05fc19490f7072e082c88286411092009a915c55f13b21b9c930872a9e931b9c8fd4f038ca61caa21cc3fd087118f6958922b137e18f42af89d900e60e941ce83a1252222ec4b7891f131604848a18f030a6222244a589b102fe26740a881431e9148ae2af89d910de01bc91588f3074a0e741d088bb12de247c0f483810b8a16fc1f691bf07d14ade37390d0a56323cc915c66524554ab62f692a58fbe20aa781c07300ee3c0c91352978cb61b02948c3a5074222ec095891e8c7b157c4ec86e70e5618f44c5807700e64a4491389b124c3199493052918c7a3c0c4c55261a54a23ca781c80310463c0c2089297139148ae2af917313b13c0e40087eb220e267231ecded136215a44ee8501099218f44ce88010df616043fb8f030a261b6c2af89d90e46157c4ec888902860df44a54f038a5a2222702c5790b5937b626d85008abf157c42692908abf4ab44e488290abe491c4e9455f90523c0c91587ff00e601dc2af89bf0e561b543758ded24c1157e4148f0324561ffc2af856913ba01cc03b927913624a944798e050e554a1e19483969c0b01cc03a86ed123e0e8c45d829302fe3812781d2ad1392275441487ff102a157c2b489dd0de201c495889bf250e262c31e85030a02102428d85ed0e2a171c429925101a612d435586670c9211c42348f02a50f4ab44e488290ffe157c2b489dd0de201cc03b8533244e1c544d892a510aa118c4799251101e4ad4204910f1dd212bc45d85ab0b6615cc0c892870ad54ad63f488150bda1b2427652b1a55a272441487ff102a157c2b489dd00e601dc92892b1131618f428184090bda26742e386c9256626c4231864f0c9215ac17485870d454ace2c08562a5634ab44e48411133a148426587e909d94abe26d8502a55b4a444268829252f4aac2b489dd00ee01d432d8655252e2752955c6e90e554aa61258348a54f0ca41a44ee981363ba2952c39d07420e944b7891f11760ca40bf8347033a0f841c952a3813605fc0d052a18cce1cc294dc3150d754a462b489dd0de24a4438c5299904618e2948c52b133949562b9914a9c0f106c2ff455f9c0e157c4d881070e561bac4c588890a7649fa2afc55f1c0f4a6c92a455fa532157c4df872b1bdb21bc037807300e21bb448f839b07460e844b788bb11e64a440bf8e070ada37b41dd83b90b0e023c05f529f8dda1caa94ec293072d4a6e2af89bf0ad22774378807700ea195c4e9866b252a20ac4118829109e219c41b87310ae61aac38a84af0a3616f294cc1070ad2277437884c909b6262c4ce852122a54a5e4e992958cd618da949c5d90c914a461d4817f251f0e4c945c6d70e5549b60f483e8a4c70ea41c9455fa4da262c299810724c6041c2af926d131614cc943927f136201dc03a85ab0ae64a2c42687e9105213bc364863913a64a36231856aa51715a44ee926d13164a262999140a50f15a44ee84c909de2674942c7e90afa49ea936c55f0ad2277493684db0c7a26c44ce87ff0af2149c93dc80b0b5549b6936927b11760744444527b8abe15a44ee86f11112150438c8855101e16ac2b98579136249c60bf856ca4db157c2b489dd0de222242a085b30f3b442438c455f8abe149c4ce455fa4e2262c083856913ba1bc4437806f00e601dc38a884d109621543e587ff1052432c407863d0f3a157c39a85ad24f626c41d481cb1176048c0958129123e05fc0cf8571072a0e4c18e86e106660cf401383a1043a11941fb88f313a60aec92385ff13911e76938898b0ffe18f43ce81070ad2277403980710ae615e42d389b1032649b42b652838bba009a93dd14f111149e62bc855e8c7b01cc03b84c909b618f2938c4af020e01dc03a853324fe26c4938880b0fd220a427784f50d92102493c5271820e14cc93f89b10ad22774378807700ea49c42d3927b11764a0c27786c90e2a2134425882921961cd41d4863924b6274a941c56913ba) (q (ReplayFast.packedGroup 6 0x17c030805d202e39fc7b3816110f9415e2d8805d20c63a742d8906300c6419c2229056a0c702dc05987231fcf1c142ce496d9d36057c72b45b192da3f9c2d84f1982ae395a72dce5b02ba058c7864e5b9e3205647a64e499cb6055c7244fe7816e02cc2ce4f7582b23dd22d8c0b3014a418c9df85b100ba1b9c7f393c51d713f9e9e0815d1fcd418e3739063278b4f0c3954fc582ba3f129e1c0b7014a197426353c180be3e8a9dfc38503e93a8e02f805d1cbe0d4c7514f2f9d3a3de40ac8f2ea77b262c40453bb80c6415a9d9c8470e6916c64b6851b1102224c9d993b910ea4ef439086dd10fa16c41d493ba8b63220405980a507260fa40b981cb03de16c40bf880b10fe1ffc8d153bd90ea22044b688930a3621dc1d593bba272211e4238868a7731c2439053b38e3a4eca9d5d3ab0e554ece1c1935f276525b6382939d07064d7c4b693b2a757002400b86610cca09429d4c17f033925b69dc93ab273a0df4382935f127225b40eb8705016e0294031805f00ba26540a18e5b1cb2131c21593ad137925b6382939d26be0df49dc893927564eec4b6806300be01744ad814327514eee9ce870526be0df49dc8939275a02dc052805f12b6131c4a2c1431f3524e64a281d712714ee69d580b3014a1c149af81f5276f017473953b5a72e44529d9c87710e30e6c43853b182ba058c78853ab814a1c149ce935f06fa1b9c05b93ab23f6131a9d7c99503ae256a9d6c06300c21a1c31353ab816602940fa806300c2017c8559013212e3e6c7f0815d10ea221c1a986270e7a41e29d0d3a108454ea62158e58a74f0ef41f553a580c2017c1e4832f06e14e8e031805f00ba3dcc74a815d1f81221e443842b10f94e7638287209d334e7474c53a180c601842eb8624a73f414c9cec43f208d4e6e420927aa73316ac9cbc7f310114e562659395224244529cac11511e54e4e168883ca7231b7c371821aa71f0cbc1c941bd837a053a9c6c4ff02694e2e34785df0c3d4e263868740a70f0f841c8538581aa065c04e53838dda43426c1c1eb09821702132c6f50dee1bbc64b82651aca16241e4874284cb1bd437b8c97079209924d1c4c1134349bc2e042658dea1bbc37b86f31b06325c3a187410b1e163434c868d065e154c4d189a104ca0e429c0c8231005099605f84c104ca0a6c049866526fd0996010826526f54dfe8c28480a6fb0de41f4537b829e0dc29bcd37926f627f408a8afea6f7043408b8a5aa6f328ac562810f18254dde42688150bd94dd634393738e161cfa9b8c6f30e294dbe384837d0e454db6365833ca6d710449b4c5cb0bd94d9e38683bf0e854d960dc92bc93a715e44e986c90d8a18cc8b0873093a715e44e99358a6c714c49b0c411256913a636484e90be54d7e1c28720a6bb118c24152ad8cd6172c9568632a6b70cb40928348a6b315e42ad53578cd2174431953558cca026c163535387ce0bc4356505ba09e3a8421f905aa6a31f7c41c534f8fce1fcc289534d8aea4d128e0c07f00f2007c00591c108fd1f4e38587d2a697041c277534980fe01ec2b753478e0e1c829a2c1431ef14cee8658732a3df01fc03e91ef00f2007c005865726754d0e2b986670e8948063299200a6831fbc276533f8fe6445299ec3150d81194632786510ca61a8a99ac65d26694cee2118482a673199c3a053378dee435a98cc07900fa0c3c98c532f80f201ec9974fef8446435a776c2a7053e3bb2771cee305463fba99ac07f00f212fc24053338b9617ba998c07f00f616242b7532f83d2067a996c6f723354cae29a9329899a13ba993c07f00f64c72992c70322654c8e265852309dd4c8638181430a46043c289912109dd4c7e03c807b033d4c7626d8570a63715cc2ae53198cbe0b1a98bc8190bd94c5603e80792629480603f807d24014c5618382c6a6271bdc98947578eae2192989c35910af1c6410a8856a62315e42ae51db80f201ec0cf91db03414c3e2bc866b20dd4c3640b8864a6171a0435e53098d861b242885307842e086437253058dca08641cb5303a172149c2ba93018ffe202c2d642cf80ea0b3c3bd52ff80b207ec3a4508b80ee124c3b94fd39fa6168c2d48fd49fa7422c2d38fd2a5fb1be439952fb81c24be60dc80bea5ef11bc39552f581c206ec05f52f3895610da978c39d19fd2f161ce8bc4a5df2f341ce8d04a5db3454975c39d17b9217e42f884aa5d32f64973c39d1a214b96266855ca5c717d4970d0d50e2d4b7e5f092dd873a346296dd2cb19d94b66677839d176d4b5e5cb92d5873a3342969c5cb0be54b4602891f2a59f4af405f807b072d4b36666839d17254b2e1ce8bb4a59348fc31a52c78d5a4b160698852a58721343f484eea5832fc41cd8c728d8f0e6c50f435da32a15721aac3550d8e0d727c4c44d08923e2295fc04d026905d60d681748107469404151fd818200ac8fe818701094af603e82e7017d4aee32b864aa523178492dc70f0dc94946186866523f3024c163406d859e0bdc036828aa30306f407e81548873128c21c513d8e120ddc39149dd8c6a27661d489d5850e0e424e9c80510d2200c411866b0c6627263618730937f0e2c8fc49b1876e0cbc1c845838b0619f4398499d8136068a4b7c96f07d9262e865873092df46fc2e2494b8a3a44f248fc5c90bdd23ce265851d09dd22ee3ea88128ad3) (ReplayFast.packedGroup 6 0x1742218e4ea05f018c8178f3aa12b07ec12c502f827a06ba757c6710c1539663ad871a939b19c41d592fc932b1bd438c41af81e227340d78fd500c601742b9805f1d5a3abc72c85a30a0e16f44ca41afa01a06ba4e6c9cd205e018c02f8f95139a018c84a816121394256078909500c6427284ac50710f93f5602e900d1fa94206841844b2139411e21f84452119388e71184491c393ff6031805d1ffa01a482381af1d59411e2228eba9ffb3f647fe81ae9fb3017475f4f858cca0c6a078c0f11f0a3f642218445215240be21f84451c3e08148464e1f90fe387a806c4451ffb110c8544fd981e23e140318f4501e2018c7ec909c9fef0b5c8bb4fd99f0a112c03190831c5208120d7c0631e8900060d780009f0b03c4031805d1f0a3acc02e8fd59d7e01742208eba90bf217c8cb47c38f521f0a713ce271d653f3e32f872a9f0b03c44e6c05d139a3afa214c2d103f60aac41f808708521dbc3da825a939b2734031805d1d660174713c43d1d51273623a89158e5621fe00c80090dd61ba4211420588ea1caa078c91500ba03c410285b51d8104f627e813c840b0814078887f139a10ec7c2413d9c4e04f27c2c05d1c423aa4713c4fd1f9d37d600a80090dda37d2710d29f002a002490881349beb1bac09a49cd81e226f602e8eba930705fc9c748858e1a4e9243fc0f10ed301740318eb281e3146c48a820501e2018c030805f1306112421f87690dd6151427c8885212a40347c785b71fb203240ae81a7111a21f437a87151096432c3f9851109a221fc2c488931c421cd2442c51b00c6017c2da85bb1f263f740ae888d10fa1bd438a884b0fe61444268887f0ad621ee235872a8ed310fc224840900c6017c3b485b50b763e4c7ee8e2702ba21ec395841111091da6031805f002a00249cf90951f1e16dc09a81311fb20d0c0c380c902ba069c3b48ffc9307245410289bd0b6a018c00c80091306273483190469307081448a80f1137a16d42db8df51306146c7c286eb0a8a13f443e872b111a422437a84430e2a213442588150fe64c242f688858cc222127c2c0c900c6017c00a8009026a04c43768343030e1cac7e7902f08863e147ea8ff6a05f032402f8f871ff23f560d387689f9f00640048661084537d60318019001227347e784431fa137ce84385bb1fa9273627e902e937b26f427e908e937b423c00c800913791da63e0876893070064004898309fa26f693284229307018c02f8983088642047c285b71399260e4c190871f0e16dc0ae8fd0930716d42dd8f8b02ba3f5248ad34f130603c448a84431be637d44de491580ba245475f4df3885626524c1c0f10b62270c0318df3130614dc9e4909c9be74d3c6f980b70166018c48a909b279613fa6f9c20500c637cc00c8009205f108c330813c9be713f484e891581e216c46f989c2916322c41d189149e8b425c226909c840b08144ef4df38a5626524efc0631e7508164ef8443087e11146f98f431e823d142da93c48407081410187c6a0171c54313c7c710951426284887c81e3168431380f08c13175c2fd40f181e24f0c02e8deb0e5504f600a8009253e04d2078c05d10ee3aea077c2d100a61dd43bd93930e961d4c304860501de03c412c87c7027a212c38a888c9def02cc05280611fa2402c9e981ef07ca066c81783d5030e211477b4e2185b600026fac0b7014a111485490b11bea131a313c8770c4e018c84b93c31c521caa313c877087e189c71093c52111189e22285b10c4e4ee443b90a9278638bc395462790ee189c21f8df3278a3d026fac0b701664eb42ce462790ee018c79c8df52789188e31386d90c454f4e05980a503e937ce00c80090dd61ba42118df2a75f111482c4fbf9ee205747df4fe7a09a10fc82c49a5831e3f9a43bc9a5089211349d784b50b62018c2a78e250e56499443b49cd82ba3f3a43bc65d10ee27a44e685cb26ee1c6a9e8c6f10e614f3e2318648934b16c49e7853d0a4a26929e7c063275e01749a78eaea79b199404d8484a797136c2cb53c98b62151a9d7c5b1275d4ee627e8550a75f017422184410a9e3afa9d6c70b27594d3e2d8854ea3d7055c2d64fe7810a47ac08e4fb3a0c63a52751c05d1d3d277e02e8e4e92730df49dc48718e06132c9a784f08b6302cc7f380a510e207d42d88fb31d461c844ef93b7275e3d9c0a1837d12713d9e02f805d1cc1277e031805f08863e540ae8fde90ef197432b89de90e33d9c7f38877070621c29e3c30f07d94f06239872a9cff197473f53bf82564eee1948346827b050409e9168a0c7110c2249042a0af1c241bd87209fcf0e147b34fb380c601747b0909e9ecf16c402e87211d464eec7b0c4431d813af60a18f9e9cff220425a888a8b6339fc75185b10e3d39ee7b08e7b02ba3eca751c0b701663f9a73fd057070a16c40308ebd202e017c7cf8e7f1d46415c05a80b3014a07d47f1815d06fa21d41a9907d07a63d56382871e9d7b16c473f8ebd1d46017c03184451f253af673f85b11d46058429288809d47018c02f805d1d7a397c2848eb09cff16c482b805d132a39fc7aa8ebd1d46256c43e80b3014a01740eb81f51ce13a8e02f805d1cbe0dec43e894102be3a8c1f08e709eab415c1c2899512b63d9c43e80b3014a017c0eb81f51ea93d9e2d8895b132a02cc05281f510fa075c0b08fe29cff)))) (q (q (ReplayFast.packedGroup 6 0x3b02029c4cd09d9002602980b3000a076c004815910fe018e02e8ebb10ee39ca004c0b30002018c004854504a9002604380b300c61c740008019001207720edc0b303b616842a781db0b4200140ab800104ab09542d841db800a055c059808700020064004888103b61c742a281dda742221a0edc00502ae018e44680530166146c000806300c221f4443850d0a1e188c333871510a6212c06990cb0e62224c9d686ab111503363af873080a7001402981570ece21ac06781a70002110c043806100ba077471e8e8108e23ad40668e8f03b600e41398e7c819b055c16880cc83b700041f9805d08860184740800502ae069c067876710d6039c0438e8f04e639f497f87a10322076a0eec0330459050620d854c80a7014c000844310fe01748608e3c80a7000422180b3000a039c043803303ba05049db85b7018e0204038848b088612bc05a806100ba014c00b84810cca195c14d8e811d6a3a1c7b083f305ae1f040d88774828321fc004801706de4f4c1f2872b1cfe19948e980c70886018402e80531d023a3c0a08e7c86df110c9db41dd88de24520a0c1fb05a240bc214876f02820dba066c0cf034e039c02980cd07ba0772167c75304b508162b3818483131bac2a341498dd61b9c2a3414785161ef416740cd8f4a1e843c48773084e052200ac1a701ce00543c487a503b6063c77d40cb819211dc4288015802a423a059c0011faa02cc000843f088a423400080b3088a10fc70f8204816700147ec800102b61422043c005010e0174000805f0166395c6fd843f08863dc41028f748167021c00281591d45021e751800100c6110c04380c11fce419423b8ef4810f001401680550002110c002802d016a018c030805f00a6005c3b087630fb61db47f390091ef64194073846908ee417c77a849107e6115c04387c10c560a7414d9024802b06c428681488003018c82c801500c620fc81a80010f02005400287690166018c3ee40b38312039c0ac80cb0166018c03080531e8a3bfc234900f21260b443bb87610ec61e1c3b6814720ea0f848fe909f0362422a000c78110fe00143b4801510ee20fc0c4815910d600041f093d30b6e0564031806100a6403c84b9035213e0b44066877703624822000c18900c601848079097206a41d416880cd00011e0600a876900c61e04840887510ef3fe4395483f907e1e04395483f87ca20fa43ad0830892425a41fc0b5014a19747c247dd9e8a11dc840478180c638a200ac01500c63f7a00ac0150ece1da443a8005019200b441f81888ecf16843ee411d834e469a00ac875002a1da4002805f00c63e3c0d380e702c603240168ffd00aa1d9c3b185a10f020474273854890eb00140c3818f00c63bfc00a876910ea0294004809d0cca018c2388e230e5521d60528009013a199448a847c907f069c3b34765834e03243b34015802a069c0c4c05f00c63e5200ac769000a058c064802d002a4f0c0c4872b020e018c02f86e910fe37fc70e8df10346039c0c789a5082222da0c4d3c300c611dc39586eb0dce387422585471c4900563b4800502c6032401680150eca1e9200ac5a10ed200140b180c903b6018c0028769002a063c77f40158312061c03180b3002a11dc41f818510ea38743be487588da018c225877d0daa38942da856a907f018c704877c8fbb169c43b47c180ea08043a544938cba17ea1f7c107034508b60c787a2835f1c7c36d8500829717e409ec6df0a0500160a58005027a0fbc9e2413d827a052c031805d1d6603c6754843b1d7500160a5813d035e018c02e80051d6600de02e8ea900ba00dc2dd8e72806f10ec4de40058296017474f822d029604f407883ef000a018c02e8ea70f8238e401b80c30356072c2b984930b811f060e585730f4f17043bec4790e55124e39580b500c6017402980170cca195c235829b1d563a1424982d7107e0a8c1538e8b04e639e2002c0f10efa15cc0e585c108f2052c02e80051c791df60a5872b07df017400a80090dda1bac09a8de881df4b143554005829606bc02e8015001200142a28383026a393a002c13d0296017475480c300e203c40d7814b045a06ac7b3850d092e146c02e805307de00dc3d382731d1e0b443be80ef0fba00123d3c0370186125c0d580b500ba014c00b8deb1cfa1cac332865705363a1c16b82a7107d08b60a5806100ba3a020a5c06300c2052c807822d0296018c7108f3a8ecf05743e08054845b052c3b389df045a08040fd80b500c6002400b90271ffe0ae41a1829b0caa09423b3cdf5006211240a5813d035e03c405a806300be014c00b939f1ee611ac7fc81b120a24e8c7e086650cae01dc24980c90536408416b915a845b37d40188449029606bc078806300be014c00a80091f2a425c0d893c31ff216847ef80c902ba21ac02a87630ece1ea43d381db030e04bc19b834306ea21f47ff8875028a08b4206874aa05f0aac0434ff98b764f0a77bc65b0bae17e26fac13d0296018c841442d90a61c6a0a5c443087e04f4844843f027a052c0d7843f027a37d42dd842d02ba3f5a6fac42d088610fc09e805f205e3cdc6fa815d1f1937d66fa909b1dee3fe41a193aaa13737d49e2502f80c63f9a216c0f1027a10fc0a582558a1a21f20a5c05f1f1904f60d7813d205e426a002c42d000a09540a5509b90fe08147a0502fa05e) (q (ReplayFast.packedGroup 6 0x2ba457b8aed1f0a49e27e9d227224e1c5a7c7c287124a38247e8839f15823e3c5624fd197fa30047c7d2271f0b172c94c88029ecf0a3403f830f1d5e119c00c802307ee3d9c7c28f8b8e56121436b84c323ee0e4a7c2c30f1d5e01fc04980bf0e560eec7bac6d707253d9e1c68185036a0faa757c4bb094e1af202fceaf00bd268e17389a325793d168a884f49df70c341654eed817207d2771d1090e353b4695286389d5f05fc869856c9d5710ac3054ea78cd60332751d15111e53a2e8a087150dea30b249ac411220d017e02f88c8921f0c1c16548c9a1b215b2461c66b22b123063af918e917b2b2c1cf8c06916f4a5433588a99046219c39948a7980230245fd85cb0dea490a451d0cd218d06465ff8abb17f615a40c8886e849b2b3c1cf8c0a831309342ff405f80be0622450c84f232d017e22d845f00fe017c2d28291030624d202fc38d0e561b443a186e7071e243c22d828700fe113c6c188a700be01841b88e8b0dd21b9c45183a3117a22dc46488c1118622a445085cb252a1bc4265831f1d1f205c4154e8b897e3a1e2a685bc9d0b19c497e4e81836a02fa487c45b08be0a1c03f844f03060e34148872b0da21d0c4878935914e009c26080930b8212140708e80921f1ba4373891b124624bc48489350b961bc448786390a424902740c051059539fe1d1839b15d539e6561839f17fd395e91b87429c7b21348a04e39a47e4dc2715d2a50bdd38a62e5863910561f7c712c41125a5388e20892e29c43388431c882b109e1f7c38d85ef189d388662f8c4b18ba387e37890d69c3b09041654e0d83a22922704ce0907460e6c5724e09957a0e7c5fc492595920e7c60245a58b4a24926ffc5a70c4537f638e827c9bf7075c4f84df585d21aea6f8c7450e861c2c2844de98e0a1d0a0c4c18908b6117c03f81830522000445380271bd2039411f82ca9bd3121402888b186120b2a0c4c45b08be01fc238846d0132024c0c488b1114f0a340c080be8313062445349a583960ea41f548a780fe060c14880271147229c1d1890883130acc0c18137031116961d1839b1145062639585a5031116a61cd83a315e1169e17486a08b4b0e341f581b503dd0626373818103e6062427585a71c55168e5659295159d13ae28d85a50b4616a47e984eb1e4116964d290870b4a3f424efc6f10dee2fda4e9d141218e2fda2d3ce0d0b4e38b24dec80f105d26962758f3f0b4a3c72492c89b073e240a48ac6f91d5d23de7768ee291df070490f489381be20ca245c6f509150fce25783f281e31964078488da08e4202445c66b13a502160638084910f0b8497d488189964c8243fc4d1256508b6244822c840b070410240b381ae02ca0dec1b7029d03f607e81bc90bb0eac89c4827838e2172060c0c1104d21de32a929290eb070490d46458c8a4462436c04904a121ae0bf856e90a305fc41fc56d0dc60e5a3b4c4ad05d202fa3a9c7690ea51f761cd83a111ad1f6e36e83908f830bc41f5475b8eb643223dec7bd11e2195447a47bd8cc619644e547a5909e1c5a3d0c1e90b811e260bf82e48f0f1b748814781860e46423b4c6610ed219941d088f08ed31da4332865d0eef0e8447b4773865e0da23b6c11526451da632b83a10cca23d492385cb105620bc414884f0fbe203c41b936b0bda0e6c46f840911ae1da447d83850eda146c2a288ef096a16cc35881cb05e20fb23b4c7170dea23923a9c7530cca23443308657123a1da4492476d89fe1b6c3914769a48e172c41582a90fbe17ba3b3d23321711d4e3a9865d12511d4e436806f00ee01c403a8657124a1d4c0c987670c6e4a5492386390cce24dc48e85c70e164dcc33186210c3e1d0413080830952071c05f901f01ae3baa3b3c7530326195c4928829106e1ab4333866b126e1c2c3a0866511a20e741de89048ea7195c49280770cd21d4c9ab47638e1648ba3b0c3bf27111d4e414869d906e1ab234dc6e10c49189e2ec86550bf5151e35892c50e35143e19483928a13129c17486470d3d124682f90710c5e4092245c52109961452214c3a3074a2d72213c6ff0dea1bec6f043f3888621d2158c39705624412034c0551d7601a475f4055a01a3d12015c02b00a90f962fa93510d590dbe0fd82db04b10b9626d856c85af1b941fd82558bc6009a066c6f1019908b61f884548107084417240558182020c02a42098cae1794230864883bb0774663852119f1077628e852719a1076e104826682931a6c05e869c81e30a4c16240ed8ce21ccc43287d110220d5c365860c81971ea43d940b38566021e025809c80c701cc07681ad22d1017601d91ec806f148c294852f1a81005602290e480131bcc2e493770e2d001631387168003017c0008009000a3d9c2228fa0800b001402f8009000200dc21f844300ba4f147cd4005801200040028015006e10fc02e802d0b6a16ec2d0805f0e561df423a8f4f1f163b440648163035608b202ec05f10fe37f201bc0091ecd00560048f670002002402f84431f3500260008037087e110c00490890166005443b85bb02910056002803702b2000405981db000a00dc0ac8001087e00b400480b301ce16842da8fd70192032c00a4037800a00040598009010e055c01b854f00ba1b9c07884af00c5021e0598001010e076e12a854e810f0024059800100ba03c443e85b50a1a) (ReplayFast.packedGroup 6 0xea49c78be4a6434c248b9809b089e4eac2668f85264244ec61e85cb0c7220bc402855b276f1604610532198a2311c2e58639105620bc3f593209f0b313c6328f8518894eae8b9844f186230e46178c3b2103172c29990810c714e961318622a607026c03f84a708ce00641fb93cd098602fc39581770dae067c0dc83929dd3312c61a8c1726063ba29d1ce571ffa0e349d0c46703424e7e011801102694e4e38c884d0fd21ffc2779227020e05cc0d040b7816e119a9bbc40508cd4d3e42688550fd24c86407923aa61312fc35c513b899a417c40087ff0fd6202c91d4ee9889e45cc774900f897e4092774cc5d18be3104807853320be44ec20487ff020e202c7744f8b813601fc18792571d5e11a42618f8b02ee02fa981c09b089e129c35091731fb2104480740058ba21bcc00252ff8fde206a0c5d2ab03154bee563839f1805449e8938ac0a56745dc450c8a110c94906299905f100242c64279140a14319c48ac4ed187562fc2453c3f70bf1168e1de8df0831745cc0c5828d00be113c45391510b4538c61d1839b15e92cd6566839f18112cce85888bc8b470a1c39586d70b462ccc59a8e3107462c1c9498b089c6338c41d185371da24a54840c6f124813b467688b369c630e8c5918b470cd638c42c08b16966b420459a83a316092cd614383a3168a428459a8b210de2172c2668639105620bc40b8805063e489c570929982e648ce1db938ea2a3129c350508187462d0a599d08122a20e8c5a08b3324664a3e8a0923fa6c22132919c521162545461d18b3e8b4748cc2d18c1d18324a4c60d45a3a53245445668acf251e168a8a8d2b3247e454494a866b0de220bc411880510ce489c90d8732a47f30c491f8521183d4ace61c8c65099a4a5441788050ab616046155299986e318c62684cd0b9618e441788050ab61604614523398be317461a8ac9182e1bc426692990e2a21343f487ff24654a662908c26a277417c266853322754a4e94a928f8de21e963d2882aa47f172c31c882b105e213c3f5880522821c5461d86c52467489c0c684ee9f0b3e1482f48a7914e1cac6f886d1079a1cfc253846724660fdc2608093090938e6426871a9c5314cc86348a79be20ef470488a7247e37c41e483bd089e38a439f86ef07460e6c5688ae715d22bb418f84cb0b961f2440290b91cfd38a6453923f1be20f341de8287089e129c233923307ee024c24280e5059608741d1839b1c522bb2453d23f1be20ef4143844f1cf2382494793730a62229c1cf8acb159a2b1c71c9356a51f37c41e683bd050e113c33384a70c6e119c91988bd10520fdc0498837090a49ae25786aaa47f37c41de85a8a467119c00c92bca43f422c126521b875248260b98392924b0e6c66645a98b5224928fec82923db20dc35551d3896a1aaa70ec3071c39426e2c0909aa2ef1be43388730a2b70e8c584515198a23b4460e512987462d02893c39f17f94466383861ea213343c3388d06a1630e8c850c39b15e5426e21590a0a1170e8c1cd8af6a10f1524393508187462c0a6ddc66b0cf236ea6a7c66b0cf2353a83ac117022a281a817c66b0cf231520e4c6e70e0a1cfc2538467080610140e4418ba05e062a82fc4cd26b141462768511087616aa823c705241540be25384bb204b0c2c35e4ed18b963b449b55021a196463a807cc351882317462f84cd0a664d64806d12909d93ff691b920a9fcf30ec5678c2d1fce31927ead2b510993e3e08b811513e93c86028842283170c2c0c541c98e0a3c820c5c05f08ce0fdc20285f900be3e3c7b381c9056e3f640f8818a9eeb0f249c74f218dca0e243a1418b856e3f64233821d22e600647b3828d00fe3dd405f8fd103160e6c73f928f07520e8c5748af515ee38862bc885e83173f648b98f67089e3c8422782871ece382403f828d08ce006405f8fd90046004409b8fd103163fe4143844f0a620e7c56285cb1c413f461e68e569e432b246028c4103a63c827bac4c30d81072602f846722e63e3c00c8f67089e0b2c23680931eea07240e58f210736403473f4f219cf23ff45fe8c0926062fea0e4c44f00be3d9c233801907ee008c00881371f1e45cc165846d00fe0a3404980bf1eea07241e683c71e4216a41cd8fd1063e0e8c5684f21850e24940c58ff9073e2b045668acf15722af4275c4eb099a431c893935883930a1c1c9938f1cae072418e813b1e4216a41cd8fd19cfe38241d18ae915ea2bdc57684cd0de2172c89293589e433f2c0c58f211cf20e7c2758abc9e433f542e58639073e20ac566926b1571062e5fe8abb17fe302c7e88579031606347904fcb986a2b246028c4117e23f2c62f4f758b821cac9b28f74a01b0e8c5748af526062b9a7fec39f15822b349818abe9ff30e7c5614fd598a2313c5f683ab26253e3e185805f071a3d9c7c782cb1faa09041cd8fd908ce0fdc72b8e7f1c120e8c5748af715da15e4208908e9fab3f64233838d02e60fdc2028f67050e113c7ea8e570bf23f441cf8ac115862b145678579211e104455e4fcb8af2074c1d58fca9fcf074c9814fd19fa22fe27eacfd908ce0fdc2278c17186a2b246028c41244e1ffc4058fd49fb312fc8c24fd583a6121472b84af0b5e317a7c7c05f08ce008c0c281b5071a05cc1fb84051ece0a1c22782b708da17f47c78e570b8216a41d1839b1cfe))) (q (ReplayFast.packedGroup 6 0xe6c9ecc3a116e94f5e1d28b4ca7a7146c39353cb87422ac2944d3c524520e844158ab71556213c94453c587422ab29dcc4a7017d4e8e1d28b58a6070e845c0527b873a2d62926c3a5169547e61cd8ac29c7b4ad471e48a7880a229a893c39b15dd449627181830ad9395e1de8e56a1170f247f3c70d0e853f2e18586c09da33b4462f4e7f8dc60e4a41fc17f119113ae02f8851026f4aac09b424d84820b120f9c7db0e8504de02f883f016e01fc09b84bf0b821cac12686d7072249348fc413780be20fc1608e0900be4c0c41f8fd122e60b0422781f3026d09360da81b9072907ce1cd908b1cfd064619783c7072104de41f93030176119c0118011026e0fdc7e8917300be0b0422781f3075206e40df83c7072e1b5c93d8e7903223f9c59a9127073e13ac55c41f39fa202ec23383f722e60b042278391072a0c7436b832f03e649ec7e58e792746172c59a9127049a1bc4266912520bd4e8e6188c4f18a213ac5f6530380be4c0c9d0d28b072d4c0e41f81850046119c25d84a72605422e1d1908b15ea4904574530386161afa0c8c19118150b0618782c5058e3abc16084670dae008c1cb8391037e061293dc46d0d6e0b1a8fcc31123f20bbc35e483f80fe017c22f845b107e49ec0c081830b4a4c0a9acc099058d4c0e18882c5058e02641198026a4f70c3c163846d0d8147e618891f9017d49362539024a47714ac38a51378e0e18a2840c1d3039e29f2718ce311669403e51a90db17ed38367068aec9dd314f46f8c54314f9377605d83d29aa7074c500479d8f3a16b20f9c1b503e60614055802308cd279e2be8d6093771074926499f86f20d9a4c7c0f7025d24964cf857d13cd072605e846683171ffc93d405f8316017c143844f1dd2263c49281c91376354c6f88db507364a4c6694db58736333a6a9c9bb0392249477482871be24aac2278d53274248a46da9295260536d622792291bba1bc49d58a8c937707244928ee9051a026c05b8287089e168c9dc89bb1c3a026c1438db52102403c4459295279634e2807cd4b0b9648a441587df201d42061438d471a7e48a44178805217234926dacd331a6e4f4c69649bb813602dc9dc93a30136113c4dd93a1245236d494a86390d864eac5484db59b6a44ec6eb49bb813626ec84086f1252a20ac414884f106e4f1489b8d90a10336846cc85cb0a6618e4415882f109e1fac40787150d8a48ea4ddcdb11b3a42046ca41c9924a3ba4146809b016e07244dd839b22e633424ddc44f0b4645cc9dc8d5d1ab234d44458d4083934aac4dd89251dd20a1c22781c91aa64e849ac9295073648a46805303873634126eec39b1a2d354e1cd8ceb19ce4f4c67741c9850e113c0e48ddd274218e42e5839b1a0526ee492809b050e168c70e9173089e26ec9d086390b96375494a8dd8937745cc2278d9f1b5e4f4c6d9433d863e0cf2492cee91376354c4928ee91376354c9818df126121bc49d593a587362932981cee913763f4c6a9c28d013602dc2d193b92606354c6988d57234234f2981c09b1c3a4c0a9d1c09b1c394c0e04d80b727724c0c9d193a515021bc49d540b7803202da9d2c9e72772370a9d1c4cd269f14cc9a7871aa607026c4d98d9b1b5a4ee43788d930a661c54426934f102a1b24807c5ef043a243a4ddcee913764c0c80791731aa9403e146900f22e626da984c39b1a25403e266809b089e45cc4f18de52772403c6e05303a2e636aa4ddc1c90b4626de1cd8d10931f017c0c58ee9051a026c143844f25564e8c981898f1f1626dc4dd93a527ae4c241cd8cc8a6130a1c2e58639073620bc40293d92612331a9ecd0b919854f5e378809b089e14dc9c953d5897e16f29c9c4cd27254eae08a919aa74b4e941cd8cd2a74b113c9d09359873618e42e58d0493773e2c8b989bb26b20e6c6685359a606113c9d0922922e6113c9ac93091b6d4d66266900f8af2417c40087ff0fd6202c29893d693770e6c68c49b7851a3e2c98192ab136e26ec807839b1989403e378900f050e113c1cd8ce519ce14cc921c5cb24853e2e981830f1f163abc00c8466937726ec7c5839b19dd26de8b989b71f1637761cd8cec931f017c0c5828d2606026c9d18ee9275637744c78f8b1249377698192ab0136440422784cd1bba3f6425f8459279a16f4204851b09da108c3f3804f0ffa06840b992269bbb133404d844f26b2377437885372725377604d8dc30a664d3c8638cbf0e321bcc9d28ddca6b313348b9844f1b8237942bc935910021ffc3f5880b27aa4f5e2d684ef0396041c4ce53d58a3a36229d5c28d26063ba44d98f8b1fa70e6c6744ee9a5560a1c2278ee927563f4c9ea93d710524e8441b8c1318324f1460e53d78c72172c628929518994f566188c3718764f4e94a93cba78a4f264038834a743133404d844f105620bc3f58805244e05cc0d0810709e610249e6849b27414f1633592ad0d56102425793cca7871bf41d587329fa7026c2278c35182e317c8b98c5d0de24f0c0b98fd2a78706840838139145d4ee603f81e91b06067c2e0817722d94eae7748df19be23b1a9c7c6f70e2d37c604d84a708ce008c0089321071a37c2990c13503413ba6146809b050e113c8b993a31dd24c0c9908c13181e30744848c1b0b963e2c31c8bf9105e208c4028867271e4c24608538f8af249e48a5885d02e6) (q (ReplayFast.packedGroup 6 0x7cc253868b2852119a59ac2ad026e49042e593090cba4dd405b807f089e4e94233802507ee4eac333868b0c660a6c926882b03e6213c1e680bf0986453459a8ac30a662cd49b892faa75704dc763c65d1d8d4e9609b8ffd8cba3ff29c9d24d27f54c2632e82ad016e01fca178fd11ffa0c42920d375089e30f46278c31189214cc3798767184504de32e8136a0430e847e9c3a3156138f61cd8b809c530e6c5bc49b798060e745ab4137a2e638f47149241055a12fc984813728ba408425f86f1136e4eac7e987a127953f4e25f93a5136f2b245ac87a1113504de1568e3d1c52490425f93091fa612fc09b8c5d167e1e844db4137897e113c3788137013616f428d93929fa730d458f87a11fa54c2662f8b410f424c22920ce29055a50ac227945b28ba4f9c9fc92411b814fe6a2f86f120be15e429988050ffe21a4405873127f216aa9f3d3e728b9517e1d08bbca8bb2ec41d08c34a8b7317ca2cc3a117b54906920944787422f629f3cc5d248231029c2c41109d938a68b98e289fb312fc3d08fd8a04b0e6ca234e29a04a38a415684bf0b824f9c4d1c0b700fe119c8c2801101aa1cac9c2809d0dae0e5c1c981e11345409671482ad097e40942539185013604da02fc05f026e026c9e682c9287f0fdc7904e29a55638a2a1dc3a1155550b61d08aa8a84321a47c25405a8762ffa7c2c6790df21cc2714ce3d055a113ca15943f280a3e14714942d28aa1334a2c83a1284151662e58803100a208c91483a1050e26c45b8831f0dfa1f22a2ac3a1176950b61d08bca9c53113c378942d28aa13344ec83a11c5214845ce4e298b9638a45b49457863e402aa2ad45128a70e845d554518a66513e37894459bde1c62a16d13b24820e845dc513b87422eb27c2d405089e44ec6278c39188a3e142e584cd20be15e41438801100a26c44348bf522721bf41d4942d102d44ee227913b288a27645a985372541276626685cb0de2417c2bc88011006201440b882310d20c7491489d9229551166178b510a664a862e59141109a205441485ef054a48a289dc6f1089e2b146188c3d20be15e489d880508da21a495086b8a80b5114a029448a8970e845f05405889e512ca02944d87422f0aa02c3a1280a42e45d4544b87422f32a24c3a1176d51166288c47288a5016a028800a88b30ec22790b9185950fea1582ad089e50dca22943ea88f0e845c2543fa87250fc604924117fd5116a21839b07422dec9208b84a8870e6ca20c3a116f150fea1d9241287b0e745ae543b873a2d4aa1ccbfd073a2d42a1bd433286b0e6c1d08b86a8672d7c1ce8c0aa8630c3ca174f8ba6aa0a347c5542f826e017c9aa542d863a0e42a15c13700be0c2c9aa5429804a0a6aa13cb731752050c50e4e3d874638f2a12c17307293f6603f84bf1fb21cac2e080bd01763abc36b83e3223e0e440c280210535508e14d8390a8432ed482f8bc0a7c7043c51a4fd988ce00447ec8d83013938f671e8187026e4f8a71ec187026e50841d28b5f082214dc71e5421830e04dc1d292ab16a90ab632e82aca83f2d341d28abca83b0e74604541b873a3002a0cc3bd03e5505e19789b1076e1c241bd808306d150561e392bca82715f43985411874a2b1a9fac3a5158913ae215852b09d54fae0c083cd0fca15b2275c4eb0e31395e3ea884a89d7214c40e860a855b0ab427593f5107e395c9f593faa7eb4fd415653f18b921bcc86b53d7863e1c043e34317862e1b02156d3d7055a13ac41f93f0a50718042fd841f25054f5e1d193d6a81f0c541f353d789d60ab49eb51ada35a1b02828c80f0ff61fbc37d84cb0afa41429f0c70f06d90ab695582aca2cf02e40f642ad855a4f84275883f22cd4a265c283a11811459e8b383a122e62ad28b3d173159940865ec889587423172156d3e109d60ab444a883f2795225615693e108b613ac03f902122ce12fc2e0883f0742225455181e3223a1b028b3d021055a4f84275883f08b601fc22783a1112a2a8c39586d50dae15b40c0911d25120a1c1c883b922ce1b02714ce2913614fde1d08b7ca0430e6c1564e158e3637be426891b902a4daa156d3e1055a20fc564489b873a3012156d3e109d6246c41f93f708b601fc2278a9f11362aec39586d50ada060488e902108d211b42088def055a38529fbc83f158938a6143924292374f8422d84eb089e246ca068e29097e40869fb936a9c530e745af8b491c522d4c1d5884b20422d3aa06c39d16a9246e48d839d28194fde2e58813100e4fdc319540d865e233c5af8a9f02fe21441c98b4f050e0b9c1d483c724524b3c411911b10ce463c5a9491b865e4494562891b02fe21441c982e7078e0a6c967800f26430244990540b862a1af29f0c4eb07464f82a04c4bf0b814f869f093a2a8073b4460253e1a8064f82a03c2e90721500e2e5845b089e0e94926872b0daa15b40c094030c6620aca02c7df26d5500e03f88cf223a199c35d540198ca19e462b51bb862e46ea714cb491c522d4a9ffc7050e7d4ff61d08aa2a7f72a7c1ce8abaa7eb13ac1d193f4a7f312bc9fbc6670d714fd672b924ca7e71bcc38b53f1a7ba2af29f7cb930742305a9f6c3a115694fae1d0839b15454fa624d93e7894e1ae29f2c5d10cf218ca9f1d17308514f861d28b548f571eac114524d873e49329efc3a117254f761d08aa4a7b7) (ReplayFast.packedGroup 6 0x1bf439854c5877a5312ab0c3d3223d557e1438634aabb527c9629370aab7214c40e860caab305cca47478586421e1408d5557822a4caaaaac25d0c49554e0fe874d0f760a2aaa8c5d70bf9180632d8600a9cb156ca728560aa9f431c5f2551986f226c4041923302f65462aa6c66b0d55552e3448596808b011413f525b8dd2175c92d5311899a4c42aa4c2470c014b269648716aa8f40946045545a7b6550e9d28bf8aa831bdc3798c82aa7f0e845c640ed8dfa03b2a9ec66b219d396672c84f0aa770c7c37b835680270e4c1ca8013066653d2a9cc13529d554de3798c589b2f365c2668d40aa6b54d46228531183554d629e8537182154ce8c79139193154c605693fcaa5f174433484ea802701ec00994e6aa5b34cc8d18d24aa5701840419529a9a60e42a93c01704360a5405f551daa3a14c429e8a63006e349aa8ed5270a6e5472a7ad4f529bd549e68e852b1a8154961d094d4aa4701ec00e9430aa43233ca8fc39d1205547628f8d72aa3748cca8cc3b702ee053c1b355178a7a149461555159872149c60f54c78e0a0ef4a5b912d095a165c05694c68317468c2ba818aaa27129425393feaa230ca40958245069154166138a2f17e254142689114a9cb05cca72550f8ba219a431a550d8dee1bd45f3550b873a2d22a84cb4f2a0f0e745fd5505986a15d46135503894a1672a80c6250c3e098435054ff8a7e149451254fda9f230ec2ba8c2ca9f719ac85694f98afa15e460f54f7985230dc6318c55205e426aa7ac0b5053553b6a7694f3945214bc6105433a9e2230ca1954f196b60e7460354ef87d209cc1f554ed8a82149c51254eba9960e4ca74c1b90339539e1c9839500fa534aa72c5730f0d538e03d807d0729538605180ad03ea4c7aa6fd4d3004e53760bd9430a9b33dd40bd94d8a9b7150c2958a68a9b33dd4a5f94d782ee053aa6acbb523462e9aa69c333066a009aa68c07b00f20682a67c6f70dea31a2a62c395072601f436e94c48f0f1e1ca5b54cd877a0fa2a65c19d034203540fa54c985ba0a6aa63c1c127f953161de911f072a530e1748740a9831bd437b8c8ea97f0cbc1e4870d28ce0dc2a5ec597297712b43a054b98722191437254b7877a1d0aa5ac66b27a152ce1d08bc0a96309ac39054afa8fa1c62a56c0ef228150962e8867913ba4bf2362c6c5075218d42ae8287284952ae0f283eaa9531c3c13185d70c41529e1d08bb2a94b15f466a537b876e0cbc9bd54a3a58e465aa50c3a92931527e33886aa93ab0cbc4ea44ab8c4a18842558430a7fb02e40e3911e8bab0e6c5c14583850e4ff20a3c66b0dfa465c867884d10a6212c1d783b11052034c86592950c661ab435585830baa03440a3549d87420e6c5bd549b82e61582a4cc709065e525e1c88393010605dc0bd937aa92b19ac37d8732a92706840ce845b24495246083948f83960672a46c1731ee9522e1439489865e0f241c85263a4c6463a16bc02706660b5aa43c57d229d52162158914a90720043fb9114a903050ca3fc3851ef150663fb8800a3430e848d045a38b465062a3ec6f10dee32fa8d0cbd723422f6aa3dc661242151e60ca8184a6070e6c9815477a0424e8c564547587422e6a4f3c57913cd51ce1d5918ea8e317446e5546f83320e52604d43d181151b638785e30dc951ae06b809ca82350445ab5469874a2b3aa33c0830721519607b8396a837506c5aa5463873a2ffaa30c097083a1212a18c39707260b9c14d542f8286088c7ae542b87422dfaa14c53d27ce17ba02fd3e900bd4ff61d48394a7f71b841c853f988522b329f4c6eb23f54f9e86a8714a797140c9e2c40925a54cf62e884eaa4f307b42e0521ba19644e27ecc6eb1f9d268e26d88a780a2013428147a58af220044329279026f486c8a5405f826e017c60b89a327bd017e32e917300bd126e1c2831504f90b061d08b98855b196c35c40b78dce0cbc38486e480bf0ab402f80b70cb6229c23383151d5d02de02f8137055a3f641609309055a197416080b700fe126c2538467004a4cf43d284c325163e2a99ec3b905d22cd694583908f4b197499e449b855a19741608b35026e02dc880807f089e3d9c24d84c308ce1cac01284050dae1b447c583b90722020c31487a49f1702fc14d83bb07213d9e32e940a858319747c58f6705813e2e187865d1f153f6632e805f166a04dc156844f1836307460993c51fb22d34608853d25414f1632e9430a6130e845cb525789a22e223d2c3a117321e945c84fef8cbe495a02fc137278a017c9f38cd11fa204dc8458c6726ea332c2e886f719924c247f78b7480bf3f449e584bf026e4f149f3865d0742017c5ba53e787364f129f2c3d307211e9637887a527c94f2e09b93c5055a4f2a970d2e126d14f2e227839b198a334c6688cc70de2330c3b3c5270ecd4f1609b8bf913464e961ce8b4c9347197ca154137826e4c244d18b351ffa4c0c09b8b3513464c24920c39b1ffb226c5ac4b35855a4c2492049a3855a2cd425f81370cba4c242e08ffd13454e4e2089341a6d64d0440d4b35966a3f4632d92aa966b19748b98b349d8f4f149c94b35966a0ab409b9309274a490405b8467004a0fdc763868b05363f449e2c39b07464ff29d5c3a327893f4632e872b03e61b5c7e892cf098645329d2c65d27d12cd6156813726122cd4920c3bd0e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x75425992d30eea1f84116486d814205cc4a5953910da2ea45db8b87143a14a48d1857503ae4c02436cf49073a33bc5298ce31a2e14a425a818a8fb31bec37e8c908f3315e43ec40b786525032050c0b706525384199926501420ea41ca911f01060b7405480b903ea067c436803f04fd028605090c12a7202dc197831d1e920e6c9cd82cd260619ac39b88650fa20e845b08b7714161bf4899467d8af215f453342cd8af25292050d0c1016e0ca4a70832f129654e42ca8f4929fa02841d48395223e0b7417480a9017a131ca0194cb07562d2481b8bf2814354e44a580b7065253f486094e1066a0cbc0a885951e92061c7fe938d29fe50d47cf907d1f62558402b8175035a0bbc03980a9017a0b343cc90b303ea131c33e8fe3214e033c050538d929654e405b832921820cbca7083330dc63d249328549137609449c694359ffa165405c80a70176131c35094cb073a50d45ad50378cd60bcc81b54cb980e50d625a94faa71b558405490e5271a0e5404182dd04fd4e3617582e104fd430605b8329129650da6fec19d299602e40dc911e816f02dc88292652ba6503205bc393129650c41cb82191e9250d405b92610372067c373802129d6003c8828dfd2ba643049c648a9915258b26fec94b28620e5c10c8f49286a02dc93086e7260a0a54053831b010644146fe5435929654e42ca94eb2862009401084e5025613e436d962f086a53dca1a839307520e5c14383a12c56218c4149303073658b433c8b7ea86b252ca9c859529d650c4012802109ca04ac27c86db2c5e10d4a7b894b286953de0a494ff29fa3ff4859962929ed58bea1883970432020c01284aaac5b172c31a51798cf245e2b15d18f174a3a145d05629a05e589e3348c58a60b4c14a18553982fe252cb1086e32862003c88284e309b6574ca9c562588be534ab11cb5f0ad22d3ab10c17f0ae249c422d95310b39587e0bf83290a1e548c93093fd037215bcafcc473033d252eafc894aac3b0e141f4561593761054a6953f787364e6a9ccc5310822014a4a5c94b0736252c373872b0cba4e649cdc3a117054e664a5956d24ca4e649fb83a117022de45058b610b9612d429f831f16ee1c0c2ba84d127354e664a5833729c21b9c395870502fe583437183330ae249c422f84730ae606842d894df025215247aa494b8dce1cac32e956d12965854a789399073a2d445a48a09096a14fc0eb85b3101a1fdcaba8b4ea7332ff45f18c07144212d429f8bfb0e06050c2ba84d12732144ab0ad6150652586e09582beac2b252c93296172c2a4e941ce8b5916a21334af48b54ac330e745c756178e0a0e0cae65363896a4d8c8f655d986660e24aec5615980a2ff46008bf92c2714c4aeac411099a4d024a5c7050dce05fc4a584db0f124c9c2b889bb0ae6164c22f85b12996534c095960c929705fc373872b2baa252aaefd5df1989584629a957cabab0ca40bf95d4ac1f44b42568de8ac1b582ca919431072e0e4c007801700420b9c98383cd017e136c990560b8b22116c2b7556f88ce11fa4a5d56f066a57440e586e30ae249c423985730342041caa1894b2a1155beab79430ac13003c0108134ac0f050c38184d12c0b15d48d19419a832144ab01c4a50b2d5806673839d175957fe66c839d173d4e0691393810c6557ee26695faabfb009427255fb8aba20043f595fb0a6a1474507839d148557ee26684ef020e0afa97fc3cb225a0ba492c44f389e64bfc9b455f9a98a05fca63557daafa4b92afbc39b27ed4c760bf931ca81b57dc1cd940cabef4fdc60055f5a6063ff2af9c39d178d57c61cd8b50abdf51045fe55eda6063012af5ca1502862e7aaf4c5312725579e1cd9438abcb4f645fc55e3941a2e240eb95e18aea16b2aefcc671482330ca41c4d129055776a18839700425772a41c5752906468aaeec02509ca4c1aaedc4cb2b01576689682e90535575e19495d5a20a574e1c190f6ab370ca41c0959aaba306740cf8047026954be37a952eab9f540c2b855cd8a921c8aae2d5c51a31572e2b98512ab930e74ae3cbe10ad22e9aae2c56919c1570e66e839d174525561ce8954ab831bd491a51578812455aadfc199068d56f61de92592b760a6a636cc6d265a291aaddc0bd05d256daadcc177095a165aadbc5970e8956d60808150a76b4ed42d555b38e161d02ad8c3a9050e49624b1d419217123a6474839d12c547ae99191eb0a2556be08395ad86ea0d1aad5c979073a23e2ad4c2450bf9569e33594a297230e745c855a3ab464c42ad2c5790de214cc918880110ca4c448a595a382e60ea428755a1881211f2acfc39d19f533e65e0839d19f156761ce8cecab3744141a2559997320e74669559799d256561ce8bb0ab2716043fe855cab232e341ce8cc6ab1f33d41ce8bbcab1b147c29c8a68ab17149429f8a54ab130ca4a91802729ea02d41e99258ab0f344c1ce8bdaab0b33141ce8b8a849f049c1278348ab070e0c390558199aa0e745cd557fa8424c42843c381210d55f640087eb00a555ee1c29272aaf3012c0d05577990a348c52f957589a215d488a55738cd64f0a492c9250b6149861cb9261072550864029420aae30bcc356556f801e0084a9c556d87925262ab5c7d5106955a63348dbeaacf0b741c849dd906e20d441490cb0e621cdc36189dcaacb02ac2ce55638cd6) (ReplayFast.packedGroup 6 0x1b3e7a48dbb06ee531ca0b80a106520e04acd8345068e05cc10e8107025606541f483a91b2a1b3c6af8c8f1ae2347437e866b099a1ccc43187e927a613ba6afc6fb09a216041ae87348d9f357c3678a731a5636fe43187e9264536566ba8a871a864c8c3f68819123e4d1c6df437781420ddc89b4ce5804253722d8c6fb09a216042d846cf9abe3654a4a8d9886ef0ca4b0d8f490652548c3678dbb014233941bb95d7261e05cc5e18bab171a2da45ce8bbf0cd64f0c266858106b90dde38483772b994c3e0508dbb0d9e0ca4a918f49073a339667d8ce519ae331c5238cf7099a1bec2c0866b0e62218c3f487ff26461574977c10702e637f2367c0a10d9e44da972c43b0a291b3e3678dbb02ee4bbc1c5961b25c94bbe6f4960f0b2d4b96050961725ca52745a952e581420e84a3151af812e068a89dc3830e451b3eab68dbb0b96028489d91af25ca0c74aec8395075252746178beb184228a4268870302861b3a972c6e70e0a4c14a7584f91ea9476e0a1852d08563e428d7c329025653aa89dc6e70e0a36ec05095dd065244dea4e9404a10f01fc8d74dc597d6311cab18c429b7705fc2e580a1210e505ca62959b1e92588426486df0dc6445ca918393072e50c41d483bb07720a1c0418017017e116c4358573095a12a489b8dbb1f6258b46558d75188e2f444154dbb9b7655a46e25087a10e0284a4e5133a2c258b2843c17f0142575ca024f8b948e0e745094871828621c264bd0c11b4d2f4618f8703102d252e0b9819c90db12543cfc7e308a916c618f91da814302844a592650b6221b4492879f0b2a279c3ec94170e6e2f441d08b9f16d6520450a4bd19846312c5f68a2b09a244543fd88692ac63d2462647d9a27630c23cfd2650142505c3ec886d1296588436d86e309b6138c0bf9431002e003c1c983b907760ea4ae89087026a072c39194930a3621ac2b9879e924b2f341d08c5090db0284a0b894b24ca0ca41c0959b0e6e0d1c0b9817f025606542ca83e9075221b449289e70fb21cd443187ff25ca468c68f49259afe32d49a68a9090db368464e8a751ac2279c9a2479f8f3e1cd239bd18102a2008419a94308b632f4443687371296165405085b1124a516c2bc94171f16325c1d08ba316da520450b4c978af2309c5f88a2f02863e8a2d8cbd110da1cdc4a585950142325c2bc85b1282e3e2c89951dba61a558a899cf490af2505c89983a1070a43040a4930f174a2dbc9a28a18a3a72e945b78a19272a2e52899c579070a43040a4902f20dd43061c29346a167050c5184e8fa3064cca64bcbd110da1cdc4a585950142325c2d894171d1e3e2ca3f5087872650c41f080212ba13e2e8c0815102a6476c88b8021066a02e405d8f8a9d1f509c1d08c2d17ee050c51a4c978aea53f41d08ba88e6f252c2ca80a1282e0ca41c0959b068a0d1c0b99181043a041c095819503320fa41d48737192e15e4747886310ca1ffc3fb92e52aed3a3e8c791391929325e6c58cbf269a2a6239bcf4907da0bc41f483a91d1e15e4357873710c61ffc972952c8e6f463c89c8c968d5f15e4445866b089e1cdc4ee86af10c612bc40a93c508fd3a3e7478575234620043f588f319164d145324e8f9a5229c499587ed1032247c9a38d8490db252c5e88e8f28ba21b47a490a6a0fb463c89c8c8c90db41f4843866b10da219c06991d290db558c43650a7a94e30da843c799074253e283ecbb7206f0e8461d4e8f81420ca41c083470256421a5e8c0a1129605fcb1084c90dbe1b8c26d9523072e0e4ca18801707760ea4041828702fe566ca0b91171e924af422d886b0ae643ac25491371d1e2f447f183a117462db4b158bcf0df60c7c43185c910813f8e6138c170ad321bca48856897a33ec43358679205e0e845e84fb1ac5a458439b4e8f9f623a3ca2d4fb198c60e845ef4e8f8b963ec41d08bd516e61c04334831f1d1e58b27d8cb5f18b219a40e693c92c5927264e486349c570e74af74d9d820e08741a44ce3873a2d9a522d5f716a91b1641b88630d5a0f5c39b42cd8af2172c33587370d8a1cc20eac1730ab907362e586ad05420aa4715962c814302840b98f49129654e493281cd25de279c0ea8d011b3a35ec37d91a3100a21a442e8735294232c20eac1cd24ca54e44a580a102e64bbc0ea839d059907564f38cd903aa339a4b0c39b29e117ce20485f290db21b46b18c8d0cd652641d4873690db1bec8c78731075219aca4c8c9e89674e6c603422d87422ff20e6c0a102e63d24a9c886d039a1e6411682cd174a2ecc50c91a303ae14a498042cd8f320b342598a0f1746075c335896110d2203c25a85ae92c3217439b94a116c912ce37d91a3100a21a442e918f0e620ea4335949916d90b363cc8a1117362ec40eb852905131bec33593bd0b5908b63cc8b77170607545bc41cd90da02840b99539073a3d2414482cd0742073411681d52a110a261668cdf19d6293c26891a3100220143fb8869222a463ca508c74845b0ca416681cd03aa337411683772bf60d1c0958cc2845b19ac1668c692ac6218c40a87ff10524c442ae962d2bbe1324152812b2795075637d84d12346200440287f710d2463c39883a90cd65264639911514990736166896119aa33a452289650df614a42e5866b0e62218c43488151052203cb1686330b5a16ac1528289039a)) (q (ReplayFast.packedGroup 6 0x4a26b1686ab0d5a0344036526797022de45b085cb099a1e5286ac53316b22d246f7cdef218d3e2e1ce822c9f030e8461c4f65a04a2d7275ec68726ea1aec8df86b89b7713344968cd7843a0d3a216c819085924b629983290692041c961871a9223201498d4903853e58b2480d1fb1b5d1d1e093824306911aa611185cb266d07360e68837102a20a499985b1854a58b2274c39d2bc911469ed8b4c869f13a438d42f98ae6199c3a342d581a21aa416a82f883bb0e8460d406386ea36ea003c00708a216c4a6c800703ba114448085210996018c1a783a116d10d3e3ca85cb28bd018e0ee84cb00c653140bf94d9000e11444808521298246040b983bd014231046178beb0b96152c514814321923e04958884d0ae621040f9834f01063d92480c0a10f0b2f04337c3a1188907760038b8d08a200de1d08c10800f018ca6c94c502ee05fc01b866f0a660774003878512020e845d149018b9651d4266879507422d923cac6f728ad1e1629994c502fe05cc37a923528ba132c37a85cb28ae0e845b340078a665364a62817f02e60ef4a868007184e307c2e584cd24ce1ffc41488410aba0c742b983910e8a0c8614386670c69001e2999235186a2fa42e584cb0a660ef44888913218e21343f48829108223cc276831d064203ac20784130722001c14387950c6a18e424a84548cdf00dc03194d9298a05fc0b980a1030e11440a2866f0ecf0e845d3466f8996114e22985cb288d114e1d094d50cde2dc20a2cc2b187224c44968c5d17ea14c426585752346172c38187f12afa4ac4400840f082605143f588170f0a23ca01bc06329b253140bf817308a200dc22990d527be172c1d08b8b16c613448d1866f97a22002229cc0f181a13442ba86f50a4e468c95888010276213ca5f954e88a3018ca62817702fe07761de832924b256f410590fe806f53140bf81730142536401b8c8880c7077489b8063073607747c5806308a25364a8684530a660e745a88b49169e431c2ba8ebd109a215408387ff101e468caac85ac88a70e6c2998ffd02fe3dd4a8685cb073a2d245a790c70996335a228c06303ba0284812943c80c74f4c7c592890a6607749328063270a50d429989032a1a2fec5fe8767089e19740c5817308a1062e2ba818b22ae55f2228d1fb0dae339432e8397072650c41e6800f004a4c8495e84bb084611f2031d4d90a66018c1d08b7717021bd475e833b0d9d018e2998b4b12023014603950d17f62ff426585750ece1b3c38a845108a60a94112821f05522134429884b0ffe20a406987f30aba58b435885130cde12dc03153d39f164a240ee817f1eea14cc9e9943587422ddc5c08b610dea132c2e59456a7a705fc7ba8c052a1a2fec2e584cb0e2a335e4268841063a335a944c1dd01424a229c2c3c90e1a3dd4845874102ee552a965c6f521ad43561d08b889f170774aa24d9d8736550a66bc17f2c16548c6729105072e0e4ca188083079a003c10c93212a4d1b3e38a84e9a1aa4cca0eec0a106524f4c27492cb270a0774a6c94c10d9e0e747c58bbd0b96466c6ce90d683bb33d466b81dd0dea132ca02c715279721349e4c8150fd24ccc6ce84eea70b13a40508cf8a5975644274c6ed23f613a2671d0db0f2744543f9884a89d34f249e980a129b21e4c0b984e898d70e745d347f18e06050cb0244e9865213a49e594050fe2338cae0839d16c91fc663595c118d113a63f886f70a663af438c8107109a0d2440a87e9043a13a49c247f1a86a4b2c3f884cd0a6a0e74a6a8ba710021c0c0a185750fee144aa1acced14a233842ba84cd0a6a4e563819394a83333b4b088a508f27536439b80a10a960ca437695dd0a1e53ac377873b020e3af43c9940598ee0e745b84ebd8a661c6442687e911e613bc26695808f273af43c987f1873a286a3c9c53503ae500c3f88793073a05ac0a18ba6a80723cc9958d669d7b33b45288ce10aea14d475e53c9a7a60284a6c94032792143a01bcd271a6a298c01b9606a80753649e980a128064f260b995df25ae4ef49e4854121b62154407839d2bc62e2aa01c3cb29b20ca40509105072e53ac041810725ae4ef4a0293c92806019413f54058636035c070819ea807150486d88550f2205c40b681d70286330a9e9c17f06524414a188017072e020c28783cd2c164af4048819f01b6038413f53cb8a6614d451f53c998ce0e745b153c5873a285a9deca41073a28329cdc17f0a1e0ca437693050e7649c2279c4f309de10243f6847f1046113c914539582864ac29c6c703063e1f229a6c68b223a4c3ea5580bea56350642ae437782fe136cb06857113765892050d34d06ee02849328bb9268a0ddc05092651b224c3c19483812b3635aca63834702e636e40ca92b11abd4d36050926506ee4c3c5dc817f2b364d161d08c3ca61f0284932837722672ee41ce8cf09adf4cec41a437781420ddc5de8d6f074231026b7c37701420ca489983812b3635bc1a3817302fe06546c994c707d2370c1d48d5ea2670ddc050958e9b8b0e846214dbb865e519c3b94d95882214e49a046cf873a2eaa2d8cb9d074230821bbcdbb06ee531ca0b80a11e921b3c64785cb1ae216c45a98c21188636542c0866b054a44cc6e245b187422e745b485b1177d365661085811b8a218c40a90c1123e30fa6b8d453185d323e5e183a1188d) (q (ReplayFast.packedGroup 6 0x33946dd8bb7099a267c9bd8ba902761bbcb024dbb9b3e48cc0bb81731362020c1db853319ca0e8461d84cd133e4deca7e8c2d02761bbc9584d9fa8b614cc2e58d490742584c61d4d49976e133466b4d2d925a018c44a945b00c6588426495e899af2d7c3ca8b72925b018c44a81dd028a24b47d88cd71b5a51f454c8cf9a5ba466a66bcfb10a66172c6dd8cb3994a1bdc522c2a121ad24b644a814500c605fc8829621099224b244ac1dd028a018c44a82c1183922566ab8fb114ca322c2a0886f8dee200e36782a1843a43fa0eec14500c60774a1b95990542561cacc853319ae3892150d5870a664b64150839d1bde2dca150c5cb18f21bdc150821d285119be1e982cd85de0bac31142a18692041c8cd8a5283bb018ca1b814500c6566429981dd02fe44ca0eec17f072e0a1c1c99523028a018c93093fd037249c42b7819d0992113c08384ef0fda1fbc4118855245252ba0a2c0a124ca05145e581dd0652313a0eed265014205146a48bcb1b6e018c6ec81dd1a060a846cf8c4f0af237447d88a8f196614d490d87e710124cac2d6810703960d248828173262234b440283a910d24964ab1820b1baa0a6c18283ea85430514050926503ba340c5e58a45189d07761ce8bca828b02840a28bc1054219ba0a2c2a1014207740318cf9028a2f845ae8bd90b96200c37186d7065e2dc4b108bb5099a205c400882b10ca0b348fd8bdc900702845f08803176a13342bc886f02e64c4440087eb2aae286a40bc31f0dfa205a437d23307262dc41d4831f0dfa4c3489c4803814205fc1c983a917c2571c5d38107291e21ba0a2c1dd0542018c0a2832f0dae0c7437180a11eca0e840508c5d17ea172c37e96211872133440b88011056219416691fb18c1051667c81dd054202840319195112a02847b28ce50b9605144d88083074248cc0bb817313620a1c61c93111006208c31a94010e1e4dea0a2c0a11eca0e84050818717ea30e492581730289492e2bc8393075244e443187e9273146567b288950b960e840bf8397010650c4882952302fe48cc5fa839704320a1c1c983bb222e549c22d857110d61b542b991fb0d5e31827b2c3a118c933e605082a119f23d926e0c0631b2f1b8cb104cf981420a84812941c8543077405082a119f229146cb80a1150a36546e04cf981420a8467c51618cba1212150c2a122c23ec61948ce51f6145860ee82a1148a0ca403180a122c246546d58cbd152e486c3f392e6a43715e486587fd2b4644e28cac0a100c607741508a4522c20ca437691950af2492c88281732622200440287eb10d2486c973d32b25bb041c6fe521b947e558c8fd8a9aa32b028403181dd054229148b08329194637f453c81072806359c3f3857d09964cfa8b0cde51b6613346ca8a9c9bfb0dfc1a34a458652329a150c1dd0652548c0508063054229145f08b85143614d40eb8dfd176a15e42d6880b0fd21ffc99592ef262137f61949523014205fc2878dfd0752041cae34a458142291496e839d014233b42bc916102e61044a0c5161865244ce8828e2586ea43da522c3292a4602840bf850f1bfa0ea4083839d2b890a8619481dd00c602841508a4517c22ed45c28b710af20eac42e8d2d10c605cc3f491050692041c9958a1a948b028403181dd148a0e7463b4a45a5ce0a841948a450a1e05cc96e839d19da4c4440087df0fd644cc1a4821d1c4944ce083932b14a12916150832907522914882817325ba5674696c5792622465489c4a4586520d2408392dd073a2944676932b0af2486c3f342a1865205fc287910507520d2408395c92b8907760508b9703ba29140508d4100c635741948ce51a5a34d41508c891f6326c41b980832a350a862bc86ed1aaa172c5cb932d05420ea492c828722661abe3359563054b458431a42a18af20ca437691fb1ab219ac7d882a505421abc1bf95bea65b15e419486ed1aaa143c1cb83a9050e3ec43359133a3f63562696c329148a329e0bf8bada20a43fa522c0a125ad1fc62b984c924e1018e93280070fe2018c5dc8d39268a49941948a45298a0ef40bf817724b229f46c895bd041643dc1a48373020e4cb46534a45a4ca44ca031c7f1000e499403194c502e605fc0bb8a451a5a53642999337175a2dac37b9235173d4e16344934ca66f14cc99b8c9d2b82324299bc6f70fb248d4961c3a1184534b629983bd06524964ade820b21ee0d241b981071a5a1fbc42a87191d471bd437b8c909a5b13bc47984cd1ac129169328007171e29141d08c12948b49940038063298a05fc696817702e60ef43f892592b7a082c52d90f70a820dcc64086f7246a347a031c7f1000e49946be8ea3148a4994031853316d6431c42687e90ffe4b0c5d69337173d4b0e194817f220a4b0c5cf4ea38fe249940038d7d1d460e749c253d387362fb29c2c3a118013a8e1ce926500c60ca42998c6f0dee3a8c673923110024e148828173234633629c2c3290692041c8cd8a489d470ca4299817f220a33641a481071d4535f6b0c8cc880c70f2438680628fe3001c0509265179635243f88c4f8742313a3f8d265014236dc9c294c5077a05cc0bf817724b22a3c6cf95bd0a6a133410590f706e632cc3f88d7ca70b4994050937597960e746815337865223cc8d1810702e64c868828348a5870d2408388f298db0ca41a4810718d9) (ReplayFast.packedGroup 6 0x2ebc8818173246a1d746144baf8aa615cc2ba94fd144a0ef486d8745072221343338a67850e20a4b1649d990962154865880f229616b41d481cb22bd1d7e0798ce50ebe246e4d8808306f2546a3cdc17324691d7e03186af0aa61654229813b0af23a9c0ee80a10a961cdc7cf8e2d0ebe47ec5f9475f9c5a47ec8598c2881e7114c07981dd0eab149ca8440f383ba03cc7fe418b92362fe2079c6af08a607740c594d9069a172c2a994fd286e1bc4a8489d909a2061c6af918f02e6218c432943110821fdc0fc80f30a261d543cd817483171abc22981dd03161d7c4d949d987520e4c0b988e293672d3c5a4857509a2431c42587f3222a28223afc6eb2a1a0e745fd857523f61d74603418b8d5e154c22981dd00c604ecaa194fd13b23a9ca78865d21aa113ca86839d17f6062c3af817324c510b621685ee92b70b4c068915c92830ea44a087291186456485386672535250646191fb214d1abe357845303ba02844a087a514ce256c4bc852728e926961bc940e92f3517437883a10f322e6c7538bb30e320c5442588552196203c8c789a50b59256e4a087a508a625e405081dd08a61abc4a087a514ce512405081dd08a61abc4a087a514ce440c1de94d902ee0e444d995bb0536517414386eb0b960e845b387950e321324426930710521c2cb168baf0cd200244ad8bb294cf3394a8a8c3514ce30eca7e8c0f18d62fa2607d4fd187630d460794b527d230da607c865109e436c5134a67986a172c88183bd29b20e445f48287218e213440a88292c5a199c3a086db0e1630cc33485ed186e256e20483150a0606541f549418d5e114c0ee8ce500c604ec4a0859512b6346c4d89233010605dc9bd870f28ba299c1d08799181e2eba68dd45d14ce172c1d08c8d97162d9c5cd84cb0f29256e5338ce529fa30d44ad8c6b936248cc041817726f61c3c6198c0f8cf203324adcc3514ce1bc45f4895b23021d7c83e9563075230dc1c8808323f6384c1a98e0092b7303c60f8393075215a24a0c453027607740bf8393072e25044ad83a114ad256e1d483a112b62e8c53bd18f216221924adc287075205fc3b3c767228125060bf82870a7a0ea43788fe3102f1c643b3c84d109620a486592292296113c2b9856e8d5f25042298ce5102e1bc435787a50ece1e645d88b9b0a4e1c64426884b1052432ca12914b175e0ea438782630726535c1b846af902e1abc4ad944294cf149c2998d1a92b7114c0bf839307520e844ad8a578a4e14cc5c4495b8de20e6c4608b768ecf0e84357c1dd0d5e1d9a4a1d29128da537a3b3c76703ba50e4396845303ba05fc1c983a912862d3c5a6852710625244b11494382fe0e4c1d4839d2a1215a45fc49419286205c39681dd12821f824a1c8170e5a0774a1c894182fe58841c992610daa54c40dc856f2782067a40bc767027607743d287e19f1638a23b3c13b03ba1abe3d2943888a71f842a980a103ba33944a0845329b226c4919808302e605dc9bd870f128615e43578767100a54923b3c86907422f647c28bd28d5f15e462e8c2b18ae50848d144538fc2051405081dd0ece205c0b984530af230ac6af83a907220a1c35748178af20e4c1cb83a9050e54cc43286af07422f645b88ba70b96134440b46af98ba2fd42e586af27d231823b3c9410fc202840ee895b02e6295c0b984538ece154c268845294af2fd461594831465256e8818943a89631924a0c0a103ba409443ec0a118111f860a280a103ba1e947c08bb48f4b05fc1c986eb09b61e24b10873b2609077643e81450276077437885330f4a56943ba8fb10fc229dc64f90db109a1fa487f837f043a0d1c08384ef0d92435a43ec12b068e0dfc43e48a3846a090c1ba958890fb04ac1a38349220a05cc45189432a4602841ba887c91c7149cae0487d9282090c11a887d2b82238c44a4941848608d443e895b2b82250444a487d8a36149c2a0850110fa42fa4adc6f70e320e7442687ff2346256c44a49b38dea1bdc6464943914604ac1a4910502fe0d1c4bc837502560d24882817f2a4602844a186f714ae26cc44a4a57825626461a4898d843a1b3a4a1c943112925e6293854114cd228e095834706fe228a496cc6b19c1228e09583492a46028445188f91129228e09583490142548c44a839d12f122561218235217e153c28047f1846a090c01347e18a66200a3d2c5330eea5694a2895968eeb1bc40bf8393220a0ea41a481070e32213442587e9219613bc3f8914a83bb04ec0a281dd112a3ec44518d31131a264452f8c850af2150486d884d1096215442787ff2196203c3d2914b27a216b42d583a9075e0ec424780cf0a1e1dd40b987e10aba135c22b48a3912a07740a2813b1146150440148a39f62295c51c857921fe0dfc10e9105068e4ccc0ca881324e6432cab18a6090071bc44014895a59a07740a2813b112a228c37886cf043a389244ac895114715049de48958b961bc4ac28579112a1c549508ea7218a213442a844f102a203c2f685ab0cba455a44acb7516c6228c42e41dd828a04ec378806302fe0e4c1cb910528620ea417390f7002e07741dd83e10a7a488c38c845b109621ac865925483bb4b340bf910521ee0e5c14386f103ba54c41ba926083bb05fc2b7853d089e490a09dc14500c6077444a892d1a5a367c919817702e626c404183b70a66)))) (q (q (ReplayFast.packedGroup 6 0x44da44dc0f3000e0ca40bf94c5226d1e1605080f3000e0ca43c247559136051403180f3000e0cbc18e87550b960e845c68b6917562f0c37b84cd1082228e426919686ef03cc003832f0dc605fc93885710ae6113c1d08b6917861bdc1bb489b80c621f6079800706521b5c5a98c470ebe47ec6e240f3814203cc43e853d0a7e2a5a43ec00701e621f444d88a3065e25e4a3e930307422ec45ed85790e3227648d04979800e03cc43e88a30dba1d9c98148a38dc605fcb1094c52605226e43e80f30142511a43ec0f3000e0ca40508c5d16b221f41ce8c05065230cc61a487d800e365c079800706522d6436e887d073a1d9c602487d96b205fca62889a8eab37040034583862602fa1bbc719109a212c41490cb2452160c8a540f381e6001c19783290dba1b8c1bb813b0ece1d5443e83a1114614f42e5891b0af23a9c4bc93e916dd25e62bc86f10f2a1c6426889d91749246e5d484d119ad228e5cd8bb70a4e25e243ec755000e1b741bb86e302761d9c07985cb065e0ca41d08a57191a1e4c2bc8ea71b3d1e4e6a48b988eab001c19486e306ee04ec36e876729fa0cbc079950d014221f4a8b87551d4e31ac3c9487da9fa5434a8a8c3b1d4e31ac61b47e1899a402a3c9cc0f17e51d563c98bf686ef1d541bb80f30b96001c19783290fc11d560038329065e03cc1bb887d2a1a172c18e8f8b0eaa5424268900a8fc31f841d0853d1a3521f65a88b4f0a4e26ca1bbc00706523704371962110fa4c9c36e86d707420e6c46a837690fb001c3719621000e0ca46e093270dba1b5ca908376854b19ac25a910c81e7172c003832f063a1b8c05080f302760a945b88ba7176a1c0c2ba84d110821fd488a8a1a854b0284003831d06520cbc2e580f30dc604ec1d082a48ecf0ef4a6294b72b721d02152cbf518561c0c61c857509a221043fa9115146504ee0bf94c52c4103ce0509025000e0ca443e400781e6001ca2f88a30b9603cc3b3813b0f4a001c672891b136248cca6c8287010605dc9bd86ef0e1e26445ce8bab17862eec2c08679054a1cc24c8c3a1000d246e2e583a1173a2eac5b484d10f2a14bc50948a3800e03cc05094b284ab178412a4767800e03cca2f8767014254723b3c767028a001c07988a32a7e1bc438c8337074235c448d8b9c9147018c00380f328991d9e031813b2c4213240a280f302fe48cc1cb828707260ea42e580070f2a1d9c65548038bc6555209dc00701e65272003c0f31006001c6208bbd02560d1c1ce837f19e9001e09d80f3114653cc40187a501e6228c09d8007185e30842c08ea727d2310a451c80302560d1c1bf813b000e200c09583470de20d2488281770e5a3394451884d0e32146c40bc8170a01228e003880302560d1c1a4821d220a05dc3968ce5102a4b4c2048503102f137445148038276001c37880f31006310469e88171502329c67c8d92902f03ccac78803827603cc4018c110a6e205a4c6c17f0725205e09d944f000d200e401813b01e614dc2958d1c9007205c09d8803000d205e09d80070de2205c4c68344902f26a409d80070de203cc4c881070686205a4d4c13b000e1abc37880f3288a34aa48dc4cd10bb160409b4817902e0dd41ce8c6d198d205e509813917191abe378817f07260e5c1d48287102d001e003813b01e61abca79851b01e604ac282840910ba14ac6ba485d82560d2410e80f329b2530497146af800e04ec07980631a8614ec543400781e6548c05086af188227046e1885d000d1abe2e586af027603cc4d4891b1bb2311c61083bd29b213441c88beb050e28a4700c6f502861c64426884b10521fcc31a93430a2537f62b987449bb304ac6fe491b935204ec07991370b9604ac48d83489a5b42fc4e1c4150a0526a62e5813b01e6018c6238bc3073a33ec87f891b843a10b2357c0f32a46028435787a5185e26a442ec12b112a0d22357c0f300c6311c6cc8bc302fe441487f959e827703cc050813b1889114e37d814310ba08068c98512827703cc050814502560d244e19523112903ce229853d01e61abc229813b040215e437883a1174613446dd4201827603cc357845326060e845ed879b174504ee07986af08a604ec69685791d4e33941d0891b040213445078ba516ca276486d4dbb826e1c626cfc6f118d6474a696c39b0af20e845bb84d1040304dc8a041dd8b9618cc914828705b20e441d4953b04020a2c3dd87b50e9a3fdc113891e827704ec2e580f30d5e114c0ee8d2d0742367c5d484d119ae4a644714d9f8dd6154c88183bd29b21e6c0bb8391141e2d9414395bb0f2a436c14d84c9109a4c1c414870b0c6a2e8433493e9174934b62e583a11a365364a1b4d1b99c613443ca839b16c1338e1cd8b768ebf19ac0e640f381e60774050951681e703cc357845303ba1d7c6194137909a212c3ff90cb026e1572619cc270dea1c646138553109a212c3ff87f323464a64a824baf909a212c42a87e90fe6203c8f5479b8dea1e6a3afc75f01e61abc22981dd175e15e47538ce5123615e43788c3317e631ae4ec8718986715e49f48c0f985228c42688ce2975f03cc357845303ba2ebc919817329b2238c6164baf81e61abc22981dd2a1a2ebc5f38bf70f371e6c8814baf83ba114ca86875f01e61abc5d7879327d2303a3c9cc2d146a403c2688792981f077422986af01e6) (q (ReplayFast.packedGroup 6 0x1c0bf961f24c20784ae84871897a48b23d2c3cd02ee0e4a3cdc20f01e63a1a0fcc4bf03f2163405f809126fd19161e5868b0e8117a62c6874489cb1fbc81841f9a4ee1cfa05bc0072a4602dc0fc84e503d253141de83eb02ee0e4416e829b002e175607987a10b1a160a272c7052049083e1e5839105d21d120fcc0a1000e3394a9184e5016e083c81283a103f20e6c46a41f9800e3d24373956d2a46339405095dd00321b942e381770ece0f2c1d087850baa0fec3ba85e91c7a07e43224785899a495a322c39b16c22dfc5bb8bd10cd220ac41c9288841f02dc0509442816f02840038ce52a4602dc107879b0f0a13960f494c5077a52dc1f5817707221d042c6808305ba191414d8017004a082ca9380f309ca119c04887670e5212023cdc6d10e0a1c2c8fd8c5d16ba315c3168c608f0b02dc1078c090142001c67295230dce3d24aee817302ee00643b386e50796171c3c28b59169a233c5ad84cd07f61dd45ab866926821e6c9c04785800e1b9ca918ce50142577400c876707961b947a4951f0f0a53c23cdc409089e04ea3c2c177000e1b9c050952307f61dd41ce8c050c5a300a3bac00702ee03cc2f194df012e13cc2c6926f26ee068c027813a89e71cfc2e0869724dd083e003820f080b07a41de837f07d1083e37691fb041e1c143858631080a278c47c89e90c5a275a202c4f302ee05cc3858705000e1bb48fd9523080a2e5c5ec8bdd17a6172c334934127021024227813b07960e4414382e92c5a1d14488882e8c6313342688d26880b1c2c38286ed23f61012279c70b0e0a001c37691fb2a4644141c99431072e0d241e583cd0e76005c143810701e617040cd8405172e2f6426684f2880b0e743188d14841f001c37680a119ca548caee8019057e56ac00386ed2a46339405095dd00321d9c1e594d90e8e1b940bb817323f603cc1fd94df041e0d2408381950b8215cc2c69377027610142048775172e2dc45d38871143510166ac8cc115363634266939487f70fec202813a8eeb1b942f1839d0c6334443168d0a857f000415f40b78142001c6729523016e30e437387052bba00643ba9438816f02840038ce52a461bb431895dd016e00643bac3bd0ecf52e43a040b781421bb431888e9016d18c6382870b1b5624045da8da50c5b19a40e640b7800e548c67280a10dda02dc00c92db057f1bb437281770142548c00392ff057e03cc3768127032a17042c6937723e604ea00cc1770db6139400c83fb080604ec1bbc3cb29860e4209dc0f308fe065c04885c10b1a02fa079c4c1097202fa05bc6ed2bba1c1496d40a1800e548c0bf8589072650c49f583cb002e446cb0580be80c71b8cb0a400780c6001c93280b7014237c46db4063800e499405b8bb901e6001c93280b717724d149328007016e018c5dc839d1bb233c2031c00724ca02dc5dc806301e70ca49a24063800e02dc9328bb9268a001c05b92651a7203cc6c880a11b6e018c6dc86f117720e746788cf914f903ce9328007014202dc6db80631b7234e45dc8377268902de00380a124ca02dc6e880f30a4e35e2079d265000e02dc5e380f3000e499405b813b178e0ca46ec92f0827749940508007016e37440318dd31a8a2f1c09d92650142001c05b8dd100c6374c6a28bc701e60dde19487748277366cad280f38742312a05bd265016e0ddc19486dd063a1b8c079800702761d9c29e87d9124a21f437889e70e321344426884b0ffe20a442090cb217218c431689c886ef1e149328377016e1e9407980070f36149c43e479b8fb221f437a879b0aea13446dd892490fb4b0c5cf4785816e37641bb45698dda4414982834909924d2a1bbc06319ca02dc079800724ca0ddc2b48fb11362020c49289e7246605dc9bd870f02e61f643c288e307422e7a3c2cc132afe31222b4c00724ca0ddc0798063132215a449289e70fb21e143788c131846132c6dd47858de20e8438c8b8f173e132c09b456980c60ddc2ca9265000e03cc4c880a112f2152c39b856913ce3e7c3c2913910ca213c43e90db2b4a296a3c2c3a906a6496404190168ad31bdc6bf8d4b1b422a442ba84d1175e43221bbd265000e03cc4c8806302fe0e4c1d48377124a1bc42b483a111822e7a2b4cc130ad2308a1bbc17f175a02de0039265016e001c932940d0f0a0dda44ac12b2b590dde1bb80f3000e499444a940d113658041ce8b8f2b4a2f3244ad265000e2254a0647858f4a03cc003926502560d2488281730f09264629b85271a3d25e66408c9d2b4a32d244dccc91a0a5694673489586ee03cc00392652bfe22542938b8f0eea2f3244ac00724ca57fc1ce852719921dd4682437786ee499400380b690fb327486d8a7486ef499400395f7000e4994a0d952306ee018c0798007014249940958349220a05cc43e88e31332225243ec12b069226b444a4785ac02238caff4377800e4994afb806309b64e6c0039265283503ce932800701422f2c0798c4e828b585428140f3800e02849328329028a04ac1a38bcb073a0dfc6814007800e0ca4079837728be31023aac3bd298a1d040bb938486ef03cc3c2837710fa0e842a18a1286ef21f444d87850eaa03cc003832f06ee0e844768b6917562f0c0a393e9177d051e2e587951d4e15540a3437790fa226c1bb878490fb21f444dc007065203cc44d86dd0ece) (ReplayFast.packedGroup 6 0x7e246ac6ed23f512ce9ed8c1682eb1d7c60e40b782ea02dc2598d9d24820e6c1ce95d516a11f263c2879529b22d8a259c08502ea02dc25995ed11ce0e84aea8bfc89672fe46668b7504460d3a0bac0b7010a05fc0508393075205d4173c961096505d60ba8139073649ea0bad5ed0273230ca1b40b7810a02dc0ba82e702711dd63f8834488e733bc6748ceb0cd645648a083a9109a299c1c841398eea11cc3e4877508e623545ef8bb31bde2dbc50c95af027123561ce877488e711cc1ce928f17b511ce1ce95d508e62eda3cdcb670f362dca3bac7751a2e513c68747758eea4a3c68947758eea2e1c5bc879b8de218b23bac75f2baa33ba173c2e702ea1dd43cd47c9873a2f5a3bad4d9073a1dd45b6479b85ce53640ba8c730eeb1bdc3b5d23f0e290b9ea6c817505ce1abcaea8b668d5f1bdc318c41125c10b9ea6c82e702e918b6266940485cf0e7417394cf28090b9e26684cb19a905d6966817505cd15a633592c722810b9e1738b9516ea2e64239c66b11860f5ca5142e7873a333c3af8cd282eb1bb4a6c817505cd0fee268911285cf536400395230e262e2c5b186f7218e283442587f316c623743d287851712050c28985730f3507363d3819e82eb073431681750e160e7466541cd873a333a0bac0072a463394aee80190ece0f2c37287a5039a199c39f858d26ee25541fd813b0eea1024aa092e0816f02140bf8393072e0b9c00388c10b1649c436d80b70e3621343f48568816f4b3405086af2b31021605b8473010902d623c85c0810b0cbc19486dd0dae0c743718007010a07a439580b5261205d42dc9447000e07a42e588d51202515431887c70f921f9c40284ef020e068c0ce847902e64c6c3d045b982fe57e42b84175800e26cca6294b70ae605cca2a863111f102d660d8c5d18562fd42e589c0810b0ca4aa34029865e0ca419a86e3000e061c0bf92710ae2162c03f845f02aa558405a94d3070e574401480970b6e16e477990611eee3ea4042876b02e926a61c595d0919f002c09a94d088e7001c19a88cf08e60ca4afa4473800e0cd423988cf83d2233c1c5961c88e71b5c00391fb065e0ca418e89ad13ae11ccaea85cb13920e845cd8b6711ce2ecc5db84cb135111ce8b986dd0dc605fc938857108e6067c2db871e93af001c1978329063a1b8c4d995d50b9638ac5cd89c116cd27262e58c1f17d22706265870322c64daa4d9c58924e126b6194954493532f443358865278526663348eaa922320548f643e588220f92473d5d516f1081e77c8ffa816f02dc0038207122207a419288e7097e17044c8859f095a001c25f8f66932305dca9848e792220c9400381e911ce35545ec8d891bca36ac2c083a118ba3ec454b89791979239e48888d5133218c447393931a4d239e37d899111ce19ac5ee83a118c126462c086fb000e07a47d8899111ce19ac54d8979198126466ac8a63191219ac0a1899093330c945da8daf0cd63e041928d351ace132c00381e91f6229e46518143132215cc2a685be93231bec100873091ab363c46a8d5c92f3132c3818143272a144c0b987f5033a1fa49a54911a5d2244432e929f2a8d226e32e800702fe226c00b943092234b7c48892db25da19ac49686fb11cd244696b800702fe0e4c1cb828705ce23042c581e124e221ac0ce84c9089e041c914882b0fd6104427849018df61bf464c489b82fe20fc1c983972236161c2c592bc8ffb1bf42c084d102860804ab146c58cd61bec2c0873113ba218c74786ad09db20a448142c1878a0f1c4604207800e3d248b98ce5040e1b14a0b88cf02e6460416089011136133420884ed0fda1f9c40c87fd0aba15cc2c087a11b0e2e8c25785f5099a13b43f680d305521ac244dcd23190a226c52f49019aae362c65f8a99099a10449ca81430ae61e8423a8f8c8583081c3628f49058123a62cf84b90b89233e00381e92b365742209c57301e61e82160c2c12baa104c37787071a9e239c5c488e91a49104ea0b85530dce57740b984131a4a321c530889b8b021d3e2689394858357546ad88cf0e0e0b043a78c1c8d8b081c44d8f49259a240437787072b0e24445eb8b8117462f3c20885810ce24ad43624911899a2444208817309da0e4c1ce87e70752442499d4901a59a13342a986e72bba05ccac3891112022e8a488c4cd082213b41ce87e72b263372480c58111f31044806855c9137081caea8f49218a226c3778707119e19ac4738b8911d318b469048e78b020d74398817310c6299c1cb48cf973218b46a8489b8aa61b9caee81732b32104e335835d039a2e221aec6fb0b0213441ae8730840f3d24103832526be1bbc38384131ac636b46988da91b46104421585c90ce24ad440f860a8827104c44d88d51ac9226e44d875f11aa2e6a44dcbb70c5a325a209c413171521f6055859e8e9f0e0439044139a6618b48608d2e864b05fc1c983b907762302103cf49113621f41a6949907520f141e388c1119e56542e5839d11ce23ac5db8b9b176619ac37d84cb0e66218c3f48829108213b4277962d0736104c20780eb040e0c943a748d589964e4a43ed17310fa3d24467959522e621f444d8f49119e576c1ce8d951421233e6778ceb19d21d7c5bc489ba2e6226ca4c83c5078e5614460d523000e05fca18911b002e02fc22d858710d5226eac2887d99ca))) (q (ReplayFast.packedGroup 6 0x1bac27c84fd0432004c000813b2a1a172c38983872a461c5442688290ece06540cc820f0e7616d41c8847f0fc30a1c3f0476784ca0e4a09dc767079604ea474c17f0ae1004e10c80132a8d0216474808491f3001c0bf8789072650c41cb911b1322161c46dc017257915560f0819524c1004e2aa801300521bac003917311b61b8c19983350a0213fc4dd841525ee11d487a85bd0b8a26440ca88e78ae2167a46dc55526de236a46ec4750b89236e003802922e61554375801302aa02140bf81770b3e12e42e28195035d21c65ef866917a921be0078011083a025c14d81a3017a461cab74827863609ea40bc2dd04f51f8622786388f3702a405383d28f270b84175827a8e8f1b8c99396250ae118b6a918942839b13f40ca81990b8245ac23f4155800e4984a9881e10399004e2aa800700521bac395815509b21b8c28084ff1376105423a8013032a171226cc0072a461e941c88389052a0ba43a086db09fe26ec20a94f4871318b42ea4085810a06542df4155800e00a4375872b0aaa08641e483cd0e8e1b8c1998335071213fc4dd825102aa4bdc23a85bd104e1d541c3902309b241ac317905c8eab1b7438f40638002018a3a3c3cd0796001ca9180010bab03cc2de85c50b1a49ba262c3f5086912f625e84c5259d155610c8029000e1514aa344f387f658b4227828728de11fa26ccbd918ba32f46c4942f152d0fee2e586328337051437189b30dba1bac1e583cd0716446c0cd931f033e02fc2c687a68337461c2db819b07f61cfa0a2c6e329a205120cdc4fd033611fa1fdc4a7210d0a861c880830726028409484fd033211fc23380250536094416e827c84cb1e94a91800729b20f2c07983fb04ca079c2db831b09ae136414282a103b513662db91df21ce140c00786db09e6099a26bc283008609f21fdc0072a461bac3d283cb01e613e427e813b0e7617040f3819522ea0c6c882828485431c2c279426587961e940d1820f01221634967420f8f4a083c07985c08277001ca9187a501e6028498286e5032a04ec2e084a526ed086605b8028826f0ca40958349220a05dc1a38ce5102d02de194812b06923394a918747000208d469687f0810b141423a85bc805300a4a8c80b7010a04dc10c93ef28fa1daa10cc085016e04dc9f78029298a05cc0bf81f90dba52dc2b9945d099a1574400884f0e3507e600381e9077a0faca62817707220b7414d8017265e175209bc0b7005202141948325026e07e4a3e841105424b8a0fcd47d190a34c452f8d57218e212c3f981751a450776a64839082eb16041fd40b7816e1b5c8fd8007005202dc36b872b065e0ca436e831d0dc6172c0f480850b7207740ba81f90f26104c37887e083f307a4aea840483bb172c1de83eb0e820bc4333871b109a214c06986ad04ca21040ee8d3309a234920eec4cd0996359205bc5cb000e00a40f48085016e0c9410c81f90eaa1e6c3c986f1288a1bc42e58b8b11b6237c5a68b630f2a135c26c8719062a213442583eb102a20a486587cd075207742aa87348f37001c672832503f21e6caea903703d20c544a083ea8eab001c0f487548f371e14378932f03d20e8448495d1062a05dc1f5871907520ee442590cb0e6a15cc43887a08f0b0e8460e4755876e457a0fcc007265e07a41de81f907220fac36883050eaa18b600b829a843300a405b8325000e07a404282192a3205d431695d5082518b6192951902ea37bc316875f07422fca316c3a117ed10161d08c37080a30ea0bac5cb02ea2e2c5ca88db169a2d8c0a3879289db0edc9be4175874205d460c4219800e00a499781e9010a1e941de839107d60a1c04182dd05361c6c10c820b109a20a4b1686670e8a16341899526816f001c01481e9031602da0fcc007265e07a43d283bd07220fac18286b705361e8400b912a83170dfc93940b7816e00a47d8800703d202140fc818b026e104c3cd84cd0dee5012209cbb3080a2eda0c5c1f91f62001c0f4818b026e57546508ca5080b230c2b483a90f81062e0fc86f7026e18b437b8fb10b96062c38a86cf196615a4426866b09d9062e37b8007265e07a44da8db121fe1c6488294ef109605dc1d483b92196062a0fccfb10b96001c0fc8b8b172a2d8c50690c710a6034c2028b991d4e19ac2b986ab095e1e82202c3bd0f0a2e241c882871c0107e67d8813710de321c3af8c8a8317104c39a4137880a001a05bcca7005302dc19495f5026e02dc1978329063a02140fc80290736172c1ce8b51169213340c54029816e0214371800713661c4c01447c982863dda0fcc137016e0cbc194831d0dc60214389800703f226cc014422d980e3a9c60541f991ba08b426683a10b962f8c0c5c6f7201504de4d680b7816e04dc46a95f4826f07e405b80850f92062c473800711aa226caf884bf286e1bc438c865d099a213409b87e90ae6014c02f95a091cf0e740c5c0b70f92226c4738085016e07e446a94370de21c641d0818b10991f2605b88d52a8912ce17083d283f302dc04288d5096657d447c88d50f4a0284a9185cb0f9224041ce8d1b03f2001a480c5cb073a32345a847c991f202843e488dda4ce2d2a3e4c7a50142548c00383a103f354840fc44b3816e235425980a1016e021446a85cb11ba2e2c3e48b4c91f31c341e4949691bb02dc46a84e883f347ec32e86d10c8a) (q (ReplayFast.packedGroup 6 0x1b6c36e850109fe155446e41558a361c7a042c0850032004c0cd8450810b02dc00982190a36001c8b9822d010a1b8c1998335137613fc20a847521ea16f44c8859e810b146c0039173045a1b9c0aa8177010a15540d7422d89b623a423784fe8433006400984e90742147ca8341478a3e14e451240b7803202dcaa34139872650c446d8396816f004c28d8f548033004c05b80190a36051c0a28007027212e419486ed22e6587c0aa85bf035b05dc2cf41478652001c2aa8347070605160a385390289066e29c851f141d051e693852d14c50066009851b00321c1489d4019816e006400941458a3e29ba09cc0070b8a0ca400381e10aaa49841a4817f027202f42cf85bc82730f4c050d25324b1006600c8063972e2e9c2918a1a803302dc00980290dda0ca400c80a10e0a0afcaee4029a5aa24b4291839d14a100660508ce52a46001c36d80192bb9004e003801303d213b40038029002607a4375872b028a47ec09c82190336018c0a3945d28fa1c5442587f328b20e845b68ba302ea285a0a3c5cb035a1bc486b822308260d8c2e5879509a22e944708146835b51241d0891a833747ec003950d00c61c5442587f3033654345f8945d18be28bc0ba8c26833707a40cd841316be2d6c16a8b4e83375434970871510aa1e4442587f303d210140cd875f185228c40ba8bf2833730b45fb8a3509a2050c28985150ae610fc3d383ef02d9018e003800100c61b74116414589b616e209cc029002604e400381e909da001c0a285450dd647ec00081ad0dba0a84116944703365152116c007265e07a4a6283bd296e1d040bb83eb0b1a083e1718582835b001c0a2854500020c9403194470a8a51542a286eb23f6066e1d08ba717c22f745b887fd143504e6014801304321bac00391fb028a151409c8c5d16ba30ac630832f29b20c9463286c51871051600386eb0e5607a42e285bf08ea11e44c884ff033e1b8c26d8085077a136209cc6eb23f6001c2a28c5d125e30ac5198bf50b961c0c0a18139063a1b741508c3909a221043fa851302ea15cca5b8c64827331844978b5d18ba001c1928c3900c61b146324063a65e07a41de87a5041e0fac1c8858d062646e2009c2190052004c38981390dc60ccc19781450a0213fc094838704a2066c7f9822300c60e6c46c419b843204e419980290dc60514280812904a2004c389832f070e13fc7f9806300fa01e44699023054e3bca0a2c0290dd647ec009802902720cbc0a2800105424c0c1cd825f288105160cd80290272004c10c832f13a6212c865884d00021cdc18e814509fa0a840d6950d0b962104116847309a230a4616957317cd11ce61b8c3b2ae62fa2150c6e3137605fc3a3419b8052001c09c86dd002608641508001033605143a1874109fa16d43338e39105213cc98142a1800e1b8c4d9832f0e6e1b74000950d0336051438a87430e8213f442685b50cce20a427981ad835a5172132cc73149a050c66e425f8b960e8468d413980524fa409c413b887e05b209cc013043200a409d825f04ca0a84afa93f70e36213440a9369081213fc36d9497075204e21b1cb6516de0b562c08ea6839300040e4425f8276004c10c802904ca0a84afa8e8b109a20549b4840904be13fa150c8850391099609d80130e2608640e6c38720d10726a9180070f4a13641e585d4827700a40098219039204ecafa94d911f20e6c2e584730e3610b4425822321962e1c5c1826516ed04ee10c95f50392004c01488f9027608642e581cd0e3610b4426884b0446205486593690812140c264879519ae2dbc5b38b6504cb1604a5a41cd802600a4000871304320e1c09d871b109a205441493690812140c36d81cc839304ec014801304320724afa94d91d16213440a93690812140c12fc6db292e0ea4a19422d97fa08b45fd85811815072610c95f5002600a410c813b04be543438a884d102a4da4204850309ba23e4375815502ee099404b886f03460e448c383d3039211fa132c6eb02aa05dc26e86df000e543438a884d102a4da42049333043a172c41480010e260e1ca9190bf04ca0e44a958287052a18e4079844f08fe024401f882684cb1e6c1e982eb017a549a12fc0290276004c10c950d0e2a213440a93690812140c36d882900021c4c1c381cd84ca0e443a082870cce58b209dc2192bea172c12f8013005204ec216821d04460004a6c84f902521bac3168149039a41c48bc887084bf004c014813b29b223e427c812904321bac745884b2196097c0008c5b186a309c62f862d0b0245dc629425f802600a410c813b29b23a2c426881526660874a6c84f902521bac000862d02920734838902f2c4e318a0e6c00729b223e427c81292a461bac1508177039a130425c80f321ca0f1412f827f23720e42150c39306c64c1209dc219027657d20d6c713070e316c5f88c27145e30145ac950d0e2a13440a182f310963dc42a387f325c904ee0098713043200a4003838711f204a4a9185cb027606b40bb81cd0982439400080f3085a08743c983910106205a0d6c6eb02a904ee00380290e6e004c3898219070e13f427c95230dd61d9c000813b0dde3dec38a884d102a20a49999247044606b40ca820f0b1a1cec2da82a0835b015c3d28393072e446c7d583cb0e724af418d81ad01e641c4243902d05aa41923b3c0070052) (ReplayFast.packedGroup 6 0x2fc41cd820e856b0ae41cf83a5074631cc5b68bf1077a1bb492c83eb056a1caa4ecc19d020e1d6c277420f98e6083c881455b8dea48c2284c50918e625344ec851b0a8a321464a84cb0ab61fd415c85c10ae645248608cb693b3253415c85c493770ef41f5830d298925364dd8705129a27644a7c7050e7e0bbc6f4494d937625344a780f30b1e0f346f449d98b6a1c7a4ddca3d192a12fc65d84c1097212bc15c894f129a32f4864885301a61ac417889bb12020faa4ddccbd19763254864885301a614b463989bb217a0cdc5b683870cca1cac37589d78a9a385a4e9c6ab258a43224e4c70b0d321d024e0cebd0fa526ee65d8bf10dda42f48688b6c8ab70ae43f487ff0b8215cc2c48c9f00a6156c2048411089e45ec65749918b1e17023edc0e323150ae63ed8cbd057231cc284c50922e51f6e15c8c730e2626441c386ed0fb5264615c8c7307360e745f88b6d12ab08f487b42b9857252dc15c894f129a16344c8895518e607ac49749559322255465e8c950b6e0e745b68a3d0a5e26d670b90d09323255465e8c950b12327c268858d0ae6253c4a6899118e626d4426839f0ffe0e7456f8b6d24de15740b983cb051a0e524dacc95135b1bd491d49918b1216342c782b9129e25344c849558b1216dc2c6858f0572253c4a6872312aa31cc4c8c1eb03d20f8405f89618e820ba41bb8395020606124aac58d129e25341cf8adf24de0e6c97f8bf0928707ac48042b9857231cc36887db8e5614261ce866516d90ae61de8c950e0a32f451e852f0e1632dc36e82b90ae6162464f84d126e221343ff92090ab90ae60f48adf03c607ac38586d10dba1b6c4a7894d0e8a250439587db0a1215ac1d283a316da2fc43c382b9030a03dc1a449418d1249d2497c9010e821d0c1f4892d87ce246e17192f492030f0c1e080be841f1b744a7894d1202246c2c6858f077a1d04107919092372fc41d18ade921307ac1f549018dba52da47cc5890b8123de8d686b891c314dc29e8d3c91bb023c77d48db815202ac35048d9817202ec35048cf80f201fc24148c180f601fc2b848a1911a3afa1b5c36b04d60dc220fc65b083e552220cc5db083217e244dc16302ae395230cc6190dc922560f481a28247534c0918026910b068c0cf80f7257d21f60278134884f009c0bd94e6880b109c20248718d0a192a437ce5b1cd23c64722482d88361212413c67f0c95205e03d807d072d1ff681d904b0e5e413a3d3c8f7203a3b9c1558fea87ef01fc1fb4793838e0e4a228d0f30c4505f60be84508efb16742b7476785ba0b8c325475f8752433a1fbc3f7004d1cee39d8f1f1c9605747894747861e0b2a39dc7391cba058c7a9473982ae05647374737814e21f2352c2ef0d4905e60bc856c8247048c0bd94ea8d8b14f4a6d410186da0404372467d80a633b2322d09f1ec242aa316c5fb0dc2176c2ee83490bab0484013432d86560cb40134531978214c45cb45b99cc214347594085803202122c1c5310a4a303228fc4d10b024522279d0bf004e048c28044ed81361202274ca270b02289226cc67d14e6160453444878a62562a239ca7b0aea29c207cc0f901f61b920fac0ab017607d2198c33106d11166047819e88a3138c2b644058de636121c4c717232e54da192c8a127a10866374927c83f30ee48fb413982ee0e5205bc08f061a0b1a042c21919a100660428521010a14ec52140178026146c00c8016805319ac8864019800e07a42df89910b8a12e426084bf0032001c99781e9077a07e41f586dd0dc246d43a082e30d3e20b431240198b3e05fc192819f0dae1df200bc0130a36001c00c832f2a4602dc014865d097e17142de81e703c207240cb9431002e43b2014c0130a36006409c80290712101422884730742121a228c01308a21bc4197851b02560d24282821d0827102497143898026146c00c8029027210141c4841305411016009851b003210149b795468827104c1d0852b1851104e1d0875f08251016014801907130cbc44a42d587522122014c013003200a4afa8013003200a428d813905aa06bc1c48521074230b43af8c2887130e242e5875f183a34a411192ca85ab004c00c80292a8e146c9b740298a3604e401482d5035d02de197800702fe02dc88d839728620e4c25c801728290e2669283638a5e298205bc17f072e50c405b8295118100a628d913d00c6146c89e8028843333842918a5082730cbca91800729120f249c487a505d20e2200cc0130a36001c00c865d097e47ec2e285bd0dae078444d813924c2065c0e4c481230a11648784139800e47ec36b889b03c2079c36884bf0cba19142c69087027204de0cb84808033004c28d801903920d8c09b821922161014243c52b17451016378851b0b96101438b92e11096102427f84c90f8e14ac18f8b648433004c28d801903920d8c09b821888e714ac61344518a56362a209c52b185910165a58b5b16920eaca9e43ef8a86288a1b1c363003206bc00943638032004c0e482d5833614dc2a18a650ebe29820e4c1c9057f0864150c52b0a86283a10cc52b0a86086212fc01b119d08b61cd8c0c84330e8451241c98a360ca40e48154835f14dc2958b88833714dc2958d2282ab14dc295854314a902162958cc2803300640429546816f001ca9881e10b85021605b80130a36001c8b9808502aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f463e887f706b230ce3668514983f16f407185be981f151438f4c098d4247a435147af93ce1ac23b8c7af0ee12fa617786a092db25b40b4815d1eed2f7e5ef816902ba3db25efce5502be3a325eec021025d2f6e7a08bd788863cea5eac5b5038a140426f814e979f154c0c24b8b838a054a44dcb8b1136390a5dec07500e63b5a036c1fd053e01b2594cb2913fe075c5774bb9945228942be8a34976b06dc0ce4135808204d25bcc15302a2029c00690e4965f15f4503ca0703ae074c4fc4a07948607445734499893233ec52981d115ed126624c8b31039e2a1a24cc1d703a6281a247c499091e16aa58cc65516f129de02b805906b5291632f82c492b7118c2b847318b1215b233ac6750afe1cc245ac7e90ed922ce0fc925923720f9a457c2f10d61228e0288250904f149c53b47bf8996148494084ee8d9704ac8a3449b8936284c2998a0c8937150429d8b8c891b195c8b942d58ce22f7213ec6ab26a217b2063caeb018e123413e82d5165e1b2c24d8b2c8d970e1418a957b281e0a14354c1b90d3b036c0f7449b870a2ca4338849b05e20c1c55586610cae2c9c59587bf0d39126e1c283e707da0ea4742886709362c9c39082850db2477c2fe42afa19e0abca5142d584fa2ca457580c7091a1aa45968671116622bc16a8379219e22d49f98ad907620ebc60f42d58d520b5459646a98cbe196c3298aab164e2cac45a87bf114509f6063848d15d6430459786cb0cbe0c5432d865315562c9c59588b504fa098c56c90f70d522b0a365caeb018e123436547bf902a2f5c99946cb8d960dfc56183a10cca2aaa365cb2d21822cbc16ac6f1232e212c86586cb15560c1c32c83e705aa2caa365c3a1179d1236575821d0f7e2c9c2468b2921822cbc37890d70b96195c595448d8e5a209c596865f155622d42468b2f0d962f5245ac37f17a9209e2e486f90ce2247c5e088150752435c41b8b2f0d5a0e1441347bf8cc62ee2365d0c1062a062ca078653037243ec0f786a501c61afa246c91f1032214c8cb43b3836612341d946839d5e1a0c3244677891a06cc4ad4611903a219a24dc6710b92206440e82f581a617b448a843b0d55031e5758bb510a6212c40e80d32196031c860838516521be433b8b270b921b2c24d8b2d0ce20bd4742449ba1822ca418a849b0d76094c333861108562c32365cbb5109a19dc59390c11652205410e891e8cef0e1439086dd0db2455436585fa818f2cbc0638b2715d62ed442590cb0de219dc39983a9109a20a43df8bda8d971b2c56147bf8b8e1b842ec83912abe2caa365c241287519de333929b165a2ef43358b2b0bb217ea063caeb165e1bc45da884b2196214c0698bdf165a2fa455583a115860dfc063873305eb1ab4157c3a9104d06c6232856a818f2cbc3788bdf165a2aac1d08ac30d960dfc5da884b0f9a432c42980d3109a1ffc3df88151166199c33586750cee19c45958b290bbe48843258287277643dc14c804d043a17bc36485cf116a1cd452283b715b20d5c1ac81b1107a0bd435880c7055d29161bf9040916b113c45a800107521cbc287817301ee158c013846516311b2e365831d14892fa65758bdf165a2cbc5da884b2196214c069884d102a0c1c6048c0f17d1307e42590cb10a6034c35593d1182727643564c0f8cd6208a604c29d0de22bac45988af043a17bc99985c716560a4c3db89b10cce2b6435593d10e662fd635681b3075e27625f4c0f116552f861bf895497bf0c5459786f1176a212c865884d10521b0435d86670e660ea45ef8aab07422b0c1bf83e697bf2ebc07181ef036a0e5414382932c5a2caa5edc5fb177b09045dcc24517aa2aaa5dacbb915562ef45da83850e421b7436c90ff0bf62b0c59382231fe92f5e1118bcfa1ee2b0a5decbb9177a2ca45eb8b2d179e4fcc5974bcf862a08745558bcf17b52f5e5de8b29043a2ee45558671232e2cbc1c28bd7164e2f7648f8bc1102a0ea441b935297b72c9c5ebc24517ab0e845614bd1872a0fac0da87da977b43045da4bb9860e2ef45938bb9043a2ed45e7c8b5000243041c28b2907ce0fb41d481b917822cb436086bb05de1f6a5e0ce85177f460c48f4bb9860e2ee25dec30704822ee61628bb3176b465c5974bb3a1820e1482b90bb04f92ec61b9914693b30344246915c9047172c40c882313b217ba3afc66b0ebe0fac17894a2975f0c3c1f54bada3fa18ca5d4c05107ed1d5e37e875722712e9e1c986d7072a01f439586570cca447a5cdc297051a001a5cbc1b500f6038c8b645a78c8e169a5c5c16302ba3c2a5bcc5d90c952dce340864a96df177c3db4b5d8df61d5c8c74b4b82fe39fa54cc6dd0db648e2073c0e709aa144a12bc2570c1929f67bc8fc51d3929ce0868f0c94cf19742d145118996144252bc43f21112866338906e93d314cc3ce49e7a58a1c5a4f1c15902ae39ca4eec31d0f8d215e18f885706b52766b16821d050e0b124a6c65f061e1aea413c2f107cd20063db829327f51ede32c925e86df07ec3db836e8ab7194c413450981364872186c6611c0d0ae632b935c856b0c3417e80be841f0ae44a688f9193e142465e8a3d056a2b7c2e085c50ae6146c64a86f509a2083c6429231100215740b989d8841f0ae44a688f9193e0ad456f85c1192a13442e2851b0ae6142465e855b100215740b9819d0256) (ReplayFast.packedGroup 6 0x35c0e4506b8b92182a47bc2ad095a23da830c65d1246249c25f905d9a6a1712827cb59074a001c564424d8cc60c1c1265041a04a42ec1c84fc98846012c2404f599eb2377c33c8de29eb319ac3388dda9bcb37846f386691bc936be6d78e909d973f247be815d1d411ea62509216818b07ec15580c5006a1ea2694c5d10cf21832488cd290a7629c2308c5c922ee184448a464f8cd624449b442e98c9e192417486a29adf35bc355427d8ce209f269acd350d81121e243958d14b214b468e453189fa3d62040c0810a623b2a81bc14306b540b60bf9430a04b0bac1335023837e0f4a80fc381068a1b74391501d843a4fc280bc91b296d17fe32a85fe93cf279c355500f9d161b7c4ad500da3ae479a804c31307d93fee0e3873d033e12b40bf859e9c7705740af8e3a823b057408e4ff7821a04545724ff58e16163434b873e92370fa41f3891b0e813da61d2839f16f53d66027939f0845020604085311eb20aac7b44ff3880210c27f8c00f004204c27f6c0a922cd3fae01080251b36108a7f1c12702420952580cb011fc6043c08b8a2c9fc729740868c149f8b19acb164fc38d021d827dfc70b0e851de63bc86a507213ef632c91729f630e0c11c4fab81ee06127d4c0f7036a06127c5c40108693e161bf93ba9f0333ec1cd8c469eef15e4980855c9acf359c6104f6d8cae4f3a7b3c6d121a1179e2f38e8a9ecb196414982c89ec320543e5936d0bdd092609382489eb7049c9534f538d021d026a4c3031a913cae33f8b6e9e4f197c18786c09e3f1a148fa4f19883a140a785c71b02d61e4442a4f09820e4aa277dc23d1c493be633282ca849309249534eef804600440974ee59dca043c08a8aca9dcb2c140868c1880c301fc03082ed27710a8e1518eef1dca0a7c7754b43968604346304ef38382580a755c30f07cd09f62e4827c92db12a4755416192da0582773c6690d553b5e1978eae90bb134442e450786b2141c89c4ecd88123b2622785089d5f49c447487932a053aae0e3859c9d4f1964149864e9d1f0ae420a80270bce0a647454e8d825a268c9534e8b88c6481a743c249025a0d22741c6570cca001a73bc0d9013939d60da93bb01ee51e2276c66509d939be33182410c1139a617792f8854f04cc43742a38546407c1538ff085470aac1518fec8d6b0b8c35a831a9cb7052435184a70c9d39562868f3e9c97195c91045ff8bb217fa722c0011919390e32c82ca9c6f039471b4e3d86a60962233c56d08cd186607f83928c2b185430e86e48c27184c30c4e3785c6462a244c01121c9115e24483f108ad38d620090dc9b0f197c1858d86996b076c14241619f8639a40b08f4c82d3431c65a416782c2059c0b48f088a6314c4153829f1d9914c676482a31eb5126e24d85309c672b3c5324e2d9c5a38cc5528115153d38ce086810f169938b650689ef022e282230dc61b25e538ae7df8e929c5316349054dc19b820b2270ec1810a1d385e1cb81bf07212c064ff8b01022a2b1a567d07527c62b3a709c21d01e1166e2cd877d017d381e26584529c031e4c2ce4df1888610ec7544def825653426ecc07f00fa479a6e9c4cb0a4213ba6e2c6611b8937461ba91469b8b106c46746518cc638722add31900fa205ca718007077a1b842ad86509b83002c00e8dc09b8703440364dc1861609423bec0b1015a01fc03d877c9b770a9c1518f269b730c2c35d4db78dba1b8430f4daf9f7a05747b74da982b23caa057c0af015a01f403d8da907a60e526cecd9d1b5e38cc14f8e369b5f0a8c1538e768d371b7434d4dab8146002c8724da9865e205a328c0b1015e01fc03e86509b471c3c13186250dc20da26cfc07d00f64a1a6cece351cea0aac7414ce58e16177c6724d9b8cc24a0a2f9c4c90d9217cc2814d978cc217e26cac27f007e0b2a09ec41b027a0c326c9c6f51b234f9c9b44d8f85660b841cb81bf017d363624284810812113c9564d8b9b120a44a944d89804e060ca73458788b6161c2b544218cc64aaa0c4c663084206226c3c23d058936162539164818346940604d7f81b6010a6baca1f1472045c4f94d7188ba19226b3c4b51851359637386eb0a99358e0bf92329abb3fbc0034d5b856a4c3a6acc33b27e135560f485be9aa30a4c4d84d4fa2c617b2063c0c716612c1e168825a90e317249eb422d845a330a394c6d30e5221c2566cb07022a2b326a5c39b18ad352634586ba9a6b246c35c4a878a7629aa26cca2513f2045c52a447389b211cc5434d339d1e2122698c6590bbe192a697d0091ef60d4c8204d2d8ba219a49644d2b836a46da693c37f281d24b61c0892c9a3706ec0da8786925b0ef4b078de9125a44b268bc38f10ea52e267cc385247924b649694cc83870bc441141018dd60da41b681c30202053a675c3bd07cd3396346861e99af1a343b04cd58742284a65ec2410cc617ea659c41b09fd246e256891a994f1a349ff4ca388c621aa3c9c1c10f250f6e1ed82d310851cd69ff91bf2259080637d82010e69147626586fb231e15f428e82008f8b40c426591228f6b19ac31a41038cb20a4c1ca83910dc2040c102864e8ab7177c2ad47a98f661ed43d487c52365328607b80fb0ad9327e33886f92219327625f847c992f19fc9104c8d80fa0ba43ed4c8b97822a72636c1490d3e12b43a14c6b893a10da480c9010e85)) (q (ReplayFast.packedGroup 6 0x7660a08c411246249c2b9857d18be25043a2411b8282413c0738baf184e31044918ac9023615cc2be8c5f0f0e1d140f981b5191a3c9a08dc141209e039c7558baf0396309c2d48c410b5a2034427899518ba0dec5f88a2f11023f6460b40e7984e16a40a08c410752039c56483bd18be15f48c78869101e453c51740e78282413c32f80e7186a046c2b9883e82370504827865f22e631747ec8c17030e309c1ea803b1881039e61385a90282413c620857501ce16ac2578f2681cf309c2688141188215d41d4880d10121fdc865918f18be0efc5f89115145d033e9b08e388077132c37a85330e3227a4426884b10aa1fa43f9880f1ba640c428980e70b5600ec0d381570236033c3c181d88b5305042928c408393309c51781c918b616a47a48c5c8b530504620852918be432442a905127d2305a0e4cc27028231040e4875d18b907260a08c41096a28bc62f81c90b3a12b4254849f2132314c8608c0503ea075c7f041c98282310425a86a7014e06ec0e281c721c63f840e4894517e107260a08c4103ae4ae460241418f9231740e48385028216a20e4c1c90f921c8462e41c9933e309a0a0cc270282072462f8589186a267c38487c918ba15cc49c8f55181e2fc428d8a2f12f2305a0e4c99f0f9231740a08573039224e4860871f181e2fc4602851b182e381c51741c98e5a05040e4896f18b5267e3e48c5d0282072462d87050e0e317c4b7c14918a647c4338842b21451c263e48c5d028216dc517899f0e121c1c4b7499f828216dc3e4871f18b925be5f88c530282309c4b791f123b525be4b78141038a267c0a987c926de31724cfc1410b6e03f48d480f5033925be2d48141038a054c07e9232929725bc936493587960e523e4cc270dea157437586e9182e312c29087190f7f21343f489348abb1cac3e486610cca005c62543d7a58e1c5a1aac4cd26521574083894a862f175c18642ad887641aa0a0c2ad0392316c1aa8c5f07ae146c3df8c5d2282214c06986b105e20c5c6028923124e360c0a087a103d212e40fc83ea8283274c0a047ab84c6267a0a0cc170282312c1aa8c5f07ae146c3df928f18b905061aa8c5f0392316c3df8c5d055a0f5c28d955d18a6175c0a08d96862f0f54afa8355055a0f5c3df87ab0392316c62f851b18ba1bc438c884d2aba314c7378c4b26c20c5a5acc88505951eae62f81c918b6146c62e86f10e32214c06987aa8f7f1efc37390d12be9279e38385d70c1252c425547bf984e0d544f381c918b6317c37d86e7106a432c3df873307520e1493687c893cf072462d82ad06aa317c35587bf8ce2430462943d787ae30143df8c5d228635545648a2f0b7e078c4f38c170266043c5f88a2f184e054c0a185231e25279e1eb8c050b7e078c2de835518be1efc62e914317e228bc4f38c35184e054c0a185810a5a3e7a3dfc3d7180a35544e98ac9145e305c099853b021e37dc3e443d7945e359462e835518be072462d86f10e2e0ab442980d3217a2d641ea89230d620bc43df85a907ae48442de8c1f0b7e1cac60b853b1c3212e49b293548f7f072462d835518be359462e86f10e2e214c06982ad0f5742f43df476f8f561dba6b2d1e1055a0d5462f8c531da2359462e4ed18392316c37c871710a6034ca4f4d658392316c62f86710df235bc9b78ed093cf48ac2348eda855b12bc1568c170dd617044f381e921a23ff24f3c2ad182e274e37587c995920e9439587bf8cca2d62156c4af0b7a28bc6138355055a2b241d28b590cca45cc3df8c5c855b12bc2e0851b03d230141568c5d0dce434493d42ada19221343f4839d16b219949e6883f08120ab23dfcc5f021e1efa1aac923124e0d5462e8de9129e1f241e680f2938339bcafa47c98f920d5462e8c2727fe199c2a28c1713a617041aa8c5d129e27046f449d38dce3fd462986ff0856477462585c9082241ac45d85ec86ab0d5461349c19246249c4a189a10b510d563e48355095e170451786f503961c4c28d854d0e2a21344258855102a1fcc3c889c126ce2fc40a1816b02de041c22184490a2a132436485030bda106c62549c1980a0e745ac87f98cca48421aac35521162fc21aac7c906aa199c37b81c918b6146c077c0ef0e290d563e4851b0e8a4dcc629937110961f343f98a2f184e0ea437b834d0e26050c8618355264a1b3428a8607077a0e1c7be47c9839216f425787c9180a28bc61383bd18b637a43a28c5d0cce274a3e4c5bd095e07243fc85bd0b7e307c491892713161f249ff8c5c8f93249c4918c1f0b7e16f43e4898b894239a23e4c7130b7e06e41ea873f0e1a309c5f88a2f070e054c29787c88ff3316c6f487430e8a3174377866713cd07260e487f927aa359439547f98cb6197c62587f91592262c28d80129317072432f87f9159216fc0f495f491ef43642b5475b821e1d6c6e947f98cbe4e8a18bd211182d0ab60298c34839312fc32e86b9039231742b98667055a146c3fc865d1246249c2c7831712811fe60668c5e855b249c491865d20b9072632e85731246249c61390610b6a151460b81c913821ae462f8667055a1f9c49a91071896102477b42ad8df6262a0e4cc2720c2151460b84cb0b6a146c2b98c530dfe10ac8a487f50ff21fa440e81c9055a24d462541c998a616d432e8923124e199c8358c4b11ee1b042c4858f1282) (q (ReplayFast.packedGroup 6 0xfce1f98df11d652f065c590c31bd1052e330841b029519b633684b10d552efe0878dd296330f247a94ac796a614cc5a648bd80f63a0244fd4fd1c7230ba304c6610c1120d6846909d087642a2380c6f5189517fe37284e389c6138401345a581c20f8c18d435d8b8a06ec2de429f8e8616fc4c585bc83231c5c426882907ae0a7c31a406d8de619a49f980a527e20f5c429806d01a6034435540a58de634b2045cec70cb2022c0c885df014a22f43408db88323022c76382930f6e2dcc346870081173b1c149889f0b4a17fc753808b1c2e0cd40c8830b01e2118411941919d8e0a4c2ff87b7106a19641ae8e5a81173b1c2ff87b7106a06443b38ea70526227c2d283d3017e0e441ca83350116061241ac6910d0a1c0605288bc8bff064476382930cb21b842ef83911c2e02941e988bd05de0bfc3268ebd08da1af20c8cec70526196444f85a5065e06441c883c50e0203c47b280d7017e1d9c2ef80a5117a3c7c2ff864c8ecf3a9c25387b68e033b1c149832f07220f140c886590b4a1d9c75387b7094e4b3c3808ed11cb51c06763889f0b4a0c443804767843a3b1c149832f07220ea490f86590bb2177c5628ac70df21d9c3268667177e1cca3eac815123d1d9e2ef864312722b1c71880a5117a3b1c1498659113e16943268b190f6e2b143708e17203a17fe078845d062102965638ec70526196444f85a50d4e029437085d90722385c56285ff1c621d9c33386710c9a487c1e593f1043a03c47b280d708ba02fa3b3ce311d8e1bcc1eb93f105e2384a2ffc6a7014a3b1c14986e11c2e0e4456386590b4a17fc33386710c9a487ca8983cb259e0c24380c0931d7917fe76382930dc20e441d485d9158a385c2e38ac7113e17fc35682f101e208745e0891f243e204ca4487d515721c043058ac708562afa2ffc3a91d8e0a4c32c85a5106e20d440a90cb123e4bf410e921f01e20f2c18480bf2a261a4c32640a595763b1c75387b7094e199c56382930cb222f444f85a50bfe2b1477186ad106e20e440a884f123e08740788f650ece438406b80bf079a385c9f983951c6206040524ee39d8e0bc4078821d27e23ef4718435d95763b1c5b7868d243e199c768832f15724f0c432884f0dfa1c5c1ae8e309da33b1c5b7868d243e199c14983911f7a0ea48678e308bff3b1c1208f6508e217fa1aecfbd1d8d02961cf839b15820cd40b9838b040a37a490f835d157d022e1848ebd011603c405280a308ca08cca698183253915062a0811a9b5336a47484ebd852647221b1c52106c51da603e87689c7b029c05d84c69c734edc6234e33877a0e4270cd0c7219a4f0a703c143157d37de2c493729bcb3b945018117146132266448de5147e28ee2908a3a9bcb148c29d8c98991328e463d852f191136ee6dd8ec49acb534c9304d5381ca131a4a1cf591bc9246e1f3894307d90dce9b383bf06e6246a694c4bf196b1b0424080d7010d32761498b1899371b8c26e84df0fe249a264bc6dd0dc21882043c481010e11f2646c4631c9518a67f9862898bf32cc36f830c98bb14cc9944c5b8d1a4882598cb310a662c2260dc30b0c024a5c23b82ca82bf057c71f4acf959e38cc584810d1839006e00d812e846708cc11f8026959b316c566810f021a306a62dca63140a045c5194b4396862a6a629cf2313c63d5a540c4bf0d8115762ae8cf51656073c5404a839506293c0e98a0298971bdc3788c9a98830e6c0734c358812140a4c5c0e31315309e37c8d28839321840e44c1f85b638f260bc6fb282524b66cf892c8d07194c34140178bd6005a009c5eb00251ce639c87d28e131b4c38447a981ca1ea235ac0e50d69156e997855a980b197464e4a45861e29122d3c4a70b4d2dce3298b72880b1c4c20247478cbe1d1a5f8c1951f512ef632a92049593194c64b4a2f80e22ef24bcc52312f125861e5896094331bd427541758df605d239cd3ad1d79056e0ad8738880b1bc4202414582aa05124e9c59327d5267e1fa83ff0a0525be65a8282928b159c7794927809a44fa491c1bf257922062b390f0901b3ecc82947f78a8a16f2384c6d90dc23e2a2aec55d03a2075c578455d9aa62932077c5411dc6453a073c709182e039c62580ef0aba033c62e40e781ce3f4462d475d9faa1c6a0a0c6672951039e613855d18ba1bd40a08c410a4e157462e871510aa203c0a08c4101ce30143ae85b303ae28ba3aec141096a31022d4c2f1095e1ac21bdc57d27650726868800681df16a461340e782823104613852501ce316c0778c5f039231740a08c41184e15f437d875c839328bc613880d186a13440e4837b0fee2fc20e4c14103921c1c39187090a9107266138141188203bc62f86fb0afa07240738c5b18a6052450c480d901a415c5f8480d984e03bc62f86fb028231042be81c9069a050c3fb84c90ada46047d147f7984e1b9c0a08c4101de317c2be91150fee2034395914f1d062b22077c0ef18ba1576373855c907f1b8c36d94b70aca440a3e4c379202d1e0e0a18f0a81df03bc0738c5b0282310461386f50eba15cc3c1873e81df309c37a81411882149c0738c5b0cce12d407747838da21572384c6eb0ab90e3e332838f26b2534a0ecc70526bd046e8cc899481cf0504620904f061e197c61385a901ce2ebc0e5811b2956077c0ec85ad101a213c4ca917318b9) (ReplayFast.packedGroup 6 0x17028f3c4170955419e2ea8dd09c4b0914712447388e6419a53fcb29039e074c53f4eab929a3c9c4c58eaaa393130c25d80be955b2ab48f34a87a3922a1c68f5221873626da90dc66727112ab61cf839d15592cde682839f166d485e1cd8c58a4170e6c6124b7f874a2dfa4d2c3b7134948260539564a40b1bac26d86e4a3fb010428151f7881240c28fac29105890d861e283c7017d053e1938361029e03d41a34d298cba34a28ebc12d23ad3f262ce81c10ae1301632e84bf1f9230128bdc12504a934d69ea8d3522f501160288044a3db45942e051eb80be15aa1f7c53707dd244648885210a5e29928f4c39f157d479e57683a516f947761cd8a4ea3b74d9c2568760807715f401d4db59b6a30628ecc39b1851475e0928026a3a70edc1f451c98a5e148452d51c794560e6c5244371865e3dd41e480fd06e146fe2568d5aa37b1a6434b80bea3772c9c1d18c3ca37312fc77c84ed287e4f328dbc3a12a6946d66cf832921fe0dfc8828181116646ce0f59008a35b212c865884d10523f14ad88848a34b0ca487f837f2343090c88293bb233703dc09851998cae4842837c1e90de241bc2e283a9095e464417887aea32b1054119518b9b861aaa1d9c6ab05a603441d9413996de1a3c34881f9027202fa6f6cded0f1146160bf83291f4609248c1c1c724c12a0632e8a80a2f712fc2e251799bde326a8b6c12b1bde45b25aec14316b945be0a185810ead45b664d85009aab19ac0e1494b83d24cbc4a58d54a0df41bc42f514f8d1e1a4405f512f805e1d92251c68f2716128c91049458d02194c7a991c70dba1b644a2839286330c6489750619fb21bac83045278a4e046a636cc6d0e8133ae8a78cea90e31344438516ba17e14028b3c2fb061202fa8b2c0ab017607b28b1c177056943a60f281df21d200040bf8394a2bf163c34f87448b5316a49e649b389b626ca7dcc6eb220d2f7e5ef8fb8a2af09749c846298dbe1b8c31440ad815a02e405d81bf0372268488dc479033d3fc60df94e89ceb3fc41a445e9863217a270ec3bd29c60c541f581eb03c625043a086d123f535761de94e307d652ac6ae81df153225043a04d5d877a538c1f594ab03be250470e95b70e8a1b6424f86831ab917a688d89410bd138761de94bd296d168e41f85a30ad533ae1de837f1cea33aca668e1d062607ba8aad4e322870c4c8a1487590ea061419a94b8a29f39d4533c58914cd39d61de850f06fe39d4a664769800e3b1a000c0010ed122f600088bc8bff00042ff49278002249a64dc001193508ce00082329acb00046b2498b8002262a491c0011245252e000894a9a6b000469a438f80020e3a8a5c00123754036000900c9fd700047f549a18002268212ac00104a93f8e0008fe29e3f000478f5149800245ba5d4c001175138de0008e369cd300047344d8f8002363a6adc0011ab5362e0008d8a9b1300046c45147800249222cdc0010b35450e00091bc92030004480473580021cd2496c001125944fe0009528856b000415a47db80021f6a459c00111652506000894097a300045e844278002109a316c0010c59048e000812287ef00041fb41f9800207e2279c00109e50cb6000832c81e7000407944bd800212f289ec00126991fc600087f0a2770004a6951338002539a16bc00105ad366e0008d9aa257000495e512380024b3a443c001110d0c460008310a23f0004912511d800249ba875c00121d5446e000911c817f000405f40278002009a85fc001217d207e414881ea22b1b9c0e4511382fe3dd208dc5750235442e37a8521246144262c4928ca20f4344430801696e71a042c488510c86471c36d8b73071a1cc25cbc001013626749e68509172e06823e4c70d0f9143d604d85090342113ca4d50ed860e3be23e4c001077e1f22871c66501360b220e1c0d303861ab26dcc65f1b710dce000870d06e54216000870b26e63fd43a1866705de49ac4d0492f804257f248dc001125e0c4c48d4fada11e42142ab8faca1b71ba443050d58002256c0c1928d08c6194c1c6900d0c9a43ac261808d811a1202866c29327f63a9a747c0011d1e107415c4b4b969623a2745ce8b071a256a862c4ad0b393a2e32b84631d1619342ef91d8a17b4a3436f84e29f6705fc4ad4ded9f6637b285cc107254d138e2318e8b071a15ba0d8c00109c606c401346438b121b7c36c856b0c862142859d0a70dc942c63828545053d429e00091d6853f00042c49331053e2142346c68d16dd21462c4873e84930924428477580021dd24a2c9450c9142760478ebc94cf52dc36886db0ad6299c39550998b1216fa428c00110a249c414884e2a10f1a349b9507f882a13fa2eac001024e17524ccc5d113311e0e2978782a0fb195c94f507581a62764355506f8ae63552827d04f069141867818006a0bb148c81850538256140a828c6692ae1413e3718502a02f08f4934500b850e1ee27fec52f039e1e0a7eac6f30cd20f5a77cc09b1df11fb63f685c9262d3ece2db93a89f5313442894fa3865226327cfc12b1efb140c37183469e47041c6e94f138b9210ac2f688bb12293bde25787ae9de71724aad4ee38996402a768c5c90bd911660f284589d030a641cb4e39809e55e2709c65925164a726f8d3ab27ea2d52082c4db020934b655983a316b5295e1f98ebb14ae425a625c94320fd)))) (q (q (ReplayFast.packedGroup 6 0x1fa495381071df639bc04280ef15fe16e44798dd315ca331c6338a4103a21e0a479d36119851fc667a8ccd11e633722dcc7e9073e16e46e98afd15a627dc377c1d70f0516e61cf936115f114ee5818dd3162503be11e83291b3e39bc04286ed1d0e4d6c29d82550dca1c2c2dc87f10dde33c45768cd9149203bc59b47f199ea2bc46898a4d19ba03be2be80ee8b731bb41948d9f047a3a1c29d935b04aa1b94385871b1096432c77d8e6f010a0e7c2dc86ef164e2b6c5879473166d1bbe6cf823d06523a1c9ad82550dda14ec37286ef0e263644204854f09fd16e656f8b13168251cc5954317899627749e44085810a0c5c28d815522da1096212852f8a86290a212c39d073e27bc2978aa6862f0db41948d9f010a1bb48fd83170c121fc400b891117922a94a678cc919b2292463787150996050c426884b22a61fa43f9810720ba122c28992a7277610948828277230210fc2dc4aa5873a2e3c50a8b6b173e431c37b81431c32442c265884b179a20e43f991a08fe318240428aad010a1bb48fd88210a1e0c5c1b683290e260c84a6787150d9e46b410e8af7254e39d4702943101ee48140c24321873a0e7c5538aa1154a431c26593ca862f0ca46cf8085062e326c934812b138644140bd87f0862f0c5c042850f06422ab218bc245062d0c8637691fb10420db458494cf0e2a46b44268af7102a20a438583209613172c1ce839f13de2a9c55090c70dea364c0a18e1921ae212c42a8409170e08743e687f30f22413c68b8107075205b421f8c3292232c24a678cff199a3374488871496130e745b68ba3178e2e4c86389118bae2134ad487e923ed1dce5ba83a515c90db6194870f04c60dd43b9836d029f0f1c0a7450f8a1e2e041d28af08a1f0e741cf8ab0810b08f43768d9f065247ec042870b1fea0ddc70288b1017d021611e90f71df61c0438b884b21961fe473783370e2602142878ef904de362a287cefb047a1c0438b884b2196021442687e9254e041c1948d9f19d232840988c8901ee244428783a910922cdc95e917b073e2c22674cbc926c2351a488c84b0fe624441cf8d1319ba21746744d8b8a9a401480c81fb011122c63328093116132863328099009e0b2c24282f11ded3226098802301ee32848c18d8a92232d045008adf162605d458f476f9c2e4f92044c29d030e026c78280350ede02221b1c6e324f61cc2042c7010e260d8c4888c89033649bc04252dba32e35544294d35897e197499a8d34948714ac52151b58b0e46d28b5c23504860d0c8b552598486013c1a552058e160a7c2c4854d0652367c746ce8d240a449412a5221a3ae1fc41a5432b8656475c78c832ca343572c842517b999a46b4669515786523e848ea9181264130ce0a18c332649345e38586ed24b2143c7df8d170e81448e1e683cb224543fe8d090f6a173348c0a18a5e9c0b0f343c98fbe8c431c2c26f837f0dda43fc1a386e5048645ea26fc37f0dc6137c26e877486430ca46cf86ed2666172c10e92a726b604b412a86e5217e097410d83210c4135861de8c6c936f4884a1589b69a8f2c141cf8cce97232e446654bc9951a34046a38d7b21920e744268bc90fd208f485c932295ff2bfc1cf85d29a3f09748ab454186ee356a0d2d3291c0a0694988411b8736075c6118541023615cc3c48c308b5b075c2d645d399b2374c66445ad8b5a05ac2b981430492347c9948d6089a742e46e9425b82121f340a1932506b607ec16d825b0f661d2c2e984d30f8d38663358e18a5b305fc9304dcf9b9e37246eb86791c314b5e2c492d39fea4dcc34c89a092370dfc48d52cf82a2475426f850092371c2c7fa891aa2af0a4410d453ba2ae42fa1b1c3631a4a14ec536429f8e160a7a965c3bd1f7d2b1e56383a5157a14cc56152c997d614cc5f24aff95fe374c58752c78cd63732893d2fb0746449a962c6db0dbe54028abc29122ad47768ee8a30a3b3476466f52c398460e6c66c52bf89421a8295ed3291ba635a2239c16108e54ae60c092b10ade1b8c3c952b1830215c2956c05f0add4aae1c3896e99271bcc6494af7970e2bda94dcb7f155e0e745774b7f873e2dfa0edc2850506076c17583e6a5334a6c121823525314aa61d080e6a543004ca06529b868a0d2c093832ca53317541968346970f0e7c94c4af795ee0e945c34827873e0e745508aab154e0eac4135299873a2ada811c32921ee4a448119104a5230ca487b9253072139d61958e74a51f0e8c9ee5289874a2d22943c3a113dd4a0e1d08aa09b0f197c6c3823d061642ec6ca4c938dea1bdc649528184823be293dc58907161d0a43ac70b077a531453394b70e82070443a47198e3221343e5839b067a31ba93cc5d7249149de3788732a4eb0dfc2a6894a8c130914304526f87562122920c4771129091e6969241048d19be92c9105037e19ba050c0b907760282933c3a31541498e07188bca4bf1fc495342618152098426b5257873a2daa92ad3d318dd306e120866318350dae07e836aa49702ac18d4417882e365a484c26306e10ad615a8908a3cf175c8f343cf879e1a2c9c452498836365a921d0bf09fd490619b83a11a5948fe26f8236a477198c3955239860e45f2123c3a5159508de1238237004d48d695f887d0bf948ce41487b4a46303ec43e522d8bb617748eb5225817612b493c52238b16) (q (ReplayFast.packedGroup 6 0xe6c638430d80da00e4649871510a6207442688150dd61c4c8bc812b2a22140c28084090a9e0c349b48c6f0b9a3f6492b430d90a6207465791fb0b590ab63fc806d0072324c156830d09d626dc28392a11fa21c54429881d0ba9141e5bb83a117f513ae38a884b0fe61f34426881522f204aca88850308124da45248cfd19b2050c2e8842b09d6145c61986670cf215cc1d487451a090ab62ed8fd10a8e141c29387f90072324c38a8853103a1754649871510a60e6c069881d1852414415645db8a8e1fe4950806c8bab03ac17345478a0e149c3fc806d0072324c38a884d102a214c3759179025654442818409098a4da48fd80d3103a151c075842b1b9e2a3419481431f2a1e940a94547973e41446bd45278a0e1fe4036803919261c544db884d102a45e409595110a0610249b48bc48a0f1fe403680392bea45e4095850308120e9ca8880092be50e9e00992a7048a371a186cc930e2a212c3f987cd149a099466e8d07085630cc28a851707521b242b984eb0cce1cbc3a28d1280db1fe40368ec6855b2d3c0758b5a80db01b4122813d861a3714916813c80db1fe401c82ad00da0e9c1cf8526874f1c4c2a781f115aa2b7456d8ad1074e002421585471fb50ab601c8c930e2a01b428388d519261c5442980d3103a213440a85cd26d217541cf8c71055a31d22eacae115aa03ac56e450790a6207465788d50b5901b63fc80390baa2354649871510a62074036839f16fe141c38a885301a62074426881526d20ab4410406d8bb62bb4577806d15e5176e649871510a64a6c2f985db140517ce069881d0cd203acab88aa68bb7174438a884b0fe61f34865884d10522c54194842b02862864a128c330a2e199c5a283a91bf917563fc850e8ba72bcc0eb8b2c8b9b32c46568caf01d632422d6ccb71976083c64a85c9290a32fa2d2c5ad210238346784547881210d41ff84fe8a0f34040758cd8855b19a41568ee686571b8c19544e7a6624b5a18cc65d0631047e00e811e89630d6c6cd43638dba0d8a20bc4fb24610dbe17085a486b7176c20b433d89ba270a190c6fb0a0d031616880c480b301641b742cfa9c62f4212dc0791b1d092638187d083ff367c45941a18172258208fc00f1fd5046e9938e8e8223538c6c44109a9c644fa075c6ff1331019e9b4805b266500e601c8fd10dd600e419080ef1f9e4a82032c39b00af0e845b04039a4f20194077871b1096214c069884d0ffe0c8438983870c06015c1cd94cf01d657dc8e392c324aa25ac6808969028619b40338039020e026c95181a119ce46040bd84d121ea46547ae406782860e6c4b4871b10aa1e4442587cd0e320ce43c1932510ae05b40d482db03f6019c41e405b8812087402d40578e36212c3f9885301a65434088810700ae5344626824917da28ac6118c010236050c0848c3c8223543438d88550f22212c3f987cd022231345f68a2b184630040a1878307b205b41ee8c330886151a088c71b01d7213441488150b964da49998409043a016c009403980721f3418f8a7704b5016e87187e10a11015e083884b0fe62134414881509ce061c2e593692666491c2068409007a140c26487c703fe03ac08f877f0e92015c02d85151219042684289b30ae63ea4618406581de270407780e70e36212c3e6884d102a1c4c1c386030736533c687826519fe29346398973081a0c7c1ad8065020e0cec08885f304060422032c31f26260b6c129871b10aa1e4442980d3109a1f2c19e8f0b02da087411081a900ca019c41e827b096222ba084c71b10961f34a678265149a31cc4b9897126260d6c084875105b60b3a206c40d0b9a17b2190c0ef064216e638983870a9a41a22d6caed13fa075c59343a795b2075c4f9436d873e37ec561432181de1fe4763424998a22fb46268e19180103be077808506fe1c4c9dd8249000e04ac93a4249810a367c07791a506fe4eec19490f7220a02847d584df01ee1dd438991b50453153c83f40ef97c20216077808506520db4003850f084a09243048aad0642533c18b8715109a212c114877284930214077800706da092418b85270a960e9c0a18aad0bae09148ab95a909fa4a9a2a5c9f5074a282a293cad1074a2d821d3c0ef010a001c287836d0492533c38a884d102a4ccc10e92a7020e4da420483a7062e212c3f987132aea1e0c0e88ae90807153c91543a79ed22baa18bcb77074a2b9a124c3291b3e0e741cf8aa1155627bc55386f703ae209c3ce8527170e15cc554870b1d1908a62e5831681df0214362823d254e041c1948e6f053a021419b871b109a20543f4882901de061c80b82490ba61fc41d3936926661eb4204803d045207f4764922884930ca477d80ef202e08f438d8855101e1e4442687e9254e041c73780850492100c6e98a5b1a721bbc64044039b3e29ac6b585ad1921092611e92a71b3e03bc1948fe31a3e175404287131df6405c2a5871b10aa203c42687e9102a475408386ed0b721bd46e988f326d2100c63f8a3903ae1e74af08573049231f2201c4090e3621343f48dd31096432c4888a5928e6299438586e508061422488c1431f4123ce69e8c850dde297a2dcc0ef0652405c38d884d010a16e411e871b109a20549b492a70652405c08393610e36215440787911a3a29540eb85b3089205c22dcd3611a4503be11e871b109a) (ReplayFast.packedGroup 6 0x49419587748d9f0dfc2a790688d8f07ec0628b068b9b11d490840a1814215142e640a18702028439345d58dda17522f1ce9f20ca110c82c40a1925a02822eacd9f06524eec2f185d481432f841c080a107ce0c0494840a197c20e043908d9f0db61b7436c90f727764414050823509fa475c7d5845f0ad625b420345e38dc217842f1867ba3ae0d1a33bd1f125e64ffa336d0c317161d0a2f9c5f32091196e831843b1d2507de1a28347009a07da316c2e30d3d18669cb95748be73a6c21f90548a1f143c2ed8b3f17c20e945ec45db87021c9c5f083810e421b741a285ad068e13f409286d90db64d1c6cf9105014206143ba845f1db647c420345d589f21b922e6c3810e461b741a386db203e13fc0928d9f046a105491045ad97c24692287c50f1a2116a638395828a1f0ca47d8850e8ad3452c94b45479cae1c5a297c7370b85149e2a1852b14d5145e32f84f08a0f1bd499e44f18616098c6ca42ed85da1d020cdc409033513565fe83a315d1134e32f807d00f2370416342d9a48e0fec91482d92aa505c62138171004d122e8a586bc881b0f2c4e442f787462b92132c025061608cc32f91f48337087409f405b86560d1a002c05b000a066c02d8265149a001428d82f7073e280217bd16d1881016e132805b000a0bdc51d8a3885ef016c1328a3705ee0e7c4f942f784ca016c0028a370a3645b4363405b80b60554002405b80b6001421282f704ca016c002851b22da0f761ce839b14110bde02d82651416001428d83a1144245b42a5405b85ee099402d8005073e14ac4fc43a7873e0e6c4f84351873e47e202dc713000a146c02d916d0289016e00282f704ca016c1a8853714450d461cd82f680b71bdc375839b00b648ec515405b8e2e213441485cb25c2016c86b430d8736304217bc52f000909962a1800484b307445bd424f839e174a112d0f100bd07367c78ff7148105c60bd8ff11ac904fe2d48ef882772d8c9948b6680af13c402b8be2811319ac2b488c3296a19dc35540399bca3b945304009896a3b9a002c547001200146398c950072321451e875b15be432442687e90996021465b8c930a4e08f404d86651df24d3c178830b195232ec10783d70ce232fa004c0050012570c0048547010a324c002871510961fcc01c92cd01124f142658c930e2a21543c8884b0fe621343f48bbf0286122c215813b020e0e9c59c4089810a0994683842b091500262a381cd007200142a3808519261c5442688150012022409f850f002657ca09fc715109a1fa45268cdd19fe2efc0098af08113351452f8ccd1a46353448f821d00264a9c58181071ff900262a38085000a00e409f80891b0235e42088008811300e40028547010a04fc64987150112213209fcc930e2a212c3f987cd10a620746a28a5f1a46353485c842b20d630cc28b86670e5e0ea42b987451aad022611e87e909a5001601c80050112151c0428c930e2a21343f4813f048a08947e8850702e1089609f8547039b198c94f413f800a151c0428c930e2a214c40e884d102a022401c81cd1b0e04fc9b59256827f324c38a884b0fe6214c40e884d102a28e449e893f18f632046418b630d9e172c2068a190856089410f867b0c1e09643d9874b09aa04fc28a41cd99261734318817198f6320ca978c86811300140e685ad0a8e02140448245049e431c42a879110a6034c40e884d0fd21bdc1ce84d3174a2e8450792a70ba23f543348ee7020e0f74305844302e1093e04486630a8e09140e686f70b3217ec20486e11e123d12044c547010a16b40e680050dee00e4389854d0c6202241ce95eb22ad02268348337218e214c11e8089061a0bdc1a84089a00a3be4044826f03f640620e6c005218e214c06980390e2615342a380850b5a073417b824e8b7305448c090c30c3116b646a8547807216e2293c39d0a0e005c1228b6a8a0f0e749538f2316c913c61cd950a89d71c2c5f7441987362f9216fc2df04cd0d46332839f162a2c445878669038507366928d2120a202947ea81cd17110c5e04780be861b431c42980d30dee0e7c50189ff13fa41440528fd50d9e27bc14382f1043a1ee2127ca5d14c241440528fd5141a073614382f1047a1ee2032c39d14110016a6780390e261c5442688150a9a0014633936b18de019463494cf0e2a214c40e8c7101d63f4463a400580721c4c2a6800500cb02140e6400580721c4ca678715109a153442980d3103a20540028cc319b64dac66c830d066e09141278cdf00ca4012127c24512be196c2498d870dc2093c18b430d8e260732002c039299e1c5442587f310a620741868a411496132c2e880050856183c1a8848a861b00e4389854d05ef050c0db413b827613c20dbcfa102a647545bc81b71e863afc0b18fe4849f093c31641fd82a646048ea8bb480cb174403280a50cd23f5477381fd0322034417b87c304550ab61cf8ab884af45e4829406d873e0e744f74067873647a2032c5d10cf6095a01cc2ad00da00e4649871510a62074389830d070e13ac2838065083231a4075842b00ce31d220cc2ad09d6141c01c8c930e2a214c40e871300da0c341c3806507362f9c075842b17e6019e32d8419086a4162032c06700ca004c5f640678ba2324c38a8853103a213441488150dd647ec03385cc8a0f0ab418692c089d70ab4186803917de))) (q (ReplayFast.packedGroup 6 0x298c50d828114a10a5e0358d9f2532082487b8329248a01ac6cf929927764efc19685a900aa0ff40a2868f0e02475410e854d052e1e6c0218400852f15341c88297072606540bb868f0b3e03cc2e144018752199c734915902c229947118a9087fb05fc27084650ae10f9605e8ddc868f35f49949600865b124403543038b92182c45d85ee846307d48e6422b8bc2209c30f40038456000c11842df815202ac351428585c60c6a140c2f307c9098641a8261211211048414261888e10f484b4131873e2d1a07dc28505be0a0204eca9b1526322c547406b813a0d2c053805500d603ec19493bb2336498207dc09d069601543cd803f014e02a419490f7277649841c88239046a04940c2811b0535027604e8055065243dc9dd8235048603ec1818261026203dc93083930f2606e42df42618e461b6c9dd8d9f04c10c0e37691fb065201549dd90f70486027407d8545026203dc9308239017216a435f896e81f70ca49dd90f70486091402a80fb060604c43d687f101ee498405d8431028a17ca181d3bb1b3e43dc11a80fb048642fc130d07f23ad03ee2a6832921ee08d411c80550dda03ec7819023060608a61418261208103ee9dd84fd013a03ec2da86ce81f74eec27e8125065208e402a86ed01f6196c39582290cf611ac76d42298dda02e4430902281f74eec0928d9f21ee08d48eb83290472015437683fd08023b6c388861d0cf61afc141409d9b3e255407d809d065243fa04ec05501f607c404e83292776408c0a680a90e9608a40b0806c84530154194902321ee02a43a58303046a08a48208282813b03ec02a832921ee4eec8118235048604948eb80a9017202f485f809d0cf6131c83f84fd08be11fa114c5d50e0e153a0d8c0bd249503ee0d885490e4e06c42a490f704860ca41a3813101f603dc4ad81f700aa07c4a8e859524c2029c021847280db01b42a541b18362194c90841b1a1ee08d4121832d0bca42fc02a86ed06521b9401190bf0452119495881b10b3a12b41044229804619ec05c80bb04521c1c35182088d7f02e4053831a8cf70614930414da30205341c9463394fe292a1fdc3fb28e218ca320c461240d188633492c68b5b573c2b6453f9d3e3f1c0ae8f7a8697010c872804106950e061c0805a89bf1544834444b9b523dba1c0c7b308450dfe2ab8eb486833f842218fde8563314c0b1815d1e2908be3b988a083ff07fc730405b86ca016c22584471d75016e754844d211101567c2837f00b6015409391752012439202dc4df07024eec02a822f09be0e0402d85490a7e0d048be848d0b5a066415840ad838e02b22d6c055045e137c1c0805b0a9245f493682e1265e07a40cf81bf01e617049a391f10bc5016e6f7805a8a7f0e0487b44df845e01541bf854f265e153402dc05b1f3d124637681c8880f3e5c7c48e5c845f1bb402a837f1296072201ac035055646743b8822e86cf3b5471d8ede86cb423485484491d7d01561bf8054857b278c73041ff9f3611247c640558b5a01543a5831301b60fb202ad0f71b3e16b402a823524b20cb41fa93bb09fa12448344055a1ee01542d686ed048608d415e828306ce1dd45d8832703fe049403f836483ff0a0c203807903fd101e5d88125064e1bb41b2c4df214e1b941b283e686cf0af41418235048601542d68d9f09be0cb423085df0dda101c1948614857b08d412180550b5a0af403f846106590af615e81ff00a90cae07e836683ff195c241418b8c820e5a050c7e1278d015687b85ad00aa02840ff8d9f062a137c0c5828284d305647b9418b8316078c18a8d27046a1bb41758329097a409430986be83ff02841db8d268143367c2d680a10e320caa050c5ad014213fc6cf84de81432f842d68f7d025a028429f823503fe03bc3ba41ff8b5a08d402a8f7d025a367c196853f09f20d045f0862103fe0a0c180878321e61d6a0ffc23503fe0d0413483ed072e46d45f841ff853602a405c80bd03fd14fe02a85bb00aa0fb407283e91b3e12e40fc40a18b5a3df45f080a10a7e295c2edd0f308fd14fe02a85bb23a5028615e918c80ab16b49f485ad01421b142ed850f0dde14fc75f84c500a903be33d875a81431b14392850f01de02823e1c4ff1b8a42fa362c5db0a9d19ee8798a568a7f143c3e1432d865a19ea287c6c50a7d02861ea80a10a1d209e36d84068b5b41f42d648219cb6192a406c64b0c9a01fc85347f1809e108a3f0d3191d551f4601284308f9740ac814843f1d111f0e8468ebf1142112463590a88f670fd403447ad804600440984791815202e40f747838bc2188c8a884068eff250c0a490b48eeb0a0c81283e68ee722347134491a75e3a7a050c5ad01420dfc248475ba8d611fa3a8c3430a06267c36d86df086a09ac2554737a146424c31790268d9f419474f8449209912463678be123661d2c94f873708ea1d448798c6b21ba1274012801f09ba246c27f85bb07da0fa41808be9053612423a8c8a10b760fb41808ceb257e416c4a18db70c4609a41a24737a3661d2c5f085e321e61cdc1fa8431016212a402d85bc8e97010c872812d06951d263358d6e8e6f11fc03c84df0a0604b441d900901391c6627e93ba8cb7203432d8e9880b713f420a805a8d9f1b3c29fc7190a7e14945374719950a14b46b946ef8656028c05884c68657137c27f8501082a) (q (ReplayFast.packedGroup 6 0x3d6c8a38c770dfa294419485392b5210240b88849284a0ea44158fa30fd619f20b8c865102203ac670412780aa0584002806b07062bd41d2805502c2001403583831a22053468585d11a3219ac4bd897718ee0ca45c28127025a218c1439232829b0154035838302c2001468c8c7714a2018c12292a706525544737814d000e54442aa8cd1023e40b4670822b19d9053602a8161000a01ac1c180631cde2e14002814c82c308a4031414d874a2bd2096c23d065201543b782fb0f7104ae6e186ac824f5094742917710520ec41d7883718263b9a092c84d155a1f5494d406d84fe53240368390818b2bd41d28b8480db1e6c907406380d60e0c02a806320fa00140a48943065201b49538f47043a09dc11e910502c205c4761406d80aa018c035838320fa0ca40628005128605240c3806d0b420d0c0938555029a401c7f48fa5225e3b0c01f827921ca3c1c81c879b07b6312a062c06b0706018c02a907d000a05244a18329024a3b0c01f827904ee09c47839039254e401c80d814d008207ec0628fa521ca307c3cd8c4a824b0154031806b070641f419480051286052409290910256061409692a71e8e087411e910502c205c68c081591f4904b627e82968257113422290af0866428a092c0051286052421f8449214631ac857411b9d4a41cc224907881df02f4133406380da01ac1c18063007e09dc13880ef023604940d1834903ce1b7437090e5002212aa092c03f0082224c09590e511b6188c228885908fd046e01f811b03460d24a6881e103ce453c64b411ba2ea224c09581dc81df01ac0318277254e0154035806304ee09c40778041067e439405480ab0f36236c458862307221f4414d40efa54e00fc020833f21ca029c930919b1f5603dc08d4063a7060154077812500c65344953823504860cf40b8412581de41f4096406381de086c03583830256049c092854d10b2018c034421b80d60e0c077812b0dda049c19f8343024a1fc42a683f910b2015410483810c261242092c0ef00aa01ac092844704ae0e0c6cf91850a9a086a115c58112f1086e11791010a1104960778257024a04b602a800500d60e0c0a2812c80c712bc077806b067e01540368383029a155410d806301ca483cab3831a80c700141a5806300262f7c6ea8d0305e62f2a10dc0050a3604b60099374824b03bc12b849c81df03bc0928475253d0496077907d057a04b42819383024904b636d86df09ba437496284a10c3d049615e812500d60cfc1a180ef20fa01b402a86ed1b3e08e439584f908d6110433d88d90d7e09fc12e86150456475a077c05520fa01b415e80ef047a04b410d83490dba1b842a58db72a02236c912421b847a015427e88b1050104b615e8a5721e603bc11e904f00b613e4035833f00aa1bb430a827f05f61dbc159921c81df41f415e80ef025a01ac02a8329254e08d4135821b236210ba10dc0bd07ca508a096c06b06860cfc096812509fa13ec03483f500aa1bb46cf83650c2a0954218821b052a492c13f40ef857a01ac52b8751254e0af483e823909f204b4035834306521bb452b861501de09fa040c08102b23672223c3291b3e177c11e80f10f6e0a4c1848e17229d018e031853925a90af6297806d00d60e0c02a8329088e4a9c11e824304e609ac2a7907d220a0af442c84b9085f37fc33742bda3020af42a6814508e608bc39d842f1fda498a2a7c06b0706111c95382430a9a0e02223c06b07061eb414b844708e7153423942bd857a2a6c5288a1b05e640ca223c06b052e0e0c223454b87ea47948f684308a5f0154287d07d0009127603583830dda0ca4223854d045e12748798ff30c2e392a248c27f0d6a188a239d0dd045d111e2a6805a88831cac2da846b0ad510f61cf8b3e88030d9c73d82ab17bd0d2e54b8a9b151e2a7415e864e865b2ad41cf8b84857b2a3c2088a6280db0154035838300da153c37688610a1e0616002877e80db0154035838300da09dc3768329254e010487280a724c2072407b80a7030a466c908854f241248ac2378eda85630ac415e8e4e80db01b40358383065a01ac1c1854f069601b21b2cd9f23ae497a1a5c3291b3e01ac02a86ed242245ac9c18861254e4d6c0968255047213ec20a846f23ae097410d829504fe1afc18d867b241215aa11cc06b1b3e45ac953832926b60154376823904ba0d2a036c06b07060154376832903920d941a1823d10c207c42a8951d220a460439d806c86cb01ac1c1951d0aa21bb40e492a70f5a0a5c11790dd06c90d2e27f922b0db619ec05d88d90c510cb62a7916c852f1eb43f8428186ba07b42e24239825a490a114c2450c4d01ae46a806a83bb15342e24161813a28fc54e83ab14a101ae0b0832921ee08d49dd806b029a01541968555048a087411c93bf0dda41f40029105204640b40bb80a9017a0d2c1409173086e167c2e0910708ea100453e81dd1b5e0b8411441dd8752077414b4401829229ac53a8a8b151a2a44544862121350a5e0a48ecb0e5e1f2c6eb8bcd05e63412140c9430a7e0a020b0c32d00d601542d48329277e43dc9dd8239248a47542aa8297000a408c05481450a9a010c0098161151d0a5e0358d9f2532082402a832d0b5201ac9df90f7065208e492293bb0aaa367c94c83fd052e087433391d50a9a0a040b0834b112614ba140ca9b151e) (ReplayFast.packedGroup 6 0x226495a86f7081202cc56084cd18ba53942278c5b282217249f88841043e0aa419186b100ba1f8c22b40b3877a538c4e985a3221e0ae4430859101b21b5c3688377017d021601e80b3019e0cac1de94e3010a3f4a067c3a1016700f407391ef0656021643086d10dae195c1de91031c660ddca5b8741038223bc32380f303d6021423e80b307d5014e01e8053019e408401e834b09c5033e073834b183a311c29980ce80a703a48109335007a014c27140e9a66a00f4073950d00a60fbc3b58c1c818b083c65f4053897e014c12281e307c617a2029d409097e1a0412289910b1a0c6418280be807b018c0c887f901d206448cb88530cca355401e836500a60e8c60c405381d21bc4318403d8322199490886f1232e212c07485cb0322214c3328d55109a2054999836515c22b2c18f87c7044222fc970803d1052491c14e8855101e1ffc3f48119165a2c14299840f00a60314267874d0f3e0b621b2c665061e208c333894c834b22f41c941198de203a40c8919710a619946aa81190c622c1208cc665061e12fc21240e980c60d9407383a308a1014e3788533099a4c4462e905f034a014c3e380e902320fc43cb85cf0e9911468cb884d06ca064407388150ff22c0c20885370bda1b248cf8e588323018c1ea8451032217548cb884d102a4ccc2e5885301a620a42e18d2c8bab0d94a3b4191874a0f541b2845100c6465c42980d3109a20a440a819115622acc2e593330b8719acad3918b0f6906468cb884d102a1bc41d080e71596172c999866b03211146031845086cb018c1b245a98cce2dba228c5eb27d21142247c4631d4e433436f848e86d750b41b543658cae48448f788610da61b5c1b28599852649743b3925103f115fe61b82bd183115561498b6f0d221dba15ec4110579022e1cf808a8a9f013487c812e8a97199c324452f8e1a2c62222ca45088a1d1a198c5c92909098e1bc82630f560cc48d444e38742138a287cb4f074a2afa271c3a3156d13760d783a107dd099620d87c2803b007413244ab8bca190224ec4dd20fd0f7e1ef9154856b12b487440a381460ad2106c0630419126e344913c89230f5453f43718e1a0dc2247d0d509173a2c85e437b8df60dea1c7c07b071d11ce8898ed684b7035c12d446b86d60e841d18aa886570cac1d0946886570cac55b445186ca37c2226c2b5017d111e149810303e511161de828d175e346c88f868904ce3fba21ecb53169e238c5a844338a423b8a217c65901e23d9446e8079012a0fd40fc87670dc2429c0bd929c884b3fbc3338822880b1bac93e43f5852643341ca8801094e458a1edc65905261edc70b914f10410d968cb884d06ca4d841a3432d8e260cb21e1c3c92712501c63643c186f20edc91e413d865e0edc4d8808302790e0e14380a487030a64091432783d20ef48aa93a680330c9c00c42a187420a821bac42b18190dae5a883a515810da61d1928286cb14dc1a3434b877a25121a4c3bd07d643ec68d911e867f0cfc5614347a51e507a1a2c53718310d0e1a183a3250d0d0e50483a513e10cfe1d283a316a50cb68db849a86570e8c5af432787360fba181c58f017d030606091fe85db018c76342bd8a6e014a159c529290d0a5e49782128503451c2ff42678942127c3a2425d88ba02fa12bc6950d2602fa11cc70304710916329930a84870f044e4423d847a2be42688afa847b13342658b0a8473216caba42358f220faa035c0b901760f0c8af4063846a01ac1c1939d00c508d649c806a810b03cc240406ba70601ac932808520fa015400b937480d74e0c035422f8cba1a0490091c9091508a690787448437253c34f41f788560c0a0eed3b11c910616133902505d905e60dc874280d7021402a806a810b1bb404280551df649f400241718b2605e20b0c89b1e2e399c0ac8f4a810b02147128085048a01543138004829f36ec792414da39211f209ec32b072504c678f864a825b007c21188ce824b04c46ec4101804e11948064085825a14bc08086cb010a0154212410182aa02162978327025a015409e81250e1e098c04285df02010496096813d21ee087429786cb00aa0492066c1d7019904f62978327025a04f4387826327c2053c1b4413d8a5e0c9c096813d068a08d410e8dd1020e01546cf906702c205c4009902d029a21343f4834682e30ff42028715109a1fa41a388150bde247c36487e909de2e420b0c70d1eea0f241b5414da2824dc46e6413d8a5e0c9c096813d04c607dc9f0413d80aa04b487b821d024b0494379929a824b049438a41318dbe2302096c05506ea143a093c5890c86442427187e4824328449948a0c819b073c55540c5891e15fc066406d97b6393a031c8d500c501ae196839d0189018e0a6806b070601540b0800500c634546f38cc11bc6250c6ef93c30ba2218c41492eb2abe04b2031c06300da09146cf92a7024212c2036c12700aa0584002806b070604c40938063048a4a9c194805502c201ac1c1814d00da013c20d800523360e4c1cb83a9050e04f474288631052543c21e413d800a0e7c59d406d80c6091409e814d0652018c1228e752082018c1228e75254e0ca40b080550dda56a42cc86df0db2198c982919b008201b20a6c60900c5049e02a806b00c6058400283831a2234640a68d0b024e01541c1951119a2091495381211b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x391485d847d114601aa07ac1df0cae218436b9387072639142d3813680bb195c888805c80d709ec00a803f09050176074803d065a01741dd81770211017601e80e902321c4c1ea81870e36213442587e90f9a017404891170626068c442817b2302041c43e81350aa203d4090813b00d639ec1b38bdf0dee0c7c421884505a60d5a07ac3a1040e10042088a2280bb03a438d884d0fd200f412f81190352453c08e805d191e2edc5af8b992aae287202ec03d04be03a40d4914f023a199c0c8871b109604641ea80f5064a1e6402e41a98cae4aec3248b9b04b9047607481910742277c01e8119023a0e8438d885301a621343ff87e9102a323c61d8c59146a1e14631893712663b4448f8c5d06aa044c20782a9043e042c2bd85770d620f5c25b867322d1047612f8657005e0ea40fc90cf08ba152a08cc4631eda328c95c90c481eb2d5c5a98b5b11a2233408c8b48805f0f540c3886107d653bc1f482791c1e384470d8deb035200bc8d3811d02c6380c6fc918101ea57420c8c0e91e061c4c19685511c5d03a601e819101d200f400b88610da207542c6858f064d075699787a11b0612e44804191807a064404d866503d206be442890e8323064401e81af0a3614dc0ea83a1172a41bc5cc41d58a360d148378c1c835f00f40098191007a07a432b886121b21b5c0d7871b109a1fa43ff83a103c615cc0ea83a90916217c5cc8355176d078e99787a11b0612e40fc926d23220e4c0bb83de835f00f432b90d9032207a44ef8715109a214c3f487ff01a606bc2b981d50752217c2458c1d06aa30ea0eac86103d20754a778e1083ab2184936919104f237ac0f48e0f0b42061c5c5912f1c0506be01e865721b244440c881e90f42360c94684af097215fc3d786ab05e2199c8c892bb0c92248c236819e832300f40f49409097e197499783152816464487580911ff5063605b81f88317095c40040e9860e03a208cd1971096432c3788675256619c4aae90a103660f5c25b83af22b9014e029842682130e4c19a95d0820b37b40bf83fd263a04a489d818a81d307a49d340d9852602da062c65704ae35c2042c53d195500f6031803d000a0214763868d0166407489340b38cae0a4c7b28099012612ac03c913b0212385c891825708ba1932042c03d000a021406280b2819f0a4c0788f65095601e404c913b02120f9412d40c5a43e1bdc38b885301a63b1c59982930956031486786ad07520bc492e838f0729031676386670ce22dbc89340b381660e8c01e839b15a102ce01e82ad17c5021601e8005010a02cc149844724060f341e5845d045d02ce01e8005010a0a4c7e787290dae1dba04fc2930edd021601e8ec680d72d3415e8b5080a70a64084403d80c600f43fc8084807b00f41d080530dea1bdc5b24053807a014c03580850742172c389871725c2435c426840907460ce44208403154e1344554403d80d60214029862b007a1c4c19594c502e6543438b92e1109a10243ff8403067e143c8d1846a80d7021437590d1013e021437580530c564fa443a8a67298a324c0358fab020a30d4970409f807a0caa042c053010a02cc06280cf013e19942e580e90dee435c10e83bd01b103a61d18ad2813f0a742e580e90dee0c7c38b90d725c2213442582270442103c41488410f9a491c26684cf14ee1d3416c87bb0fc6115404f8495051618d2074c665077a172c1d18ad90a6610b410e80d9860e243c1f587910691033e062866501660ef40428053019e1bdc074871701b2214c60c81c30cd2199cad98c1481d31bdc3898445043a4ccc40c88532a6a1c5206cc665077a1c5c429836501b2199c91b874081b31c5c426882910a6172c0e18635050e38cc18e84331851033e33283bd25921c6c429836517e6070c333866909d61d02062c053018a0d1c2e583690dee0c7c1d183a108662a9a062c34700a603143579288818b014c3578ab881670214029803d065602cc8ad8665053a172c01e80cf0dee0e8c46388cb1662435c38b92e10f2a089c110884d10a6103c26684cf060e20a43a682d910da208a059c03d00a630744ef8630810b02cc1de8a6729c60214062834681670314059803d22b5031606283bd14ce538c04280c514ce02cc02985cb074206bc1d1871b069e499c11e884d06721bdc42040c58166014c01e83a30d5e2b8a059c053007a54340598c1d077a387460c871710a60d1c3328f672672070a059c0532a1a18c2042cf67296e06842c7858d0899014e02986652422014c0598085007a031489480d907462cac5818adf167a14cc37b871b109a214c3f480d301d20ef4965870b0ae61d044f4866703961f0435640d9807a031489483bd0fa6036442687e9074603a659c8d590a750316332803d1ece1cac06286d70dee1c5c1d1884d16821ffca5b8a67220615cc58f823d03a90366470871a819f0e8c57140b380a6039c042c66523de1cac36b86d30b31014e029919928ed01765dd8b69173a21c45d54053807a014c042805d065651dc1d0865707460d1c55585330e361d7442684090fd21ffc059836b099a3174a728d59089e316c557405d810a014c01e80e700ba2a7c5af8b4d16a614cc38d875d109a10243f480b316a231740c6843c80bb0214563803d00a60214073832b0cae1c6c42688530fd21ffc06983a5067e091c1a3889d1572) (q (ReplayFast.packedGroup 6 0x21da014c457066e081c0318c5708aa07141de846d0052197c4ed8f27129a12840fc80d90d4907162368029129a07142368029061e08cc6ed82930d0a0b3a119c1c500c600a42368baf061e315c4ed862b08aa12848c881df09361de436b8460838b00a4793846c83170a34163402980c6315c0148454820749741498801219a040c25586dd072a4944253890121c20e3a014c46d00520a3417e9354805308cc6ef846d005202ec0bb839305ba0e5436e8dbd1c7a0a4c25a869f0e8211b41198177072a0a4c09e90bb05ba36f41c986e3197237844a1901520f60d4c7ce81c524e242b42bc8da4805308cc236818b0052376c32c925d05261b844104029831600a419e8de10466377c6de888b1b4a26340bf86e30b590cf6119878108d9062e119846d13b6356c055818b1ece31b2014c2331bbe11b409e8cb913b6113c8668b4b1bb6369427684af01e636f40148de104ce356a014c6fd0af200a2119cddf08da04f465c83a907720ef46f086fd0466372c19e8ddb1092218c4148473050e1ed42e38cbc88e70934236433d8cc60a4c19e4233877a0ee423689db08e6196414988210dc20e5c119806308aa315a239c3bd1bc204f465c86fd0752018c62b846d1bb63d644548287060e4d5422a412b9092219c06988a91a6604ac3a4410183060402236cbd30742115a230cfcf000d115e0318c5688ab0e8c59d42dda3220e5416e8ba688a315f44238c16889b0e6c03180e6888b13f443e443d828610f2203c3c3098a10d4635802302a2101a21ec43d0786131421a8c6b004605440ff443d9f2a45c48ea8b791fbe3cec0b18eb28867300c51681d7187d108e27b842284f71bcc77993f2810302040a7c27b029d003e0078bdc885343ac03c8ffa884b154c2ca441d977a082a156c2ad27f110561c6819e8827071c895440fa9520012201c6e7220d1006002948b014902861c280a087ef177c56490f322310d061a08e7287eb0b4484a43f19c0a236209ac1a3033e03dc09a43ef965212440e88cf2849f174c0e8824f19ed0f86017800485bf3a5c74e85571cc5082e105806304a1059e1de80f5088d05960dc81bb1bd1057e0fa82df1dda1a8a0adc73b02ce057c0ad81651ca5057e0b3815f1c810f7e96c859e87b7281c534434b9fe638d41a543d783ea473a1e3c2e122590f1678e8e6d02b23d421e1c437086a02ac2444381952a10ac538436b8f521cd20c8c19127110da61839280827b0edc1b48379247a415c834813d02890da682b854d06f248f409e436780722b3c3388b0086cb43941aac01523f90d2e25485c08437086c9ff43498b2e1cfa0c4c6df031242fa1a3d1f1087210d41ff856a868b464c8bb433f82923c0209ec6eb0e56195c09e433d8bb2208219cc81f0c690cb6073840917790cae8909328864f127462f923f19650c8e2be830886331c2426285f8861316ac31e9176860b073c58642d9a3924582169c3f709010ab621493ec851f13347bb428b8c9e3b345d6427b9d8a36ec1558f2884eb3bbc4cf4131865e0c2c32f8ebd24ba4a74149808f078e08cc098425d865e4974013929d078a08cc1ed8309213908ce2f2817b214e08cc04a8f6484b70e8c50242459dde0cf2094c1291c72140a0fbc22303ed08f626d8472845f1274279841d02521412113c32f24b9078e1978027078500260f18008844315f4308421f809239da103cd4b1a15078eab580ea804f0cbc1e4925c803b007401341d5a05e039a0d7c6b7090106a636b90d083230f448e4413b8d0209147a9873f038e472208ed42501cd01764608587017d006601e811d01360064017800506163af2029c65728c20174029411d805e001432b9211005e018c3898005070e137432b89d70e55017632b841508c211f200cc02f000a195c908806300ba00bc00c408581362674042819e8187030c3d1405d80ba0474031802f0e260e1c4da405d805e001432b9211007a047404d806300ba00bc00291ef027622147b2413b83c216ec276845d223a459c1479354823b00bc00286572422047209bc17b072d0476017806302390176031805c81831184013405d807a00bc02e809b000a04dc2a180c0826f00bc02e80050cae1c4c90883870aa226d202ec05d0a8614f466a94ec80bb04dc01780050cae00f438d885310aa034c407913705ce538425a85b30d56072c333805d04120e040918021101904de017832d0239030614e8ebd1eca09cc13a80c0823b1c6c42693612a89046632b90d91f65030674f80c11de900be031802e821310243ae40e98136195c48781191109017609491ae805f00bc3759107007900be01e805d005e01ae3329315246e434436b83bd0f4a0ddca5b91bf0e8100be01e802f04be07940ef805d01d248dc0358257245d03a601e80e91d05021607b887c805f01741de80e9007a00bc003405d8bd600f4074805d02120474332809b060e243c9aa821d010a213440a933301ce3d84083947d1736104c5cb4085a32e1c6c38b86f7010904867938e451299047612f811983ca077c332809b060e243c9aa828f017e117428484ed0fb608247904109807a017404d8665035d03d61fa8ebc80bb0174035c0e9000e00f202ec71301d2064432b803d0bd60174196911104be07940ef81a9229e03d41f0836f1b0a01aa07ac25f03be07940d480f509bd01ae32b92070532) (ReplayFast.packedGroup 6 0x195c2ef84a322320824218412b946a05345188111145212d451294ff064504460018147029a28c451a8545022228ac0c58a2d02561b6c27f8a2508123c4a095c1110006051c2a28a2b0dd644c4095418b8e0e303a0a8c671066255ac3554111828e000c2a28873064d000e0a38a35029a28c45198003145649e4088841b145a289433885070322062c0734147828e28cc0018472828f2894511814702a228ac208820b09ca206a105c1511456288c373936b035f21840734191944a05345188a35144e13a41a2851e82a319848b9414d9e9228cc0018fd1145504b633f83f680cb000c51981d900c904ae1d68a2080cb0e9c00184031465000e38980650006019409e83e080cb04b40328a310256064451a412b8e26049409540658032019438980e70006053451a866b06f20aba0a6c713029a28b43878003077e098c9b34065824a1c4c0328a35025605420c5c2b909b64abc0cc895a80cb28840138064800728cc1f0814d145a000c51a870f1211000e0018a32829b039c2e58a3307c2062c9f9884d109620a4865814d146a19e41b9414d81ce172c37990d7043a05342448fd5014a0bc4805418b9466039c2e583e127e6213441481af146a1d84333818a835f28cc9f9884d1052039c2e583e10cf2062e31a828713610546519812d87ba0494510412b946628841d990cf232e199c4258b6f0f6e432c51686d323f63a145184125827a00ba088c52b144904061af815081af2c0421584d88133422c00240938ba20ce4305408d87760faa043c0bb014e02e40dd88bd08cd007600e865d010e02340bf811902010236043865d253e007404c8463011a436c10582511346024a04cc0870cba4a7c00e8fd104a2026406b888102031cac36b910481af00747e880870cba4a7c1289211012719740498f2108f9026632e929f00be23da049c65d1e42087c2414087803a197403e86e921b6124c300841f0dbe1b8436c85dd012623041408183224a15c41cc845b08d2071c2b4407d80fa021c046c65d08c6049480785e70c9a04040c086851e3e4724046408780fa007432e80870132035c6a489d30222472400593270259044632e8cb481af007432e807d01324a7c0438d290efa3b1c32e872b062a4ae436b86c107220ee48e4409982fe4e82043c07d0cba4a7c02f8567274101f632e808708c601f42b3872b0dda017a03ec65d003a021c2318093052a085c22d807d1192035c04c858b22962a0206bc65d0b26472435c873d0725026600e808708c61974464809308b6085c7004093853653246fa40878cba1cac03e865d0daa1b5c36892b10ad6021c0498480810f1b542b592b10da21b5c03e8087012712fc8e483772425021e36a88e9003a197404380d70d81007632e801d01324ae47e8938309a60c2c08882cb058a024c146800123921af2088c0990cba1cac36a88e91fa24e0c269848f257200747a48111051a0adc1c7411186161b5c269865d058e0e4404990eb0d7a12ec1b081f9000a38c204cc01d0cba159c22d80990e561b5c185879307260e5c89580930986137a04cc01d08be116c2b3807f0cba0084006833502221e4c1cb912b06220a3404982cb05b23f44095401da692137489293490ad61b54270818b013200720c5d2b90cba12040d7818b2391137e32e82c7059645841488ba889bb123c031805e851719ac332828a899f06e43c8869d12dd13060318bf2882b105416342898a5215f414444b780c62f9a258c3151501126e087810d17c9125601f8134848f49941234491851a0ee41ca42c18582260a123cc4d1852091c60c85210f7e2652123d265189a3ee4123448b89824532123c6eb21a2091a244c19114610fc633594ac8333011c07b8199025d0646244893909121c3443983f1079e04ec07381910d0e28b42e88667091506461e7865d03221af2245ca33143228921d3c3a7144112267a48a33003211ce9328a2a87e30c54510830b07b90ece1d483ab044e287a1d6d107074d05361ee8a2081970f3c9c4865d07a20532001ca2107ba465c42590cb109a20a440a800501ce0cbc0658003266628ac73794251459032e2e585d1145639bc5164003843a0a74002832f232e214c40e884d10520d340738a2107660ea41d68391050e1ed45188517145a19e4613962d212a032c00143b3a32e212c86586f101ce21248678a310cf2145c5164373a4ee18d4186c3a913a90b5637985470c190946012801104a109ee04a82c682574fa4790403785aa09ec66390c1070a00dc5c680a1273a1c8409586d9197a34e216acd4105aa0dcc69c802f06190dce01b842117190b5616a830d84f6331a16acd41006e2e346a889a51a7a0f541a68981130a34fc16a8d43232e569c3358853064a433c06983b285ab00dc5c6898706e61d841df91db0e1a30441d18afd065e0ddc6b083f11ab509ee031830c82570f5469d8d431302261469f8671006e2e340958d41219e4acc8cb94a304f606cc42982d120e900de0318036825734ec33883d50df233e41c2830707520b5410e812b01e234f2236d11d08c3162442882ef0e85115e80990af0c0e425a22acfc90b290fbe03181328517172c04d8d8d095e0a2a1c7d1c909010cf610e86268293052483842fd82fe384a16ec119000d093e1ad8237096108ce383854c840f093c54141c587de18ca06cc45d238a))) (q (ReplayFast.packedGroup 6 0x240c1424235805e07bc1d087610cce018c7e180e70b9614f438d842d109a20a42d841ef80c609d2071c3b90469006e18a84b100361974360401ba81e0eec1dc927301c607bc2ad91c88017002c00d42b98a8a4b3c2038f9083bb07741e240c180fe030215bc3bf06f2368a150c3e70d520fb213ac3a1012907e60fc839281df02a48d540699aea126c56981151571016e03484c500b5009621a8437004a03ba132c063184909661d18b108477043c088415584ea10c2032c1550a36019462f806304b2013415f823b04c9096628d8c5f0dd617dc282406580ca149a11cc0631be101960aa87f90542018c2a18064842f520c10b8559047105e62c781791321074e17183c682cb05948c340cd819a27bc50581d314250336066825915450ad67a78e6b02b23c6a157c05104190a9632f8fca853f0e6c04a429596d600bc5b8428d8a524ed2142d33301cd09360318c14848f098c742422f86162a020dfc5d7037d08a625a8322841f176492441c38fde4e3206cc65501b104061fc842281ff03fc080419b9b8a0c9a09dc24718c1049e21091b8823b07a415a40a3814e028a067cb5d0d9a114a04ac11d188a02540658c43024e306c61e89a5005d032e0678095188a032c017820f1879032e06580e7012a354409340cf8196039c7de81268197025406580cf20ae3112067c0cf187a032c09380950cca4b6c62387610222150c333871b0386214a067c1271cde30fc0658095024e093482b8287014a3112065c095024e04ec61e80cb188a39bc1268383187d032e093813b187a0254059c307049a09045d940958452025449c8c44812b032c067822f0a36310c0598c3d012a30fc5ff812706a21c6c42980d3109a205434680e726d2066c1a7422f819e08a40598c3d17fe025461f81270d1a039c1a8812729120a4448b9113045e30bc01b84cd29da4e4a114c0b3187a04ee08e80191889047695b8126819f04746238bff0196310c04a8c3f024e245c1a88421187a0a2c07385df0aaa0a4c5b780cf1d4e1b8c36b86dd066a0ccc25586911752249c5cb411d988e2ffc0658c43024e0474073835108420a2c61e411d81962ffc093891704ba0d42065c127012a30fc79580e71e92311409d80372a6a38547e88c3c8167025461f8e6f024d02563018bff0166311c0658c450712212c865809517d64f0c3338127000a327400c8c3c812b049c08e8c430cbe180c06580b3188a0e244268829188e2ffc14280e70452433c3338127122e0cbc1498c9d0f6e4a7461e86df0da61b649f8821d05920d440bd809521650a162e886790c6a0c34867411d8c06032c0598c450712212c865884d1052311c7428229065e0472131c5c90ce2218c4328867102a204417a40cb9272032a114c1270752089a065cc2108562fac30182288167032c0598f491885032e62286f30e2e213440a80b31886049c32f89171cf2108404d8c3d06160b2c2e48019043a032a09dcfd9024d032e1e7870d0be24ccc20480e70d023d4c09d80cb07a2117418840b397fe049c1078c3d0166039c131936b0ff200da131c0b301ce049c4098815100e20dc9ab8ee7089e12bc2768ff88167049c059821d123e206442993f3256e3112107c421024d078e38281e2824f44dc0938c4520ae2fac1078c3f184210ac114c43d1451083e89b8127218231120dfc70723ce17f20a4d39d0291049e9328c3d024a44da075d4ab07d606ec8de40d59e82112479b40999da2205441b8813219619c4742827d22ee27345fa40618ce2528a02ec58900ba421c533809900c1020679c8e551e21018603080630102299c718408180c2017414f84e70102136c2a6408180ba37dc34c85891f7e4cc439881bf01e5018649c805d053e16246fb908721624cc47fa869901aa02fc07581270e1611b47df898b223e036c1b186e71fe601845e080631006449428d90d1049e0a6c52b91f325a2011430984c901020a8c50a8a1727262832040c0811c5a01b2093c05d1bee1a6406a933101e623e2075c0e101ca23e206ac05d0dce16247df8165244606fc43d856e80bb049c02e88f921321624a0484b901aa1b6c368844081ab118434f885080c342c41f7405d8b12422c998858900ba01848238de9110e2a02030c05d00c203540dc806314ce0174998868905de250444380db255501860318b730b12018442840d580c601745b985890e86018636d91ea80bb499402e80d50b1237a453387450e861b6c39881b52662095c002856b00c24604227866700c603ac1c38d2e81d700a41078cc1193203ac40f83fa81ab01742c487430db615ac21c8de900c6299c07180db070e178a02ec22900ba02a405581e701aa098c42892370cca299c176426394ce018c34f8ebd1d8d01760dc8a672662162402e8e69094e21ac0f6405d83720f2c02e422994ce4cc42c480e10452098c0dc888705c20a1402ec8510db60172142c589094e434c2b5426381c216243a187450db60b8c2b584a704c508a614282288503073455d4263a662162445e8e690fca1cc2128cfdf1fae10fc73942258cd6114210fc6192bc1085e4b1957484170e8450d412b8256286a104c14d1409064600e822482570e84095414d80c60e8c0884147873604ae031811188e601960328003829a28c451a8003022228a425a812b145a1c1c5128bb90df60a9488680e70cce) (q (ReplayFast.packedGroup 6 0x281421080e880e339bc014406f8ff204cc04d8884809311ec0cf81a301ee1112000c049073a0004037884d0e2e1bd44728071014a009c000806f109a1c5c37a9197134d01c6039804900c601c2039c06f109a4e3c0004071873623f2037c063012e01bc20280a480df030407a87ff014a01cc03b807100ea489c037806302620e8c14988ad01363baa037c0a500de123a07ac0f500920e74154807700e61ffc91388eb014a0e8c08c889681eb237c1d08298818301241cd8298814b029400080f50182491a07ac44d0091029602483d5014a272c0f7842111e9029600080a5018320ac42782c6814b0294000804907aa0014060819301ea042476c814113a103d607a9265139d03d600080a50182064c03b807502761b0c38b884d0ffe05c407a86670c6d05c6039807713a200744d7887f133504ee03b80750c7103d6000804907aa103a060c07700ea04ea052c0f50dd203040c982c9109a20a4000804900ea05c41ce80a50f7a1caa0b8cfd100ee01d44f0813b8ba218e207ac0c103260b244268829000201241ea800500ee01d44e585d10792486c31d40c18592213402480630276000402483d5000a03047ba800100920f54002832f24b613243ff806300e601dc07a85730aca158c13a40f5800201241ea8fe700090306000804907aa0f240024097849a01260008049012e00bc07a80c1135a266a060c0630dd2030207ac04901ea05c40c4801d109a1ffc000807300ee4fa44d2802f031a26ba0c4c001024a273a0b8c0631fa224a42108776826301cc03b813081eb21340248001012e00bc0b8818901ea108414e87bd13960ef41498b3481eb21340b88189000200bc42590cb00de089c4a489cb13a21bdc1498291050a0ea404d80f4850b1ccc7428284852322e403183a312390a163338d310325089e210817083130004017882900ee01d494a950f1db2064c3338763084227420b8c001005e2134414807700ea05c494a950f1db2064c33392650ec627420b8c17111ea018c9544171800200bc0b890db11e105c61d08063000200bc932891c8263242c9138912812f04f4024c0490fba025c1424109800201dc03a9292812f04c404b8975000201dc03a8171109a212c41490cb031225fc94a8973044e0ea48678e85021106260b8884d10521ffc098809712ea0004037807300ee0cbc0139489222625cc200829112ca491c0c9922712d2255c0c4925a82e3000438b86f512b904c602487dd00020014098821912d104c6000893b0dee00140398077007a1c5c42687ff05fa25942b084d112b9025e0008fd112d20064031890502e2229403780970ca60e8446b927d25161b4c18586831d7a49740478360812f018c48281311fa225a42d0800100e601dc4b983a1248e235c415882f1fb2213c4028957232e489c04b413180020afc162833d12d2006401d88d702e222940378130858b25cc164884d1052491c16542bf857e25cc16282cb92d205c44528421000d0b2600082c780ca1c6a162d333254a491a15fc96702e2229400082bf12d2006401d88d7065e14bc17e925d12fe25941d48e20857f012410c87dc8553018c468429980c6242a142c8a502e30e8c02441098b52064a000c10902e20004084839b12f509d61cd8912849b0e6c1ce88d0846b045401b41ef873a25ca0c6d227131104ee1cd891c8093018c48240018002015409d40018092000446283a3253e24c2000c06f03de08d400089e524fa1b4c3b3865905260632000c23503de0ea400081e900ee01d41de83bb076e0ee44f689510dfa22dc4f58fcf0cbe0c3c36b8415097a023c2e084290d7907be0b8800123220c1c0f7417ba4fa1b5c92e4001849a223c0bd8001049a26e403189310ea609d4908899284eb045429a927e849b018c3a9824b242215220bdc001138a26ac4cb824b0a3601cc82b824d128e1c14a5b857302f509364e39057128e265c125851b00e616040bdc74f1105000608480008093018c3a9400180922794031817b118a00044f6807300ee001c0bf8d63092211644a886fd049a27ac7e792ad0dae382c3c984a50b3509360bf89ed00e601dc03880750d4e19ac45b83a901362d2c1ca85a71db90126031893102f6231403783fd02fe0e8447d8293085e4a745178049227508d6031893103df0e8447d417b874605c603189308003042403183bd107e05ec462817f11d22a649388171072a1d04000811d0c8e26ea0bdc3a3126104ee3a9917282131b9c03180c18ea61caa04bc96512fe01744b340538736093201dc019027a014c01d829d00c650da01dc125050a018c029803b015e0a7400380970742227c42f83a901820e4c197801881830a7401d83a1012a014c0578007012e05cca8488e32871025e26d83fd02fe3abc094913a8077018c0298125053a50dc09283a50742025414e839d2a1200ecaa2405387420aa40f78275046a018c14e876900c60e74483829d0e362154407885301a61c4c00c870d0a5e0f24a448f7502760a640bd80c1095e014c04b81092a89030635582f90b55025e32b847d090a025c06042a9846a0a16031829d1d8d09d629e81ee846b07bc11a853d0e3508d6389802f0742018c11a813b0ec2199c4268853102a20a406986ad04ea335c14293f112421f22142c063005e1d8433383a10e2608d409d885301a60aa4356427581ce) (ReplayFast.packedGroup 6 0x26206cc3a3073e30c40928bfc818b0a2c00b40a38dce1bac0a2854d1c5d02761cd802680eb0ccc7404071aa120e84671406f91121f9c19d84ee80d71fb48184065852e061200fd265003e01bc038801f00d6001c00f88610da2195c888807100ca0ef4a71809d00ea079412b80c506910276a5d874280d701ac00f4071803e01bc00f83bd03d24cbc8c880750b1a01c200fc065003e028c04e83bd088e3d9c0d08d60813b028c793830f129a197c04e80a5877a0b3c9d380a51c89028e031813d00fb00bc6f8401f814601f47fa80d9003e10c415b40d98f92028e017823900fa3fd412183bd2596538c051830280fb0ef403e802f00ca08e438587411f7e12b418380a50b2d01f60329367077e1eac87e82b680eb45541f54065a4ca019403e85a280cb01d4071805d000e01940759265077a538c3e4802f1d46018c2b9859122860fac0e580d881c701d41de94e30f9200bc932806301c649941de94e30f9200bc03180750d2603ac8a18257295637c2075c59303021e1a071c741153237c203ac3bd060e0fac0e594e30f9200bc02e92651dd2018c75180750e821d1454c810880eb0ef4a7180e30d0201d2071c3bd060e0fac05294e30f9220fc932805d00c603ac08e927103e6038c87d81210d3d04760178ee91d46072c2b9811d01b103ae9328063077a538c3e4802f00ba3ba4751830707d6072c96580eb021315cc06cc79d237503467588f9302ba3f72039ce511c8e1cbc726403b8076336c031920a8077018c01d8c25070a01cc1d08ba08077099401480d11aee00bc01d8d6d07422e841bc923904b1034603180d1184900ee132803b1aee03461d08421174100ee01485a100762e841e0801880c30e1400d402780c605ec030816719a20b1c426881502f6382404d8027081217d49b4821d1eca3332013c127199e059c66882c710a6034c426881502f6009c66593cd027e12bc10e86ab266605da013c0632a8a009c030c4211991009e06c834d024e333c2e4806317f2042466882c727e20e8442980d3004e0b5435686ab01a20fd416887b0804f0184669806317f2049c66780d907422dd43348027199904260308cd300c6049c30180d903c65512030c127199e19c42e4895300c6098c1238bf922ee06cc0848cd1058e0b5403083a110a60b6c069813b293d04260938ccf0ce2098c8bb80d900c62fe43018cc308563c4c0a88581021210242578cc516ea4f341a38133039a0df479640d98282036466481890806334206cc42101b1062600280d90032086466441778cce2dbc66641279fa23324093806317f2088c5ba830b043a3be47044127824e05dc00c8cd100c64454704417782ee24e4668417782ee4fc4665412780c62fe40bd830b024e0bda0bdc0632bc905de0318bf927b208bc031895902ee1ce432f954482ef2fe40bb8ccd1e564f620bbd5450c56334c32f8e6f1992172c0bd8cd102ee001410e84f082f72fe437383a303922b920bbce1f19a105c613881be82cf018c95b95448283018c17b8bf88233050408c82c0828304f476340898cc220b2000c001011101660008058827700044ec413980021dea098c001107904ae437801c82131bfc0fb40b78e5a02da081ce29097e4cd45408179229503d671b8734816f02dc95b80e987aa018caf340d980c6551205bd2b700c602dcaf740c18a8a092a05bc1d90011029668d93a6813b1a2c17f86ba81330e6c26a4075877a01d43468102812f11dc23480d905d100260318c3b0132025c67780091b66018c61d83a1176e0da40928da08013018c53d8c3b1ad2002469b84cb012e33bc8608da7116a1bfc215809d0fea14540a1813d1949002605b80a51b3235a41c290c10036369c6d88009091a36b2052c545014902de04b8cee814b062c9b78d691b4e10ac53d809d194a050c15c409d94f614b46b4409987462c9204bc39b00c630ea015c163031e00cc0d5802b073a469a047c41d24a50216366820080e701cc2af9057268e48f4183803f010a4094108826d0585021606d84d680e7415c9a3830703b501c63a28e370b8101be05c83bb02ee2e9a00ec01d0dd6018c08890d104150076031811104b604ac210801d14c601bc5428073152e2a3c0388a9b010a18bc9b14085828e2944031809b003a113c90e808503be072c0388a9b151e13b42578665028e29440378a8500e62a5c0318891011e29e404b8a9d077a48dc0d482670a81025e7e289bd0b5d023e04d921d2546105c4744071828e2944031830f0cbe4d5404d8b5903be048200ec0630222096c095814714a201c454d830f011e0a1c0378a63150a01cc54b8421151e48a441788051aba2a7482f801d14f101c60398a97011e0a1c0958a63028e2944031811100e220ac3ef83a3140a026c328936b151d01c60398a972452543c0388a8e811f051c528812b00c6044418383a326aa2812037c0630222051c528806f041243b4105406f828e294409580630222096c0f4806f133901ce0398a8f00c6044410c820a80e701cc54e814714a2018c088889107420e8c50d8a0500eb0ef40b3829303e6200404783950382095a039c063022201cc32c820a80e71cb42f58073028e2944031811111220e841d18a1b140a0a4c21780b7043a01d404e83a902f501de000809880eb0a4c09c4073828e2944031811111224fa41d083a31436)))) (q (q (ReplayFast.packedGroup 6 0xe8448a841106e9021600e80630002021408090c1160200e402e8acf06ce1be409e8069070a07ac399886701a61ab417880ed04a6135a042c01d000202141c290c100ba018c5678b010df249cc1f683e906ce00e417883a90eb21cca042c001003a018c0804029810a1d5a00ec08d003a005e01e8127002d0076031838500c90006075810700020354060889503d200fc0ce80fd023100060e08379000203fc07e90ef02a6538c05380bb03f1000605b85c1095e0304083801d00c6056c28186db0dbe1b8c009815d02c6070c07980a5000203441388625193e00a20e1c5c1112a11e490841638db652da0adc0b70b82041c92080d4800300042c080a481a303440ad8e5f02ae39c20adc107087e058c15a41519d820dfc73240b7816e0de45c540b7820e02dc28186e30db60544060801d02b616d40e181571f1a3e6c21d8f9483873f847eb843b1fbd02de08380c1003a056c03180b701a9056e28285c50b7e437c5ea815a838307a406ac0c100c61fe408140a581aa043405241b38a4a1142067c5290afa0eac06741af8f360f9426341ad80c6300a0d4c54d04661c820d0c49f2429017e0c1805e8327154c2cf40098ada00220c6c56f001106262b88008830b116c004418388c600220c0c181001105fe232800882fb162c004417b8b2600220bcc591001104ee0c18008826f05fc004412b81d631b2045c39b01150496075821a81c7038c0c2411f866a04da08dc789001100be1d5837a800300040174119800204aa00ec001003900a6000802882070004156410180022b32079c001168503560008c64814b00045a340178002005c93280a4815b05f4004401389b60022000c03d24ca00040318013027a5032038d2af0011004e01e8012803f15ac0044013824a004a00cc2e50011004e03185eb00020b1c42687e90026551400c82bd001100661978118802700642f5800100c63b1c038852b0026007c00480ad011a52241e48371010618fc9c440198032018c763807101aa08f400440d580c644dc00c80ad291a238a056d437232e17ac038885d065e0002032c24b018207a499780b724da45f4056849500ca0b8407940a5807a029205fd3a9001102965e58063189d01b682590450aae3e9a032c5c10a8a017403686cf14ae018c38e90f323c612a41ff939f01aa0ac4088893902a201945678069014a046c1d58385039902960e3838b11cd01b68d4802302f5019619488e9273e06b40ce405d831a01747aa8545014a01942db806300da125452b840d23e101b67aa80650b6e01260318049011901767aa8545014a470403285b70b1a163c02e8063017e0634036804922e502463f884450bb203e2036c09108fe068c245939f0cae43c2032d2650e0a52dc3828103273a422c4a793ff0e0a1d0c0528f550a8a00f402e8063031214c48e085c102f20dbc8ef804504d6186c032811f00da3fd465392d3053638b488f82a2808b011413f8101027506267aa93ff0e0a1d0c052854500c6064c2e081e704be0624969803f0cee295a0c9c03d05d90626734951308fd02960528f550a8a018c09985b5129e1c143a185bb079a4c7c07940a59eaa16ec052808d08f2068a052c0631eaa00f438285b50e864ffc0c4894f014a3b1a0c6c03d0e0a018c9af8ec683130ef435a405180a2470c33282d281ab0354727417ba3c6295a0bbc39f014505a623a808c8137026c1498f651d7a0974255823f05f644ec04f40a380c62fec1d0803d16ed0196051806482cf028c157415d814638d20a8c0a306950516051887a8283028c93e413f81463e2a09dc0a30419049e05188608243028c0e4411d81463fca084c0a30c2903e605180f8820b028c98240eb814647ea074c0a305ad038e05182128197028c372407d8e0640da017cc2b021a2c5a00fd327020a4842000c0190001001605188a704190006051800100c6001493e940c8003000401e807d005e2a1c00f80cb109a1fa41d08a15171e1db45cf407d80aa00bc01e8001003e1c4c03e8009124a0e8414a8a150a86431c42587f302ea2e7a03ec055005e00f403e82dd1be1032e8a08168816f028c39581e9009101f602a803d01461cac26d807d11d207a40bf95f8811b028c3954001814600bc00f805507aa24645f68c510dee023462680b70e2a214c42580d32196032c14e800124fa039a065c02f00aa2fb437b808d189a02dc38a885301a6007c62880e3019612d41f8955d0d56039c6248667191a45fc00440e381460154046802f189a007c62880e303d21d7c0d740e380aa01f2046c055005e03645aa80e301460c5402a801f18a20e94562872b03d2464404683a90772217c2b985c1097a0e2c88d40e396aa02841d28007158903660518fce816f150c08840a181463c0a004d265014602dc0508ce7220e002205bc0a300120154868910724ca1f62059c4cb03861db2050c0a321a203a204cc0a3220d00f605190d08013018c00483a308d600f42108c30807b00241d1803d18724adc235403d8bd60362004c46b1582026401e8b2301662c6c00490c11639002605b8009014233e459083a9048d00f6071846b007a2c6c0758219163d03ae23580e3007a2c6c60d8b211582026400f800915ae1bdc1cd88ab053a569c3358325219e1c5c0d983af10a6034c09d954c81c72b0409e809881b303645608b1b024a) (q (ReplayFast.packedGroup 6 0x8269ce801684033d5400b41fba6de005a0fcd1e1002d07de393801683e71c7c00b41f18e3a005a0f7c707002d07b6382801683d7000467941e980022bba0f3c00110f1028e00080a2804f000401341e580022aea0f1c0011a0107860008cf083bf000418d41dd80020f4a0edc00103d9076600081f083a3000452441cf800227d20e4c001149d071e0008a468387000452641c18002294a0dfc001180506f60008c068377000460541b58002343a0d9c001149506c60008cfc83370004684418b80022f8a0c1c00118e905fe390801682e300045be41598002282a0a9c001170504760008b808237000463c411380023412085c0011a190406000897c816f000467d40ad8a8a005a04ec0010361020600b827702e101fe00b826f04e606fa02cc001013900d6000823080230004930400d80024862004c063012a005c832837d006a04440578539015a07f40048f970b8a16f40f3800d1e7a056475b90e5002a00448f18260801b20cc03f40098002005c080906506fa00d45f180ad03fa044400485c1092a07749cf91e307b20d02004c01720ca0df40568101006a07f425b80af075204442db8009010200342c080ec801b042c08985b7039641947cc81591d72477c6bf82711be64004808840b00b100262db81cb11fe4e7c0ca9609084e0e4c006804f0dc61b8491a800917da16042088df281033cfc040858121e602da056c01700020404832837d096e2f8c01a8111026602b455c806901a6073c78e85b722ca008c0404101802e00048328111006a0eac1be80a30286034c7cd40ed826e03b2069cb8b22e21702057c001004e0eac5f240ad8002044409980bd0a723cf4087806907560a0201ac0af0069007600b837d23022e2c00e4035802e00048328133015a04441be872d01a643bc3cd920d03ba09e401f827704e2005401a8f410222043c7038068806b3c447b58ed31ebe3d8c7c3810f03f6104401a40d3802e41940998111015a14e41be8f33021e01a455f81431efe00a48c081532b6a160408040afa0f2005c0009065022202b429c811b0e3a0df4396879b07ca02bc06985c11342078473482eb02fe047493082cd08ae05cc09b8d5f007505fe00080170e5a41941be83e502221b8c18e838b192e002421b845717de45bc01d40d380020f943cd81c70b6e104c069811f1351046e00b906506fa1cb483b85bd06ba1d54069c00107ca0f7a05ec0fb157902b600b906502220df45f28c0d028603ec2968abd005215cc2c085c1015a06f47cd408f981a160c1bd4075817602ac05e849f011d001e0008075000d03462e6807e8173000400981370236062405c80d1094a472c069417780c600047c040c7873e005c00080c7181601740f880170222017404a81d11272000400b80a302221c145f1866d02863d5a063c017018e151469a800102ee005c00080c7031603dc2a2819b073e301c6018c010ce210ac2e4860b0c2220442b9883924d616f2063c09502fe06d41cf80010a4a15f460384b5018e06cc2d582251806199c40580e71c961ffc0c141b58002044415988092196305c3338db92499060e22790b70305064e00091650376064a0bfc00102ed008e8d890f3086200441ff90e70046007a0a8c37d002d04f6000822c821b24e400b40fb80020e7c01340018002005a07bc6f90df600ea026c3a1141d0006026824b00021522063c4b50611030611a809480ab16042bc8b0c809b005c1c287f9002e013402a847522e5018626285e280ab031c060801702fe01540308d2c8183005c063804d218204f420d817f00aa0d0c00b824b009a13f40bf8055018244d407b81510e0a19b404a8b9d16d203ec55540f7881205444768bbb178601dc5b440c7818e03da07dc14314e5031e00b80610496015402684fd02fe03041ea8f3101f6031c08681510129031e00b939d018e054625a906481f70e941d08aca81ef01540bf834281bb0dac00b408fa29204a2026c017070a05441f6801726be1b6c189804d06aa0372026c01726be1b6c281801706024d7c36e905701ee205c1c290c102fe0154777800f01f6153c0268237011e51920a8c01726be1b740bf80c102a20f8c695839282a3005c0bf80c10f2243041c29057054225ba07bc01721820e1482b817f01820c1c2af84cf2479008e879843101e6008c07b40f382a23eb422480f282ff005c0608120819f30a46038c63019e2fca0bed347002d05d62628c6b2076112481f41638a52148c01b407f802e1c7c383805a80f701ec03f415d838e064a0adc013030611540a4c1830253004c00f40b981724512091c523065605d208cc4cb0df61f1a052c5730159005e03180170149040e22182691e5901b6036844905bd04060be800881ff04dc00440f7836a2f3a079cfaf2156155c852407f80fe0622076ce7f001103565cd893480eb538409b8013031201d4094817f024501e603c831681a70aec0cf40d1872e0e540e389be816f04dc0c640a781ee2f3a00ed5b50011000600e800100c6029601e810280cb3c3c71f84431e2100061c28063000201940464085887e3f043b28f72800303041c280630002006e0998f308003000400e806302020e1400d801d00c60004080805d159e4304580838506ce00e404283a9247a38b48b983e705e21ab441b8839102a204405293790caa0522052c5c91da2) (ReplayFast.packedGroup 6 0x98c3708e1680e719e43388667073601cc0f18db902e101ce07581b50432054a038c5350181000e040800280db01fc001401d803a000a035c78b000501a6138800280cf07c4001406584f2000a02ac2770005013e027806300aa06544c7405589f601540c4846f2421015613685cd03f61274027805500ca08c4090406582ba44ca02ac1d9032608c2028c0990415008e093802280972f5c7274023800605440fc8055045e076400b806b04ce07bc116805300ce47048e191df046616dc011826b01a601a4540950100a2012c12a405180c6019402888a280d3000c0f781f900aa0764116805304ce08cc2db8023002e08bc13780e10c4618940ed8c090dbe17840438c0480cb000c00b815100c62a04350803d02660a6c0348049029e3d04032942717ae01ca035c1b903b901a609987a71c5a3cd2033c00303f201540ec8267046616dc011822f14ae09c48c480db0d36069202ac03d00a6018c04c40538cc2010a01bc11107ba00da021c35b04c900de1d08158806b05cc147813680671a5c254820c806308342508124804b1284106401b8146097410d8304800704342dc817d003600cc12080eb000600d401285e301de00c2012c01b006609040758025086e0274141403583ee000c2a480330036010c01f80df011100ce00d80330bf61b640bf40338036189c00180630cc6092a018c02d12dd00be03182348037018c0be8031006a03ac00d80a30076090c123839b073a104425b890d00ed006e001803101d600d40be80f700c600cc14f803303ee146c2be801b045210ac3e2851108221fec658886928e5006e0fb851b0036372465684b5005d006e0fb851b00c6104400d839b03c900ce0fb851b006600dc0cd81b10822006a01bc57d045210ac01b81e2806707ac01981e0806f10443e24035800600d4018803700a6015401380630831015601380630756016404784af054a4e92029c031006a000c01b817d03ee018c28d813d00a608a411f404d80c6094a01ac04d006a00c40be800300aa019c05181b30392071c215822080cf00d40a3405580c600d4088839b03a1013602a8063006a0444018817d000609d47e3804d00ce41840e2404d80c60444836857d01b20132033d1f120b210ac830821a80ab000c11e403583ee00c4396817d0006018c02a81f5001a10dc03380350a6245d432d4035a0ca07dc0fa84370e5a00d408180eb02be01a48ef82850ff901a6797844b0e5e3a82033c00304c2197491b817e80ab3f1c29f8067112600c4396800321be01c4212803f00d23b3c7868f79031e068c02a40698a7e019c44981571e61019e0be853f0786419482c81f708763dec7e3904d02ae13f47984031841200c2030c0eb019e359a018c03107360184018817d0006018c5fb811102ee018c0eb8c2d0856050c7b98f4d03ea10da030c031028e00c40be8063242e00c40be803b073603ac031800303ee2fbc12f81e502863d340b290648063028c0188209038100ce0fb851b082201aa018c0310412046a018c06302fa000c0a1803104b23dcc21581bf074604840f4403180c6050c08580b70376044c18f85c9042e02cc01380130856007c7b9402d81ca077a00dd2852061000e0d48061002e000c1e1843704b605d4748400383ee02b403180310036005c03085a10066019c034800301ae3a5481e802d042609a47e08765022e03ea034c06303ee02b40188133002e0a9c225821304d1019e019801b00c200c40fb80ad002e018c7b98f6f01ae084c13482a6806707dc05680630062006c03080670062005c2d08f73007e40f47788213006609a47e08157031e069c0614067960210ac03380a28037018c0fb80ad0062006a030c06303ee02b40188133002e3cc4024cacf00d20eac0e681ad0476009a018c135006207dc03085bb009207da018c1a9026a061c036827d02fe1b646cb865b097e07dc32d85b507e616840cb8e9f0062021213ecc6b23e217020cbc0171c563dc4821904b0a1a0e0401d8a6b04fa29b20c6c25b086d01b60fb85bb20ca16dc09a828b032e196c879806d03190a2e0fb85bb026a176c32d413583ee00fc05680630516477c09a428b83ee06a41e1803f015a018c09a85bb20ca0a1482641a983ee02b40d4428588764162030c1f7015a06a4030405380a6009a140c39b098109d61cd81c682bb096c0ae419b833612d40f541e5812a12d462a400d8426003200fd0f323e2007a063c0c703c909ce2ba858102ed09b600b823d8242076204cc099047909ae0f78802819f0e6c05140018002033a0d7c001035d06b60008280813700040d6405d8002026a00bc05d002d074e0e980168117000404541c58002071207ac0f5002d09a6000920c84cf00048e841658002059400b426593ce005a066c0010199098e00084b284c300041eb412d825a005a12fc0010865057e000815e824b049400b425d80020f6a04fc001013d096e00083e484b319dc00b41cd8002073202bc00100ad095e000954484a700048ee424d80021572125c0010ed1091e00092c2848700048ec423f800236d211ec001281908e600085a4846f00044db423580020b9a119c00122c9081e000820684631fdc00b422f80023fb2116cc0f002d089e0008b2e844b000424c421b8002281a109c0010f3507d600081f484230004a1b420da7fe005a105c0011d8d))) (q (ReplayFast.packedGroup 6 0x305401d8143049240c421f816e80370d348b8801b01460e7401e8b4e8037050c00b400d802a0d340058095003600341308001096a41e200dc005012a00541a680090016006c0eb8fcd035e04847f084b50071006e0028487012a009c0dd80a30a3a055c4184015807a005200cc005015e3072004c03d00c60024028401380c604340c5814301450026031800b0422004c017810d0032002401280e7003614e40104025800a12bc5de86550c4e010c02a831900b6012c033939f0121008600d80572ae60eac43187e9073e4ca41ce88d3169e2a7c1278143014a00a200dc00504ad0026002800b002600bc086801900361684004802501ce00140108256804b002c5de86550bb2010c04b4021873a2d245a78dbf2ae5006e0028095090e12d4927880b10121fa4865839d16922d345af9573065a13d200cc0050026002c0dd8027021a062c05181430246007400b8053037d005e301801f08563e949798f94802704340098337007a015a00ac10d00ad004e002800b063e0e6c01380130202028c0a187030996148c45a878d0f9e1fd40b5816d264a01f428985150356032416d849702721f5c1da401380261f9c002839b004e4c8c0514013800a1bf41cd8027063e1f343f98013014604640a1932500fa132c45a851307620ebc10185150f1a1614302816b02da03240984013800a0e6c008c539004d003e08a80588017001410080170a91001e1cd81ce800b003c6d5808700163c6400281ef00c6001c1228503227603a4010800f24f200f40b3803f00ca032c2ef801501520a6c00980690c06013c03f400f8032021c0058503000a07bc93c803d02ce003c003822d009e0d0411c8011019a088c8018fff088639f200cc0870016140c00281ef24f200f478c81f300c6001c12293e9236202c4055809d2276005408480448027001c00281ef045a01ba007c02b0017001c00281ef03e6018c11684fd001e263c020801314ae0064053800b24260514094400b8032013c00281ef03e613f40038063001e263c020801304a2295c04388a70332002c11680f519ca09fc01e808300dd0066003800500c607bc0f9800f131e010427e801314ae0664777822d1c7a197409681910905004e0078063000e3bbc879843123c604a405d80a68023001c00281ef00c608b4045400f800a07bc043800f066a03e42ef87f90209003e00281ef03e602340318007001e13f4116804f00d604bc02080470022055452b8251002603bc6a9803d0cae033414d82a28027023400281ef010e036435986531b6e0412008c007000a07bc031812f00823bbc11680bb0026437403a8025094236dc0084013800a018c00381ef03e63bbc27e822d14ae43cc01991e301e6004a003c00503de0222002c04f000a02b403980870b9a13fa002c005003201940034019810e224c86f8502800f001402a803f000e10dc09080190036071437f842b1ffe3bfc81a82ab019a390c16180d9049a0a1c1038669012500660028055007e001c21b8063009e3f847ef8fbb1f6a3b840348fb70d8e10ac0304007800a021c0558364800b001c00c8067000a04fc63590f3098a47c421b833501e602ec0908bce800b00b400c800514ae13f40a5402d80c60212002c01900ce03ac00380871c7a03bc0d0803d005a017c08680e3006209fc107800480bf048400c8007009e00ac27e80768057021c2e685028033021c06884fe800f01e4094814500f601e40948439000e013c52b86450682016c27e801b038a10ac238802b00320524092402b9e823ab40158efc8033016c03c81290872013c1a08007044a006407e8a5709fa0ac4322822713f6071400f801b085601ec031804b031e056c02f8471067d01ee03c8185025101e6003804f00f212a403a8179095a0d0400d8225038a10ac00f90a280f3001c03c813b030208142ce91f12332021c0f6810d01c603ac003807b009e00f4a3d800504fe074c06e862d02560d041c6801b038a0934215873680f3021c0c48439011a05142378a56800f013c043921101fe001c09b80b9033e03540bd817900f1013e047804f015a0482027c087009d023e043808f009f13fc0278500811f02b40ec408b86da031a044c22d024100460868010804b068401240878db607cc27c80630296021601e8050810314b4616407f9dc23edc7dd86c71f6901de2128251003609cc84f908f087e3b02009c01321e604a425490f308a901ce05685c480df0a8c066401f80e6007c08686710502018c086801f0cce01ba039c01f0ce2199c0868063030601be6dc8056803f018c037801f0ce206f433c80a101cd01be33386710cf2007c031834d0e5a039c0378db90cb2022c495880105261edc08f86e1214e027c170827a80df03ac11a401f873601fc30380730b920c7c1a686f90c0601bc3978353003e21043fa85190145007e26480a309a2007c7ca8b8b213d01be1cd807300ee1f3c43186f9063e172404080270146172418f86f909960c8408c806e810344e41ac80a3264a463c28585811a9e004c20484ff015a071a03bc39b074201cc1a686790ce21cb43338815123e087403b8db9010101de0da807702a501fe1cd80730742172418f86790ce21be433380a30856183c412821506ae01f403f80a103850206050811c80ff0ea40da880102a501ce1d0807280ef03c440087b70526) (q (ReplayFast.packedGroup 4 0x16000804c800700040318111000e0534000c063000a000400780088003000c004800b00220434002801b012a0ea4083804900320004009800d185a0eac051400d812a132c00681bb0afa12d4146400d812a075c006821f03ea472c076401397ee062c5f381d7051200d407383950526542a008c015000a000c004800b069a01240fe8011002630b40a1801718b2007421581b71f2a16ec1e184c503fd007613e842b1f29005e002800b002630b41a68003001201240468019020e008c0d180bf12f215cc05a4013800a002c001834d001201240fe8019020e0eac0518013002e026c011822b017d004604083ab000a004200dc00500e2058c606400d83ae087c05f4003800a00540058009020e007c00d80210286000c01c8c630052160405f4003800a007c00d800b0012041c0018acf03760e744ce8b5e8007001400a80210286003400f801b0012041c01485730b0200742e08017017e02f4580810f035a000c9bc841102d23e32001c005020e000c737806d02c20bcc7164021800a007c00d8009020e30340878abf004203f40ce4021800a1254158401f800a14e42968c0c803700541a691710046002c00d8c59185a050c2158f83031a3e5200dc0150046006c00f81d5028208da00dc0050dfa008c0e5873310c621943f4878f0036) (ReplayFast.packedGroup 1 0x3ac00184210002018c01b40038002018c01b80050002001c0e8800303ce002c0e0805d018a070a003c001028d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38828 : (runProg 6 (evenMask 217) (s38828,get4 s38828 0) p38828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38828 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7558,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4747 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5346,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),Z6222,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z247,(R Z4022 u76 76),Z7800,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4885 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5467,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2853,(R (R Z6816 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z428 65),Z4261,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),Z5016,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2185 u110 110),Z5640,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3033 57),Z7021,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4561,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1433,Z5243,Z1433,Z1433⟩,⟨Z2413,(R Z5807 u107 107),Z2413,Z2413⟩,⟨Z3413,Z7261,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7645 u28 28),(R u65 Z31 65)⟩,⟨Z873,(R Z4786 u76 76),Z873,Z873⟩,⟨Z1758,(R Z5383 u107 107),Z1758,Z1758⟩,⟨(R Z2661 u116 116),(R (R Z6622 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4062,Z7831,(R u7 Z317 7)⟩,⟨(R u30 Z1078 30),Z4922,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2013 71),Z5485,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2875,(R Z6847 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z472,Z4296,Z472,Z472⟩,⟨(R u57 Z1250 57),Z5033,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2245,(R Z5756 u107 107),Z2245,Z2245⟩,⟨(R (R Z3119 u116 116) u128 128),Z7079,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4610 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5280 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,Z5827,Z2454,Z2454⟩,⟨Z3469,(R (R Z7288 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R Z4828 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1823 36),Z5399,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2755,Z6733,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z335 7),Z4110,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,Z4944,Z1121,Z1121⟩,⟨(R u102 Z2071 102),Z5506,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z6881 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z499,(R Z4334 u107 107),Z499,Z499⟩,⟨Z1322,Z5053,Z1322,Z1322⟩,⟨Z2261,Z5772,Z2261,Z2261⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7165 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1588,Z5296,Z1588,Z1588⟩,⟨(R (R Z2504 u110 110) u128 128),Z5848,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3545,(R Z7446 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R Z7759 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z4865 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1903 102),Z5415,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6762 u52 52) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4217 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z4963,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5623 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R (R Z6944 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,Z4437,Z555,Z555⟩,⟨Z1373,Z5209,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5790 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7211,Z3351,Z3351⟩⟩,⟨⟨Z788,Z4711,Z788,Z788⟩,⟨Z1638,Z5312,Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z5868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7481 u52 52) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4768 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨Z2633,Z6266,Z2633,Z2633⟩⟩,⟨⟨(R Z272 u38 38),(R Z4031 u76 76),(R (R Z7810 u52 52) u116 116),(R Z272 u38 38)⟩,⟨Z1027,(R Z4889 u76 76),Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z5471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,(R Z6829 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z443,Z4274,Z443,Z443⟩,⟨(R u84 Z1220 84),Z5020,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2198,Z5644,Z2198,Z2198⟩,⟨(R u121 Z3048 121),Z7038,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4567,Z653,Z653⟩,⟨(R u93 Z1484 93),(R Z5268 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2430,(R Z5812 u107 107),Z2430,Z2430⟩,⟨Z3425,Z7268,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3803,(R Z7689 u28 28),Z35⟩,⟨(R Z885 u20 20),(R Z4792 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1771 36),(R Z5387 u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,(R (R Z6646 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R Z4086 u107 107),(R (R Z7844 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u30 Z1087 30),Z4929,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2021 71),Z5490,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,(R (R Z6861 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z484,Z4303,Z484,Z484⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5037,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2249,(R Z5760 u107 107),Z2249,Z2249⟩,⟨(R u126 Z3204 126),Z7107,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4622,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5284 u107 107),Z1553,Z1553⟩,⟨Z2472,Z5832,Z2472,Z2472⟩,⟨Z3489,(R Z7358 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7744 u28 28),(R u65 Z67 65)⟩,⟨Z907,(R Z4832 u76 76),Z907,Z907⟩,⟨(R u36 Z1831 36),Z5403,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2766 u125 125),Z6743,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),Z4948,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,Z4347,Z515,Z515⟩,⟨(R Z1339 u94 94),Z5193,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5777,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩,⟨⟨Z754,Z4675,Z754,Z754⟩,⟨(R u93 Z1592 93),Z5300,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2509 57),Z5854,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3560,(R Z7452 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z4869 u76 76) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1951 102),(R Z5434 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2826,(R Z6783 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4222,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z4983,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z5628,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6976,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z564,Z4447,Z564,Z564⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨Z2339,(R Z5795 u107 107),Z2339,Z2339⟩,⟨Z3357,Z7227,Z3357,Z3357⟩⟩,⟨⟨Z800,Z4722,Z800,Z800⟩,⟨(R (R Z1655 u94 94) u128 128),Z5319,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2556,Z5958,Z2556,Z2556⟩,⟨Z3708,(R (R Z7488 u52 52) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7624,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4776 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1726 36),Z5375,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2639,(R (R Z6394 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u102 Z288 102),(R Z4044 u76 76),(R (R Z7817 u52 52) u116 116),(R u102 Z288 102)⟩,⟨(R u93 Z1054 93),(R Z4893 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),(R Z5475 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R Z6839 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z454,Z4281,Z454,Z454⟩,⟨Z1224,(R Z5024 u107 107),Z1224,Z1224⟩,⟨Z2210,Z5648,Z2210,Z2210⟩,⟨(R Z3069 u107 107),Z7048,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u30 Z664 30),Z4575,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5272,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,Z5817,Z2441,Z2441⟩,⟨Z3437,Z7274,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z7708,(R u1 Z39 1)⟩,⟨(R Z890 u20 20),(R Z4796 u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5391,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2738,Z6706,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),Z4094,(R (R Z7849 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1103,Z4933,Z1103,Z1103⟩,⟨(R u36 Z2036 36),Z5496,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6866,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4307,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1277 121),Z5041,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),Z5764,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1572,Z5288,Z1572,Z1572⟩,⟨(R Z2479 u64 64),Z5836,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3498,Z7392,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨Z915,(R Z4836 u76 76),Z915,Z915⟩,⟨Z1885,Z5407,Z1885,Z1885⟩,⟨(R Z2771 u125 125),Z6747,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4191,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z4953,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5615,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z6909,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4363,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1355,Z5200,Z1355,Z1355⟩,⟨(R (R Z2294 u76 76) u100 100),Z5782,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3325,Z7197,Z3325,Z3325⟩⟩,⟨⟨Z771,Z4691,Z771,Z771⟩,⟨Z1598,Z5304,Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z5858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7463,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3986 u76 76),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z4875 u76 76) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1957 102),Z5438,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2830,Z6790,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z402 1),Z4231,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,Z4987,Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z5632,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3019 57),(R Z6994 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4453,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5799 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,(R Z7249 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z807 u76 76),(R Z4735 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),Z5323,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6074,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3715,(R (R Z7520 u52 52) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7628 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4781 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z5379,Z1746,Z1746⟩,⟨Z2657,Z6586,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z292 102),Z4057,Z7826,(R u102 Z292 102)⟩,⟨(R u93 Z1067 93),(R Z4900 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),(R Z5479 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,(R Z6843 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z460,Z4289,Z460,Z460⟩,⟨Z1228,Z5029,Z1228,Z1228⟩,⟨Z2215,Z5652,Z2215,Z2215⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R Z4598 u107 107),Z683,Z683⟩,⟨(R (R u93 Z1499 93) u125 125),Z5276,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2450 u107 107),Z5822,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3446,Z7284,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R (R Z7732 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z895,(R Z4803 u76 76),Z895,Z895⟩,⟨(R Z1817 u107 107),Z5395,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6724,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,Z4937,Z1109,Z1109⟩,⟨(R u102 Z2058 102),Z5501,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6875,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),Z4318,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u30 Z1293 30),Z5047,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u36 Z2257 36),Z5768,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3255,Z7153,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z739 71),Z4643,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1581 93),Z5292,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2489,Z5842,Z2489,Z2489⟩,⟨Z3519,Z7440,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z4861 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1898 102),Z5411,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4204,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z4959,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z5619 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2955 121),Z6925,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4432,Z548,Z548⟩,⟨(R Z1364 u28 28),Z5204,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z5786,Z2313,Z2313⟩,⟨Z3335,Z7203,Z3335,Z3335⟩⟩,⟨⟨Z779,Z4703,Z779,Z779⟩,⟨(R u30 Z1609 30),Z5308,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2538 121),Z5862,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4000 u76 76),(R (R Z7789 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4881 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1966 102),Z5442,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2836,Z6799,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),Z4246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R Z5012 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2166,Z5636,Z2166,Z2166⟩,⟨(R u57 Z3029 57),Z7012,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z629,Z4462,Z629,Z629⟩,⟨(R u84 Z1425 84),Z5239,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,(R Z5803 u107 107),Z2404,Z2404⟩,⟨Z3386,(R Z7254 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z811,(R (R Z4742 u76 76) u107 107),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5342,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),(R (R Z6162 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3721,Z7541,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R (R Z7559 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4748 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5347,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z6226 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z268,(R Z4023 u76 76),(R (R Z7801 u52 52) u116 116),Z268⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4886 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5468,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2854,Z6818,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z430 65),Z4262,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),Z5017,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2187 u110 110),Z5641,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3034 57),(R (R Z7029 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4562,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1435 84),Z5244,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2415,(R Z5808 u107 107),Z2415,Z2415⟩,⟨Z3415,(R (R Z7263 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7648 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R Z4789 u76 76),Z882,Z882⟩,⟨(R Z1762 u100 100),(R Z5384 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2662 u116 116),Z6634,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4070,(R (R Z7832 u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1079,Z4924,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5486,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2876,Z6853,Z2876,Z2876⟩⟩,⟨⟨Z473,Z4298,Z473,Z473⟩,⟨(R u57 Z1251 57),Z5034,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2246,(R Z5757 u107 107),Z2246,Z2246⟩,⟨(R Z3120 u128 128),(R (R Z7080 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4612 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5281 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,Z5828,Z2459,Z2459⟩,⟨Z3470,(R (R Z7290 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R (R Z4829 u76 76) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1825 36),Z5400,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2757,Z6737,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),Z4114,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),Z4945,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z2072 102),(R Z5608 u107 107),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2939 57),(R (R Z6883 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,Z4338,Z503,Z503⟩,⟨Z1328,Z5054,Z1328,Z1328⟩,⟨(R u36 Z2262 36),Z5773,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7168 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1589,Z5297,Z1589,Z1589⟩,⟨(R Z2505 u128 128),Z5849,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3546,(R Z7449 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R Z7760 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z4866 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1905 102),Z5416,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2816 126),(R Z6769 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4218 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z4965,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z5624 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6950,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,Z4438,Z557,Z557⟩,⟨Z1374,Z5212,Z1374,Z1374⟩,⟨(R Z2321 u61 61),(R Z5792 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7222,Z3352,Z3352⟩⟩,⟨⟨Z794,Z4714,Z794,Z794⟩,⟨Z1640,Z5314,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z5869,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7483,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7607,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4771 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1714 36),Z5351,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2634 u52 52),Z6270,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z285,(R Z4038 u76 76),Z7812,Z285⟩,⟨(R Z1044 u29 29),(R Z4890 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1984 7),Z5472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,Z6832,Z2860,Z2860⟩⟩,⟨⟨Z444,Z4275,Z444,Z444⟩,⟨(R u84 Z1221 84),(R Z5021 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2202,Z5645,Z2202,Z2202⟩,⟨(R u121 Z3055 121),Z7042,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4571,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1485 93),Z5269,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2431,(R Z5813 u107 107),Z2431,Z2431⟩,⟨Z3428,Z7269,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R Z7690 u28 28),(R u1 Z36 1)⟩,⟨(R Z886 u20 20),(R Z4793 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1773 36),(R Z5388 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2719,Z6674,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4089,(R (R Z7846 u52 52) u116 116),(R u71 Z322 71)⟩,⟨Z1088,Z4930,Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5493,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6863,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z485,Z4304,Z485,Z485⟩,⟨(R u121 Z1270 121),Z5038,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2250 36),Z5761,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7128 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4623,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,Z5285,Z1560,Z1560⟩,⟨(R (R Z2475 u46 46) u64 64),Z5833,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3491,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7745 u28 28),(R u65 Z68 65)⟩,⟨Z908,(R Z4833 u76 76),Z908,Z908⟩,⟨(R u36 Z1833 36),Z5404,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2767 u125 125),Z6744,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z4949,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z5612,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨(R Z1340 u94 94),Z5195,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5778,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4679,Z758,Z758⟩,⟨(R u93 Z1594 93),Z5301,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2512 57),Z5855,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7458,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3895 u76 76),(R Z7765 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R (R Z4870 u76 76) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1953 102),Z5435,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2827,Z6785,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z395 1),Z4223,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),Z4984,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z5629,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6980 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4448,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5796 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨Z804,Z4723,Z804,Z804⟩,⟨(R (R Z1656 u94 94) u128 128),Z5320,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,(R (R Z6022 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3710,Z7503,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R (R Z7625 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4777 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,Z5376,Z1732,Z1732⟩,⟨Z2652,Z6438,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z289 102),(R Z4046 u76 76),(R (R Z7821 u52 52) u116 116),(R u102 Z289 102)⟩,⟨(R u93 Z1058 93),(R Z4896 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1992 7),(R Z5476 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2865,(R Z6840 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z455,Z4283,Z455,Z455⟩,⟨(R u84 Z1225 84),(R Z5025 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2212,Z5649,Z2212,Z2212⟩,⟨Z3071,Z7049,Z3071,Z3071⟩⟩,⟨⟨(R Z674 u46 46),Z4583,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5273,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2443,Z5819,Z2443,Z2443⟩,⟨Z3439,Z7275,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7710 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4797 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),Z5392,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6717,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4095,Z7850,(R u71 Z327 71)⟩,⟨Z1105,Z4934,Z1105,Z1105⟩,⟨Z2038,Z5497,Z2038,Z2038⟩,⟨Z2907,(R (R Z6867 u52 52) u116 116),Z2907,Z2907⟩⟩,⟨⟨(R Z489 u76 76),Z4309,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5043,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2254,Z5765,Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),Z7140,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4634,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u29 29),Z5289,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5837,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3500,Z7407,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R Z7749 u28 28),Z88⟩,⟨Z917,(R Z4837 u76 76),Z917,Z917⟩,⟨Z1888,Z5408,Z1888,Z1888⟩,⟨(R u126 Z2800 126),Z6749,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4192,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z4956,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z5616,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),Z6912,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4429,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨Z3326,Z7198,Z3326,Z3326⟩⟩,⟨⟨Z774,Z4695,Z774,Z774⟩,⟨Z1604,Z5305,Z1604,Z1604⟩,⟨(R u57 Z2524 57),Z5859,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z7464,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3988 u76 76),(R (R Z7774 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4876 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1960 102),Z5439,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2832,(R (R Z6791 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z404 1),Z4235,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1197,Z4988,Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),Z5633,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6997 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4455,Z599,Z599⟩,⟨Z1421,Z5221,Z1421,Z1421⟩,⟨Z2401,(R Z5800 u107 107),Z2401,Z2401⟩,⟨Z3382,(R Z7250 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z808,(R Z4736 u76 76),Z808,Z808⟩,⟨(R u1 Z1672 1),Z5324,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6138,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,(R Z7527 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,(R (R Z7632 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z859,(R Z4782 u76 76),Z859,Z859⟩,⟨(R u102 Z1755 102),Z5380,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2658,(R (R Z6594 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u102 Z293 102),Z4058,Z7827,(R u102 Z293 102)⟩,⟨Z1072,(R Z4901 u76 76),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z5480 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2872,(R Z6844 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z461,Z4290,Z461,Z461⟩,⟨Z1232,Z5030,Z1232,Z1232⟩,⟨Z2242,(R Z5753 u107 107),Z2242,Z2242⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7074,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z689,(R Z4599 u107 107),Z689,Z689⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5277 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2451,Z5824,Z2451,Z2451⟩,⟨Z3447,(R (R Z7285 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R Z7733 u28 28),(R u1 Z44 1)⟩,⟨Z897,(R (R Z4804 u76 76) u107 107),Z897,Z897⟩,⟨(R u36 Z1819 36),Z5396,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2745 u61 61),Z6727,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4103,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z4939,Z1112,Z1112⟩,⟨(R u102 Z2059 102),Z5503,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6876 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4319,Z493,Z493⟩,⟨(R u30 Z1305 30),Z5049,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2258,Z5769,Z2258,Z2258⟩,⟨Z3256,(R (R Z7156 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z740 71),Z4646,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2498,Z5844,Z2498,Z2498⟩,⟨Z3521,(R (R Z7442 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z4862 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1899 102),Z5412,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2809 126),Z6759,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4213,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z4960,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z5620 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z6929,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,(R Z4434 u107 107),Z550,Z550⟩,⟨(R Z1365 u28 28),Z5205,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5787,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩,⟨⟨Z780,Z4704,Z780,Z780⟩,⟨Z1614,Z5309,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7470,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4010 u76 76),Z7790,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4882 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1969 102),(R Z5464 u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2838,Z6802,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5013,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2171,Z5637,Z2171,Z2171⟩,⟨(R u57 Z3030 57),(R (R Z7014 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4463,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨Z2405,(R Z5804 u107 107),Z2405,Z2405⟩,⟨Z3388,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R Z4744 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5343 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),(R Z6194 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3722,Z7542,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R (R Z7562 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z4749 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5348,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6246,Z2629,Z2629⟩⟩,⟨⟨(R Z269 u38 38),(R Z4026 u76 76),(R (R Z7806 u52 52) u116 116),(R Z269 u38 38)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4887 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5469,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2855,Z6822,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z431 65),Z4263,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,Z5018,Z1217,Z1217⟩,⟨(R Z2188 u110 110),Z5642,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3045 121),(R (R Z7032 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z647,Z4563,Z647,Z647⟩,⟨(R u84 Z1438 84),Z5245,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,(R Z5810 u107 107),Z2418,Z2418⟩,⟨Z3417,Z7265,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z883,(R (R Z4790 u76 76) u107 107),Z883,Z883⟩,⟨Z1765,(R Z5385 u107 107),Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z6638,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R (R Z7835 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u30 Z1081 30),Z4927,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2018 71),Z5487,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,(R (R Z6854 u52 52) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z476,Z4299,Z476,Z476⟩,⟨(R Z1256 u29 29),Z5035,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u36 Z2247 36),(R Z5758 u107 107),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3121 u116 116),Z7083,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4614 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5282 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,Z5830,Z2461,Z2461⟩,⟨Z3471,(R (R Z7292 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R Z7742 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z4830 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1827 36),Z5401,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z4115,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),Z4946,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,Z5609,Z2076,Z2076⟩,⟨(R u57 Z2940 57),(R (R Z6899 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z509,Z4342,Z509,Z509⟩,⟨(R Z1336 u94 94),Z5055,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2280,Z5775,Z2280,Z2280⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7170 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4667,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5851,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3547,(R Z7450 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R (R (R Z7761 u28 28) u52 52) u116 116),Z141⟩,⟨Z958,(R Z4867 u76 76),Z958,Z958⟩,⟨Z1914,Z5417,Z1914,Z1914⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6777 u52 52) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4219 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z4981,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),Z5625,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6957 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z559,Z4439,Z559,Z559⟩,⟨Z1385,(R Z5213 u107 107),Z1385,Z1385⟩,⟨Z2334,(R Z5793 u107 107),Z2334,Z2334⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩,⟨⟨Z798,Z4715,Z798,Z798⟩,⟨Z1649,Z5317,Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z5871,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,(R (R Z7484 u52 52) u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7613,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4774 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1715 36),(R Z5373 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2635 u52 52),Z6334,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4042 u76 76),(R (R Z7813 u52 52) u116 116),(R u102 Z286 102)⟩,⟨(R u93 Z1051 93),(R Z4891 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),(R Z5473 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,Z6835,Z2862,Z2862⟩⟩,⟨⟨Z452,(R Z4277 u107 107),Z452,Z452⟩,⟨Z1222,(R Z5022 u107 107),Z1222,Z1222⟩,⟨Z2207,Z5646,Z2207,Z2207⟩,⟨(R u121 Z3057 121),(R Z7043 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4573,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u93 Z1487 93),Z5270,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z5814 u107 107),Z2435,Z2435⟩,⟨Z3433,(R (R Z7270 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R Z4794 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1791,(R Z5389 u107 107),Z1791,Z1791⟩,⟨Z2731,Z6690,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),Z4091,Z7847,(R u71 Z324 71)⟩,⟨(R u30 Z1090 30),Z4931,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2023 71),Z5494,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6864,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z486,Z4305,Z486,Z486⟩,⟨(R u121 Z1271 121),Z5039,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2251 36),Z5762,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3211,(R Z7130 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4626,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1562,Z5286,Z1562,Z1562⟩,⟨(R (R Z2477 u46 46) u64 64),Z5834,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3493,(R (R Z7375 u52 52) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z909,(R Z4834 u76 76),Z909,Z909⟩,⟨(R u36 Z1836 36),Z5405,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2769 u125 125),Z6745,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4189,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z5613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4354,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5779,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z765,Z4682,Z765,Z765⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2515 57),Z5856,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R (R Z7459 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3911,(R (R (R Z7766 u28 28) u52 52) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z999 84),(R (R Z4873 u76 76) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1954 102),Z5436,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2828,Z6788,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),Z4225,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z4985,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5630,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6983,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4450,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1391,Z5218,Z1391,Z1391⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5797 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨(R Z805 u76 76),Z4731,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5321,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6038,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3712,(R (R Z7510 u52 52) u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z7626,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4778 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1743 102),Z5377,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2655,Z6502,Z2655,Z2655⟩⟩,⟨⟨Z290,Z4054,Z7824,Z290⟩,⟨(R u93 Z1060 93),(R Z4897 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1993 7),(R Z5477 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2866,(R Z6841 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z456,Z4286,Z456,Z456⟩,⟨(R u84 Z1226 84),(R Z5026 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2213,Z5650,Z2213,Z2213⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7051 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z679,(R Z4594 u107 107),Z679,Z679⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5274,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),Z5820,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3441,(R (R Z7276 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R (R Z7716 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z4798 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5393,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6719,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4096,(R (R Z7851 u52 52) u116 116),(R u71 Z328 71)⟩,⟨Z1106,Z4935,Z1106,Z1106⟩,⟨(R u36 Z2047 36),Z5498,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2914,(R (R Z6872 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z490 u76 76),Z4310,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5044,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2255,Z5766,Z2255,Z2255⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7143 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4638,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u29 29),Z5290,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2485,Z5840,Z2485,Z2485⟩,⟨Z3501,(R (R Z7409 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R Z7750 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R (R Z4859 u76 76) u107 107),Z932,Z932⟩,⟨(R Z1893 u38 38),Z5409,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2803 126),Z6753,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4202,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z4957 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z5617 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),Z6913,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4430,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1362 u28 28),Z5202,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2306,Z5784,Z2306,Z2306⟩,⟨Z3327,Z7199,Z3327,Z3327⟩⟩,⟨⟨Z776,Z4699,Z776,Z776⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨(R u57 Z2525 57),Z5860,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3602,Z7465,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3990 u76 76),(R (R Z7780 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4877 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1962 102),Z5440,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2833,Z6794,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z415 65),Z4239,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z4989,Z1198,Z1198⟩,⟨(R (R Z2162 u46 46) u58 58),Z5634,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4459,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1422 84),Z5237,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,(R Z5801 u107 107),Z2402,Z2402⟩,⟨Z3384,(R Z7252 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z809 u76 76),(R Z4738 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),Z5325,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6142,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3718,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3784,Z7634,(R u65 Z29 65)⟩,⟨Z864,(R Z4783 u76 76),Z864,Z864⟩,⟨(R u102 Z1756 102),Z5381,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2659,Z6602,Z2659,Z2659⟩⟩,⟨⟨Z294,Z4059,(R (R Z7828 u52 52) u116 116),Z294⟩,⟨Z1076,(R Z4903 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5482,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2873,(R Z6845 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z462,Z4291,Z462,Z462⟩,⟨Z1235,Z5031,Z1235,Z1235⟩,⟨Z2243,(R Z5754 u107 107),Z2243,Z2243⟩,⟨Z3107,Z7077,Z3107,Z3107⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4603 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5278 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u107 107),Z5825,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3452,Z7286,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7734 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z4809 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1820 36),Z5397,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2748,(R (R Z6729 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),Z4106,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z4942,Z1114,Z1114⟩,⟨Z2064,Z5504,Z2064,Z2064⟩,⟨(R Z2928 u128 128),Z6878,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z496,Z4329,Z496,Z496⟩,⟨(R (R Z1312 u28 28) u58 58),Z5051,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2259 36),Z5770,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3257,Z7163,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1583 93),Z5294,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5845,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3524,(R Z7444 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R Z7755 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z4863 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1900 102),Z5413,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6760,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4214,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z4961,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z5621 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6931,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,(R Z4435 u107 107),Z551,Z551⟩,⟨(R Z1366 u28 28),Z5206,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,(R Z7205 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z783,Z4707,Z783,Z783⟩,⟨(R u30 Z1620 30),Z5310,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2542 121),Z5865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7471,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4014 u76 76) u107 107),Z7791,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4883 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5465,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2839,(R (R Z6804 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z424 65),Z4255,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5014,Z1210,Z1210⟩,⟨Z2177,Z5638,Z2177,Z2177⟩,⟨(R u57 Z3031 57),Z7017,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z632,Z4465,Z632,Z632⟩,⟨(R u84 Z1429 84),Z5241,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,(R Z5805 u107 107),Z2407,Z2407⟩,⟨Z3390,(R Z7256 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),(R Z4745 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5344,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),Z6202,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3733,Z7547,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7566 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z4750 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5349,Z1706,Z1706⟩,⟨Z2632,Z6258,Z2632,Z2632⟩⟩,⟨⟨(R Z270 u38 38),(R Z4030 u76 76),Z7809,(R Z270 u38 38)⟩,⟨Z1023,(R Z4888 u76 76),Z1023,Z1023⟩,⟨Z1977,Z5470,Z1977,Z1977⟩,⟨Z2856,(R (R Z6827 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z440,Z4264,Z440,Z440⟩,⟨(R u84 Z1219 84),Z5019,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2196,Z5643,Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R (R Z7036 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4564,Z652,Z652⟩,⟨(R Z1443 u76 76),Z5246,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2429,(R Z5811 u107 107),Z2429,Z2429⟩,⟨Z3422,Z7267,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R (R Z7671 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z884,(R Z4791 u76 76),Z884,Z884⟩,⟨(R u36 Z1770 36),(R Z5386 u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2664 u116 116),Z6642,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4082,Z7843,(R u71 Z320 71)⟩,⟨Z1082,(R Z4928 u107 107),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5488,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨Z483,Z4300,Z483,Z483⟩,⟨(R u121 Z1265 121),Z5036,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,(R Z5759 u107 107),Z2248,Z2248⟩,⟨(R (R Z3123 u116 116) u128 128),Z7084,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4619 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 (R Z1521 u29 29) 30),(R Z5283 u107 107),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨Z2463,Z5831,Z2463,Z2463⟩,⟨Z3472,(R Z7354 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7743 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z4831 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1829 36),Z5402,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2761,Z6739,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),Z4117,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),Z4947,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u100 100),Z5610,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,Z4343,Z514,Z514⟩,⟨(R Z1337 u94 94),Z5056,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5776,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3263 u125 125),(R (R Z7172 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4671,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1591 93),Z5299,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2507,Z5853,Z2507,Z2507⟩,⟨Z3559,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3884,(R Z7763 u28 28),(R u36 Z159 36)⟩,⟨Z969,(R (R Z4868 u76 76) u107 107),Z969,Z969⟩,⟨Z1923,Z5433,Z1923,Z1923⟩,⟨Z2825,Z6782,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4221,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z4982 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5626,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6973,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z561,Z4443,Z561,Z561⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨Z2336,(R Z5794 u107 107),Z2336,Z2336⟩,⟨Z3355,Z7224,Z3355,Z3355⟩⟩,⟨⟨Z799,Z4718,Z799,Z799⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5318 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z5872,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,(R (R Z7486 u52 52) u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z7616 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z4775 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5374,Z1720,Z1720⟩,⟨(R Z2637 u52 52),(R (R Z6342 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,(R Z4043 u76 76),(R (R Z7815 u52 52) u116 116),Z287⟩,⟨Z1053,(R Z4892 u76 76),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5474 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R (R Z6837 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z453,(R Z4278 u107 107),Z453,Z453⟩,⟨Z1223,(R Z5023 u107 107),Z1223,Z1223⟩,⟨Z2209,Z5647,Z2209,Z2209⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4574,Z663,Z663⟩,⟨(R u93 Z1490 93),Z5271,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2437,(R Z5816 u107 107),Z2437,Z2437⟩,⟨Z3434,Z7273,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,Z7707,(R u1 Z38 1)⟩,⟨Z889,(R Z4795 u76 76),Z889,Z889⟩,⟨Z1803,Z5390,Z1803,Z1803⟩,⟨Z2735,(R (R Z6694 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4093,(R (R Z7848 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R Z1099 u54 54),Z4932,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),Z6865,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4306,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5040,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2252,Z5763,Z2252,Z2252⟩,⟨Z3231,(R Z7134 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1571,Z5287,Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),Z5835,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3495,(R (R Z7390 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨Z910,(R Z4835 u76 76),Z910,Z910⟩,⟨Z1871,Z5406,Z1871,Z1871⟩,⟨(R Z2770 u125 125),(R (R Z6746 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4190,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z4951,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z5614,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6907 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4356,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1352,(R Z5199 u107 107),Z1352,Z1352⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5780,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3323,Z7194,Z3323,Z3323⟩⟩,⟨⟨Z770,Z4683,Z770,Z770⟩,⟨Z1597,Z5303,Z1597,Z1597⟩,⟨(R u57 Z2516 57),Z5857,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z7461,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3955,(R Z7767 u28 28),Z194⟩,⟨(R u84 Z1001 84),(R (R Z4874 u76 76) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1956 102),Z5437,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2829,Z6789,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z401 1),Z4227,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),Z4986,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5631,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,(R (R Z6990 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z571 u28 28),Z4451,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1392,Z5219,Z1392,Z1392⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5798 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z806 u76 76),(R Z4734 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),Z5322,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6070,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7513,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,Z7627,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4780 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1744 102),Z5378,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,(R Z6554 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u102 Z291 102),Z4055,(R (R Z7825 u52 52) u116 116),(R u102 Z291 102)⟩,⟨(R u93 Z1064 93),(R Z4899 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1995 7),(R Z5478 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,(R Z6842 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z459,Z4288,Z459,Z459⟩,⟨(R u84 Z1227 84),(R Z5027 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2214,Z5651,Z2214,Z2214⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7071,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z680,(R Z4595 u107 107),Z680,Z680⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5275,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z5821,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,Z7283,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7731,(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z4800 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5394,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6720,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4098,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,Z4936,Z1108,Z1108⟩,⟨Z2050,Z5499,Z2050,Z2050⟩,⟨Z2920,Z6874,Z2920,Z2920⟩⟩,⟨⟨Z491,Z4311,Z491,Z491⟩,⟨Z1288,Z5046,Z1288,Z1288⟩,⟨(R u36 Z2256 36),Z5767,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7150 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4642,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1580 93),Z5291,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2487,Z5841,Z2487,Z2487⟩,⟨Z3505,(R (R Z7421 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z7751 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4860 u76 76),Z935,Z935⟩,⟨(R Z1894 u38 38),Z5410,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6754 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z4958,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z5618 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,Z4431,Z547,Z547⟩,⟨(R Z1363 u28 28),Z5203,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5785,Z2310,Z2310⟩,⟨Z3333,(R (R Z7200 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z777,Z4702,Z777,Z777⟩,⟨(R u30 Z1608 30),Z5307,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2535 121),Z5861,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R (R Z7466 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3998 u76 76),Z7787,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4879 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1963 102),Z5441,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2834,Z6795,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z418 65),Z4243,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z4990,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,Z5635,Z2164,Z2164⟩,⟨(R u57 Z3022 57),Z7011,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4461,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1424,(R Z5238 u107 107),Z1424,Z1424⟩,⟨Z2403,(R Z5802 u107 107),Z2403,Z2403⟩,⟨Z3385,(R Z7253 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z810 u76 76),(R Z4741 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1692 65),Z5326,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6154,Z2605,Z2605⟩,⟨Z3719,Z7539,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3786,(R (R Z7641 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z871,(R Z4784 u76 76),Z871,Z871⟩,⟨(R u102 Z1757 102),(R Z5382 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2660 u116 116),Z6614,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4060,(R (R Z7830 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1077,Z4921,Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z5484,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z465,Z4295,Z465,Z465⟩,⟨(R u57 Z1239 57),Z5032,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2244 36),(R Z5755 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7078,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4606 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5279 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u107 107),Z5826,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3458,Z7287,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z7736 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R Z4811 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1822 36),Z5398,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2749,Z6731,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z333 71),Z4109,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,(R Z4943 u107 107),Z1115,Z1115⟩,⟨(R u102 Z2070 102),Z5505,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6879 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z497,Z4331,Z497,Z497⟩,⟨Z1317,Z5052,Z1317,Z1317⟩,⟨(R u36 Z2260 36),Z5771,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7164,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1586,Z5295,Z1586,Z1586⟩,⟨(R (R Z2503 u110 110) u128 128),Z5846,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3528,(R Z7445 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z4864 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1902 102),Z5414,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2813 126),Z6761,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z4962,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R Z5622 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6942,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4436 u107 107),Z553,Z553⟩,⟨Z1370,Z5207,Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5789 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7210,Z3341,Z3341⟩⟩,⟨⟨Z787,Z4710,Z787,Z787⟩,⟨Z1637,Z5311,Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z5866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,(R (R Z7472 u52 52) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4018 u76 76),(R (R Z7796 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4884 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5466,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2852,Z6815,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z427 65),Z4256,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5015,Z1212,Z1212⟩,⟨(R Z2183 u110 110),Z5639,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3032 57),(R (R Z7020 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4467,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1431 84),Z5242,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2409,(R Z5806 u107 107),Z2409,Z2409⟩,⟨Z3412,Z7260,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z819 1),(R Z4746 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5345,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6206,Z2611,Z2611⟩,⟨Z3735,(R (R Z7550 u52 52) u116 116),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38828 ok38828)
