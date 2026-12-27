import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774702708119928856) (lf 6124985642184786214924) (lf 155653)) (node (lf 12013838499) (lf 8855392002071987912728) (lf 8560262135479863541828) (lf 12013838499)) (node (lf 48933703852103) (lf 1035927976699035702) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145191) (lf 128651317035108) (lf 16175145191) (lf 16175145191))) (node (node (lf 352267) (lf 1053941277911760948) (lf 8560181044298291658772) (lf 352267)) (node (lf 8633913990596238000266) (lf 8265096193911231774748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 102263037689914) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130511268944838682) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 112159515197516) (lf 6272640667264605274138) (lf 10134659219)) (node (lf 12148170915) (lf 918828888695078956) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 8634085138372831739968) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 1130525565549002822) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507029) (lf 810731500642664472) (lf 8560145025396877279270) (lf 119307280507029)) (node (lf 96111964126363120197550110) (lf 954862083089530932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 8855473095452583051340) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211601) (lf 7674584199774221926408) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597575) (lf 83572212580376) (lf 7674521151578461880332) (lf 1597575)) (node (lf 98967120789636) (lf 8855446045267516456984) (lf 98967120789636) (lf 98967120789636)) (node (lf 99135754527523827993837576) (lf 954863183272247350) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 876621) (lf 1130517864806744072) (lf 876621) (lf 876621))) (node (node (lf 112711552835717) (lf 100064618643510) (lf 7453223278585886048278) (lf 112711552835717)) (node (lf 95119165653132) (lf 8634112140179386712092) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 1080966172667232314) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1130534359360454692) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 123154631229530) (lf 8560199061995336056858) (lf 99516071190675)) (node (lf 12148048020) (lf 1080958476085919788) (lf 12148048020) (lf 12148048020)) (node (lf 122609976631495) (lf 1053954470104891464) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293467) (lf 1130534363252768862) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 7896026202248525037592) (lf 8781559997477323096102) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1035926877187555380) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 8855446078252865290324) (lf 15101321425) (lf 15101321425)) (node (lf 3440987) (lf 6494019600652427411464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 954848891969896476) (lf 7969759128750899150860) (lf 2483200005)) (node (lf 2617548809) (lf 810733700873879580) (lf 2617548809) (lf 2617548809)) (node (lf 1053955576194228418) (lf 1080963973643976758) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 110620845065368920025317422) (lf 1130525561656688652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 1035930178205564986) (lf 7453277321781414592534) (lf 1187975)) (node (lf 16040468655) (lf 8855247897879028072492) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 1008911876090298432) (lf 132505178579089) (lf 132505178579089)) (node (lf 16510681304) (lf 1130514568553513002) (lf 16510681304) (lf 16510681304))) (node (node (lf 7822230218758660702340) (lf 1053968765970890854) (lf 8560081973902582349860) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 837768491569725492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332377) (lf 123151745499208) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309873) (lf 7231790284410349322248) (lf 3309873) (lf 3309873))) (node (node (lf 10537312397) (lf 7822284261949826400280) (lf 8560145030894435418160) (lf 10537312397)) (node (lf 55530505183301) (lf 8855491096656953032756) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 8634085150467459645526) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539301) (lf 7674701293364533772296) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 1035922481624170540) (lf 7453223277486374420500) (lf 1122439)) (node (lf 1400875) (lf 864776895194464284) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1080963974583681078) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211049) (lf 1130494776001740822) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731940489) (lf 112159514787912) (lf 8560172038198548529174) (lf 9731940489)) (node (lf 106114751766673) (lf 837764097147093036) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))) (node (node (lf 963853893275631750) (lf 8855139800492854706200) (lf 7453250308979743342630) (lf 963853893275631750)) (node (lf 1414164371814629402) (lf 954862082686779444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 128651317035080) (lf 15101305045) (lf 15101305045)) (node (lf 3326271) (lf 7969669054559328321544) (lf 3326271) (lf 3326271))) (node (node (lf 15101075613) (lf 1053925882802536472) (lf 7969885257028256448574) (lf 15101075613)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 8456536154) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506547) (lf 8781541966586139164680) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 837753102634795032) (lf 7231790286609372577804) (lf 286739)) (node (lf 15235080355) (lf 963853889852588056) (lf 8191291226307494019142) (lf 15235080355)) (node (lf 48933166964745) (lf 7822338321638029361206) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960491) (lf 1130480481410842632) (lf 7449960491) (lf 7449960491))) (node (node (lf 1400971) (lf 837769590141796359) (lf 6125012669280108625942) (lf 1400971)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8855355991966666555450) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130522264061280282) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 7453232287984164061210) (lf 10403111059)) (node (lf 12282388627) (lf 918828890439909420) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1080969471202197568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 1130522267282505802) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 810731501850624024) (lf 7674728331454972461094) (lf 10268876937)) (node (lf 106115691405495) (lf 8634031088580233429044) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269340878) (lf 963886874530332756) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391829) (lf 8781388844198808289288) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1035911486239457304) (lf 6272586616372495335436) (lf 1335443)) (node (lf 6912663591) (lf 1080947480969642008) (lf 6912663591) (lf 6912663591)) (node (lf 50032947060803) (lf 954863185017077814) (lf 50032947060803) (lf 50032947060803)) (node (lf 925741) (lf 1130534357481406472) (lf 925741) (lf 925741))) (node (node (lf 7527046280383705464964) (lf 1053942375476805639) (lf 7010510428015306260502) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1080949680932519964) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 1008908579568877626) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 1130511269750145062) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339658901) (lf 131950724382810) (lf 7453232293481722200100) (lf 99516339658901)) (node (lf 3691307031) (lf 819754093060210740) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 1008922871206674504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490077) (lf 6124949611188743929864) (lf 3490077) (lf 3490077))) (node (node (lf 102265051635850) (lf 8486322012608304431128) (lf 8781587019075087368230) (lf 102265051635850)) (node (lf 13356277955) (lf 1008905279289163828) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 1080980466318475348) (lf 15101272273) (lf 15101272273)) (node (lf 3277151) (lf 7674611221371986198536) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 1035913685262712860) (lf 8781559983183671934988) (lf 13221568645)) (node (lf 860199) (lf 8855247889082935050268) (lf 860199) (lf 860199)) (node (lf 1053954476615417994) (lf 8634085132875273601078) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090855) (lf 1130493676355878932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 102263642112058) (lf 8781442895090918227990) (lf 1695883)) (node (lf 12819226791) (lf 819749695013699628) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1080969471201968192) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056413) (lf 1130531061228175402) (lf 2056413) (lf 2056413))) (node (node (lf 30238247673875) (lf 1080992562758418538) (lf 7305793448880598712356) (lf 30238247673875)) (node (lf 3691421721) (lf 864790089333997620) (lf 3691421721) (lf 3691421721)) (node (lf 14564384981) (lf 131948912263240) (lf 14564384981) (lf 14564384981)) (node (lf 3424567) (lf 7969660047360073564168) (lf 3424567) (lf 3424567))) (node (node (lf 990878240020267148) (lf 864774698050256920) (lf 7674737344151785357360) (lf 990878240020267148)) (node (lf 117111747289283) (lf 837769591081353270) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 117656200708182) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506535) (lf 8781505937789120135176) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1122313) (lf 864790093561856052) (lf 8191102047635353419796) (lf 1122313)) (node (lf 58827831894059) (lf 864776897073512476) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769924) (lf 7896071256936496496698) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856716849) (lf 1130512368188047382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187977) (lf 123154631229512) (lf 8560181045397803286550) (lf 1187977)) (node (lf 864788446912544912) (lf 7896071249239915102252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 963875880085143616) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 1130525565012131902) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 7084324427007554584600) (lf 7305703377987562766374) (lf 1253401)) (node (lf 1126004372998078634) (lf 98962757976116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832803997) (lf 963882476483821644) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 6125012661583527231496) (lf 3162439) (lf 3162439))) (node (node (lf 15101075601) (lf 8265060162915189489688) (lf 7969903271426765963326) (lf 15101075601)) (node (lf 118211393151171) (lf 8265006136212335362102) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 1080992560946430042) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3187075) (lf 8781559980984648679432) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 83572212432920) (lf 7969660049559096819724) (lf 1106053)) (node (lf 3557138469) (lf 83569595334680) (lf 8560289158177139441734) (lf 3557138469)) (node (lf 44535120437257) (lf 918834386253217846) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 1130493675550572552) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42333143965709) (lf 100064618414134) (lf 7231817313704694988822) (lf 42333143965709)) (node (lf 26941055082509) (lf 1053928081825939484) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 963872580879171642) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 7010528444612839030810) (lf 14161240211)) (node (lf 3557187621) (lf 963864886713696300) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215052822) (lf 8855491103254022799424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227927) (lf 1130522267685158992) (lf 3227927) (lf 3227927))) (node (node (lf 972861642219094152) (lf 8633886957998994522136) (lf 7674737338654227218470) (lf 972861642219094152)) (node (lf 105565935583414) (lf 8265105214304626065460) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457315920) (lf 8634040113371674230868) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 7231871349203642138632) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 1080947482513244184) (lf 7969732107153134878732) (lf 1089541)) (node (lf 127005875364007) (lf 1053925884144992280) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 8486466144289054965814) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1080963975187660854) (lf 7969741119849947774998) (lf 385041)) (node (lf 4228243499) (lf 7527082324569524437036) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 1035930177333149754) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023607) (lf 1130522264866586662) (lf 2023607) (lf 2023607))) (node (node (lf 117110136316053) (lf 1035951068658057312) (lf 8560036937906308562980) (lf 117110136316053)) (node (lf 105015642841239) (lf 819754094268170292) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 116556688949320) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7305541231908302716936) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 7084387477402337886232) (lf 8560289140584953397286) (lf 15944730714125)) (node (lf 13624729795) (lf 1008905281033994292) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1080980467258097748) (lf 7181492323) (lf 7181492323)) (node (lf 3440993) (lf 7674638242969750470664) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 837764092583575559) (lf 7453160227091591118868) (lf 11074183301)) (node (lf 303113) (lf 7822239228152575868956) (lf 303113) (lf 303113)) (node (lf 5436448843) (lf 1053942375477182518) (lf 5436448843) (lf 5436448843)) (node (lf 131407411994831) (lf 1130507970007253012) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 927837190414745734) (lf 963875882433953856) (lf 8191210135125922136086) (lf 927837190414745734)) (node (lf 1450033) (lf 819749696892747820) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8855355995265201438784) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 1130512369932877872) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517438318590189256710) (lf 6641530511643681980440) (lf 7969885242734605287460) (lf 84023517438318590189256710)) (node (lf 532533) (lf 864790090541957172) (lf 532533) (lf 532533)) (node (lf 123709622493337) (lf 1080987063388209224) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309881) (lf 6051207670890045292552) (lf 3309881) (lf 3309881))) (node (node (lf 4228112407) (lf 864774699795087384) (lf 8560262124484747264048) (lf 4228112407)) (node (lf 112163408068740) (lf 837769592289312822) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 1053959969005453398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 7969876220142187741192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 954862086377865268) (lf 8781442893991406600212) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 954848888547246108) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 8633941019886220738618) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192074417) (lf 1130525562327777302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1712273) (lf 128652189450312) (lf 8560226081394077073430) (lf 1712273)) (node (lf 1080969475564880016) (lf 8633941012189639344172) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510599237781) (lf 963875881829974080) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 1130517868833275972) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 774702704831594520) (lf 8191147093527231856678) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 98964502806580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 1080976068271882316) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 7674539163777948139528) (lf 3293511) (lf 3293511))) (node (node (lf 123158188490896) (lf 8855355973274968883224) (lf 7674737355146901635140) (lf 123158188490896)) (node (lf 1035941177349128326) (lf 8855301946572114755638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 1080987063388242016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 8191327221019652587528) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 954846693215076376) (lf 5682272791614206427148) (lf 1597573)) (node (lf 99517413499013) (lf 83571340165144) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 918834387998048310) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126029114627145898) (lf 1130507969201946632) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 81000833945388945089052676) (lf 954863185889493046) (lf 6125057705276382412822) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1035913683048103964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1008908577555562554) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1130512369127571492) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1053959969877868630) (lf 8191210137324945391642) (lf 46732801155093)) (node (lf 99517816152213) (lf 8634085127377715462188) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 963882476215304264) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162395) (lf 1130525566756962392) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 7084369463003828371480) (lf 7674755353052736733222) (lf 50031738724379)) (node (lf 1581121) (lf 8855401024664405458996) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 1080980466318393428) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473751) (lf 7969741112153366380552) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 810733703893778460) (lf 7969741114352389636108) (lf 4630585349)) (node (lf 1035927981531652230) (lf 7084360458003596869660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 1008906378532306998) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574767) (lf 1130507969470382092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647199) (lf 102263641817146) (lf 6494019608349008805910) (lf 647199)) (node (lf 7449600047) (lf 8264952087519248678956) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 918839882200711232) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577798361) (lf 1130500274902138922) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136283269) (lf 123154631475296) (lf 7305703376888051138596) (lf 117110136283269)) (node (lf 855784546461073558) (lf 8633895980591412068404) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348809) (lf 1035945568885194824) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 5534689829625983565832) (lf 3244331) (lf 3244331))) (node (node (lf 10537361557) (lf 8855274908481676066840) (lf 7674728333653995716650) (lf 10537361557)) (node (lf 8338874188302428700867) (lf 98964503035956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1053959967663145046) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 8781442887394336833544) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 6272631656766815633428) (lf 73735)) (node (lf 860209) (lf 8486322014807327686684) (lf 860209) (lf 860209)) (node (lf 114912724082885) (lf 8855473083357955145782) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913600174) (lf 1130525562193559572) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 7453367393773962166294) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 7084387488397454164012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 1130525564072607792) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879251) (lf 8264843990133075312664) (lf 8191327236412815376420) (lf 118207768879251)) (node (lf 1405158271735988248) (lf 8633941016587685855284) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 52232909840411) (lf 8456536136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162431) (lf 7231799291609604079624) (lf 3162431) (lf 3162431))) (node (node (lf 12953297049) (lf 83568924098584) (lf 7674728344649111994430) (lf 12953297049)) (node (lf 56630687899719) (lf 8633913996089433210934) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 1080987063388209242) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359091) (lf 7674737322161552801800) (lf 3359091) (lf 3359091)))) (node (node (node (lf 83572078723204) (lf 98965107015732) (lf 7674728321559367811092) (lf 83572078723204)) (node (lf 129205167022243) (lf 1053928081825792028) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 1008908577555415098) (lf 5436465223) (lf 5436465223)) (node (lf 132507124957360) (lf 1130494776270176282) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1812111379) (lf 112159514902604) (lf 6272631660065350516762) (lf 1812111379)) (node (lf 3959857203) (lf 94564711465004) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217428) (lf 1080969471202115648) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326221) (lf 1130534361507938372) (lf 3326221) (lf 3326221))) (node (node (lf 5972893717) (lf 8855211858086892765208) (lf 7305766428382346068006) (lf 5972893717)) (node (lf 69823350956087) (lf 8633995059783214399540) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1035940071327170636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244363) (lf 6493992579054663139336) (lf 3244363) (lf 3244363))) (node (node (lf 6644080675) (lf 8265096191712208519192) (lf 7969930296323065118788) (lf 6644080675)) (node (lf 44535120453701) (lf 963870381587365942) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274597) (lf 1053965466563592288) (lf 7047274597) (lf 7047274597)) (node (lf 3506559) (lf 8781650052977196253192) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 810731504870522904) (lf 6272559594774731063308) (lf 548869)) (node (lf 15235063971) (lf 954846692342661144) (lf 8781623064364780814404) (lf 15235063971)) (node (lf 57729796874311) (lf 1053942375476953142) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108036326) (lf 131949851967588) (lf 16108036326) (lf 16108036326))) (node (node (lf 614411) (lf 1053941278180196404) (lf 7674755343157132083220) (lf 614411)) (node (lf 8633913991695749628042) (lf 954848889621086236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 918836584605384762) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1130512368456482842) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 116557561413716) (lf 7010510430214329516058) (lf 10403094675)) (node (lf 12148170899) (lf 8486421102795223040044) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 8855446067257749012544) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293455) (lf 1130531063107223622) (lf 3293455) (lf 3293455))) (node (node (lf 10268893321) (lf 7527082313574408159256) (lf 8781505954281794551846) (lf 10268893321)) (node (lf 96114251527134608856825886) (lf 8265096207105371308084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160269340878) (lf 8855491109851092566092) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244369) (lf 7969732104954111623176) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 1008889888475185176) (lf 8191029985643268849676) (lf 1204363)) (node (lf 810742502000967812) (lf 1008889887871205400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 876589) (lf 1130522262853320712) (lf 876589) (lf 876589))) (node (node (lf 112711552966797) (lf 100064887078966) (lf 8560027923010472411158) (lf 112711552966797)) (node (lf 96768634421388) (lf 8855473069064303984668) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535523156041) (lf 102263037837370) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800663) (lf 1130496976098770982) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235091) (lf 126452897726554) (lf 6494001601647080685604) (lf 117108257235091)) (node (lf 1499191) (lf 8855491092258906521644) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1080976068271767624) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375389) (lf 1130534363923857512) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 819738701105381400) (lf 7969930279830390702118) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1053941275965472820) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1008922873220038740) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490139) (lf 7010528434717234380808) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 7969786150348663422988) (lf 9463472261)) (node (lf 401447) (lf 810733701544968220) (lf 401447) (lf 401447)) (node (lf 927853687049044106) (lf 100064014581814) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332567638062) (lf 1130534357749841932) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433745) (lf 1053944574500093959) (lf 7969786155846221561878) (lf 1433745)) (node (lf 11745452199) (lf 810742499382820908) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 105559827742784) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1900760) (lf 1130517867088445482) (lf 1900760) (lf 1900760))) (node (node (lf 7822230220957683957892) (lf 126452897923174) (lf 7453340379872779288612) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 7896044232040197341236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 6711623752) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375413) (lf 7305577260705321746440) (lf 3375413) (lf 3375413))) (node (node (lf 14832345237) (lf 7896071238244798824472) (lf 7305793455477668479024) (lf 14832345237)) (node (lf 55531042054213) (lf 1053941277307781172) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134550210374361710628) (lf 8855446079352376918102) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359079) (lf 7969849198544423469064) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 1053936880133685292) (lf 7674584206371291693076) (lf 1237127)) (node (lf 32438747504683) (lf 7822284264148849655836) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301381) (lf 864793387868880954) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211025) (lf 1130496975025029142) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187981) (lf 116557292929096) (lf 7674737329858134196246) (lf 1187981)) (node (lf 132504104607917) (lf 864785691287486508) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257522516036) (lf 954868682575216704) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 1130514569895690302) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 702645113209454616) (lf 8191120071929467584550) (lf 7896026202252887867526)) (node (lf 1414162721943142426) (lf 963869282075738164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 131949851967560) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935))) (node (node (lf 12953264273) (lf 1080947480969412632) (lf 8191246185913173721150) (lf 12953264273)) (node (lf 98531217821732469624815622) (lf 7822284278442500816950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1053968763756265562) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539315) (lf 7674755336560062316552) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 837753102903230488) (lf 7305577262904345001996) (lf 548883)) (node (lf 12013887651) (lf 8855401009271242670104) (lf 8560226107782356140102) (lf 12013887651)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 1130484879457419272) (lf 7181262891) (lf 7181262891))) (node (node (lf 1663115) (lf 837769595577647158) (lf 6272586621870053474326) (lf 1663115)) (node (lf 3288703019) (lf 954848891365916700) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 918836587021303866) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1053958870366240852) (lf 7969741122048971030554) (lf 12013723795)) (node (lf 12550824099) (lf 954857685714108460) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 105561572802624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 1130525565817438282) (lf 3227925) (lf 3227925))) (node (node (lf 14563877013) (lf 8264952076524132401176) (lf 7969876236634862157862) (lf 14563877013)) (node (lf 106115691405487) (lf 8855392017465150701620) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967029966) (lf 8265105231896812109908) (lf 14967029966) (lf 14967029966)) (node (lf 3424597) (lf 6272640657369000624136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 1053925884748972056) (lf 7453178237092054122508) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 83571340247064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 963870381855916086) (lf 58829979623499) (lf 58829979623499)) (node (lf 827469) (lf 1130484879725854732) (lf 827469) (lf 827469))) (node (node (lf 7527046286980976582794) (lf 1053942377423388726) (lf 7231871356900223533078) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 6715425585324827770924) (lf 4228259887) (lf 4228259887)) (node (lf 44535388905489) (lf 102263037919290) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986667575) (lf 1130512369261789222) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525703317) (lf 9060728922) (lf 7674593222366639472676) (lf 117108525703317)) (node (lf 34638307581975) (lf 7527091336166825705524) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 116554944118856) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 6272523563778688778248) (lf 3522845) (lf 3522845))) (node (node (lf 837755303000948874) (lf 8633895965198249279512) (lf 8191327237512327004198) (lf 837755303000948874)) (node (lf 13624713411) (lf 8486511179185817124916) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764496) (lf 116556689080404) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3318163) (lf 7231916385199915925512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1053928084040663068) (lf 5682272796012252938260) (lf 10000375941)) (node (lf 7046750217) (lf 810733703289798684) (lf 7046750217) (lf 7046750217)) (node (lf 1053955576127045770) (lf 8855446061760190873654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090831) (lf 1130494775867523092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 102263910547514) (lf 7305766419586253045782) (lf 1433735)) (node (lf 16040452263) (lf 7822239236948668891180) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898653840) (lf 105561572573248) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2048220) (lf 1130534359763107882) (lf 2048220) (lf 2048220))) (node (node (lf 30238650343447) (lf 128651921178730) (lf 7674728330355460833316) (lf 30238650343447)) (node (lf 532535) (lf 7527136372163099492404) (lf 532535) (lf 532535)) (node (lf 15101272279) (lf 8456454216) (lf 15101272279) (lf 15101272279)) (node (lf 3522871) (lf 8191020976244990836744) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 8486367048604578218008) (lf 7969885249331675054128) (lf 2080595991)) (node (lf 117111747289221) (lf 7527109351664846848054) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8634112172065223917654) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539303) (lf 7305793433487435923464) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1677860873) (lf 98965106786356) (lf 8560036929110215540756) (lf 1677860873)) (node (lf 58827831861283) (lf 8486367050803601473564) (lf 58827831861283) (lf 58827831861283)) (node (lf 8117504253868195217548) (lf 864793389076840506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 1130514567211335702) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456905) (lf 9060515912) (lf 7674755344256643710998) (lf 11879456905)) (node (lf 1080969475564880044) (lf 8265006130714777223212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510599237843) (lf 8486466149786613104704) (lf 121510599237843) (lf 121510599237843)) (node (lf 3211529) (lf 1130531062570352702) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 774702703623634968) (lf 7453277330577507614758) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 1035926877187407924) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738461) (lf 8265105227498765598796) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 6493947543058389352456) (lf 3211591) (lf 3211591))) (node (node (lf 105563586494608) (lf 918817893578801176) (lf 7969930293024530235454) (lf 105563586494608)) (node (lf 127008023044291) (lf 864791190724673590) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 128651317035098) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3219847) (lf 7969930263337716285448) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 918817895927611416) (lf 8191020978444014092300) (lf 1138821)) (node (lf 6778363941) (lf 1035911484024766488) (lf 8560262142076933308496) (lf 6778363941)) (node (lf 57730333745221) (lf 8486421108292781178934) (lf 57730333745221) (lf 57730333745221)) (node (lf 1126030764498763978) (lf 1130494775062216712) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 42333143932933) (lf 918834388602028086) (lf 7453178242589612261398) (lf 42333143932933)) (node (lf 97318390292645) (lf 1008892085149630492) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 963872581550260282) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 1008923973604081750) (lf 7305703371390492999706) (lf 1220629)) (node (lf 3557187605) (lf 1035922479141044268) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 1053947874377547840) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 1130525566220091472) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8855247886883911794712) (lf 7969885243834116915238) (lf 1269787)) (node (lf 105565935583406) (lf 963869283015376948) (lf 105565935583406) (lf 105565935583406)) (node (lf 193520556818520) (lf 8855401042256591503444) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359063) (lf 7305658325498614562824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 83571944439832) (lf 7010510422517748121612) (lf 872488965)) (node (lf 819750800901554310) (lf 6641602571436743295004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 8634040096878999814198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1130494775330652172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 1080963975456096310) (lf 8191102048734865047574) (lf 253963)) (node (lf 7449468971) (lf 7822230229749414133804) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 8855491099955487916090) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 1130525563401519142) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 1053965467436007520) (lf 7453250307880231714852) (lf 99516339626117)) (node (lf 100617327796375) (lf 8264961099116549947444) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 117653784674376) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506473) (lf 7453115184498247565320) (lf 3506473) (lf 3506473))) (node (node (lf 156132597514260) (lf 837753099614896152) (lf 8781650069469870669862) (lf 156132597514260)) (node (lf 14161600707) (lf 1035926877187637300) (lf 14161600707) (lf 14161600707)) (node (lf 106993846205060452603936802) (lf 1008923970718351446) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3490145) (lf 7969786148149640167432) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 837764098019508268) (lf 7674521155976508391444) (lf 13221666949)) (node (lf 860197) (lf 7896026204447548293148) (lf 860197) (lf 860197)) (node (lf 44535388921869) (lf 1080963973644058678) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 1130512368053829652) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 1008911878707740736) (lf 8560145016600784257046) (lf 1187857)) (node (lf 3288719405) (lf 8486322023603420708908) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 918839885556187200) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 1130514568956166192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546404981246148614) (lf 6715317487938654404632) (lf 8191246171619522560036) (lf 84023517546404981246148614)) (node (lf 4362510361) (lf 8265006135112823734324) (lf 4362510361) (lf 4362510361)) (node (lf 14564368537) (lf 123153758814280) (lf 14564368537) (lf 14564368537)) (node (lf 3391803) (lf 6124994647185017716744) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 918817891968155672) (lf 8560289146082511536176) (lf 6375596055)) (node (lf 116561454579844) (lf 8264979114614571089974) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214755541699262988326) (lf 1080981566769725526) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309935) (lf 8191237149027105013768) (lf 3309935) (lf 3309935)))) (node (node (node (lf 684626317392527492) (lf 963869285364187188) (lf 7453340371076686266388) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 85767947354140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989720716) (lf 918836583665827898) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507191877809) (lf 1130531059885998102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 131950455947336) (lf 8191327228716233981974) (lf 14027202705)) (node (lf 1080969475564863632) (lf 8855301941074556616748) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 1008911876090445888) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 1130522266879852612) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 774702705502683160) (lf 8560081975002093977638) (lf 5972893719)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 112158642487372) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 7969687068957837836296) (lf 3342663) (lf 3342663))) (node (node (lf 123158188458128) (lf 918817895323631640) (lf 7969885260326791331908) (lf 123158188458128)) (node (lf 1035945575395639430) (lf 864791192469504054) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 123153758847072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408255) (lf 8560262102494514708488) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138823) (lf 963853892201398296) (lf 6124994649384040972300) (lf 1138823)) (node (lf 810742502000967812) (lf 1008889886126374936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852041) (lf 7896161326730020814902) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444022773874507946) (lf 1130511267736879112) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81000834017446539126980612) (lf 963870384875814966) (lf 6493992586751244533782) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1053928081826021404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 102261293006906) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1130514568150859812) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 1080981567373705302) (lf 7453376403172240179226) (lf 46732801187861)) (node (lf 12148162724) (lf 1008900882987483180) (lf 12148162724) (lf 12148162724)) (node (lf 135804250415303) (lf 112156226453576) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195163) (lf 1130531064315183192) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 819738699897421848) (lf 7969903258232626429990) (lf 50031738740763)) (node (lf 4362592305) (lf 963869284760207412) (lf 4362592305) (lf 4362592305)) (node (lf 15101321437) (lf 116556688998484) (lf 15101321437) (lf 15101321437)) (node (lf 3490135) (lf 8191102041038283653128) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 810733704162213916) (lf 8191102043237306908684) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 810733699665920028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 100062269751350) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 1130512367516958732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647215) (lf 102263910252602) (lf 7010528442413815775254) (lf 647215)) (node (lf 11879702699) (lf 810742497637990444) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 954868679756546112) (lf 132505178595533) (lf 132505178595533)) (node (lf 16510681304) (lf 1130507971483648042) (lf 16510681304) (lf 16510681304))) (node (node (lf 6641530511650192507012) (lf 126452897726564) (lf 7453277329477995986980) (lf 6641530511650192507012)) (node (lf 1107989974220161190) (lf 8855256909476329340980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348761) (lf 1053959967663112264) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260715) (lf 6051198663690790535176) (lf 3260715) (lf 3260715))) (node (node (lf 10537361549) (lf 837753102030815256) (lf 7674737340853250474026) (lf 10537361549)) (node (lf 1613893) (lf 8634112153373526245428) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1080981565830021206) (lf 15772442819) (lf 15772442819)) (node (lf 3391845) (lf 7231979435594699227144) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 963864887586111532) (lf 6493992585651732906004) (lf 188423)) (node (lf 7046832137) (lf 8633895967397272535068) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301387) (lf 1035927978309894198) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317645164718) (lf 1130534358286712852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 1053947873035026439) (lf 7674728322658879438870) (lf 3288473609)) (node (lf 106114751783085) (lf 7527109346167288709164) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 954868680830386240) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1130531061630828592) (lf 3252619) (lf 3252619))) (node (node (lf 118209782161559) (lf 702645111464624152) (lf 8560289139485441769508) (lf 118209782161559)) (node (lf 1531963) (lf 8855301945472603127860) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 1053968763756265544) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211583) (lf 7305586267904576503816) (lf 3211583) (lf 3211583))) (node (node (lf 15100780697) (lf 1008889885857742872) (lf 7969876249829001691198) (lf 15100780697)) (node (lf 56630151012419) (lf 8855274924974350483510) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608643239) (lf 123153758814298) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391859) (lf 7969885227341442498568) (lf 3391859) (lf 3391859)))) (node (node (node (lf 83572548509830) (lf 98965375451188) (lf 7969876226739257507860) (lf 83572548509830)) (node (lf 6862972516324592599178) (lf 1080949679992668188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1035930175722291258) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 1130496975293464602) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812127763) (lf 1008918476045942860) (lf 6493992588950267789338) (lf 1812127763)) (node (lf 3959873587) (lf 1053936877918814252) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 105561572720704) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162383) (lf 1130514570432561222) (lf 3162383) (lf 3162383))) (node (node (lf 5972893705) (lf 6715425574329711493144) (lf 7453340380972290916390) (lf 5972893705)) (node (lf 69823216705591) (lf 8855355988668131672116) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 1053954470105088076) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293515) (lf 7231862342004387381256) (lf 3293515) (lf 3293515))) (node (node (lf 2886000675) (lf 954846690597830680) (lf 8191291225207982391364) (lf 2886000675)) (node (lf 48933166964805) (lf 100061598515254) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 1080987064327864416) (lf 7047274569) (lf 7047274569)) (node (lf 3539327) (lf 5534689831825006821388) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155659) (lf 810731505138958360) (lf 6493920523659648335884) (lf 155659)) (node (lf 11476983971) (lf 963853889181499416) (lf 8781560015069509140550) (lf 11476983971)) (node (lf 44535120453641) (lf 1080963973643829302) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 1053968765098475622) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 1080962875676033076) (lf 8191291198819703324692) (lf 1155211)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8486421110491804434490) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1130514567479771162) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 7231871359099246788634) (lf 12013707411)) (node (lf 12550856883) (lf 8633995055385167888428) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1035933474257403968) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 1130534361642156102) (lf 3326223) (lf 3326223))) (node (node (lf 14563877015) (lf 7822230218754297856024) (lf 7305793449980110340134) (lf 14563877015)) (node (lf 96114251527134608588390430) (lf 954862083760619572) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15034212566) (lf 1053954471447314508) (lf 15034212566) (lf 15034212566)) (node (lf 3342673) (lf 8191093033839028895752) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 83571944226840) (lf 6051225687487578062860) (lf 1335435)) (node (lf 98967590576260) (lf 1035911484024848408) (lf 98967590576260) (lf 98967590576260)) (node (lf 50033081294923) (lf 8634031089679745056822) (lf 50033081294923) (lf 50033081294923)) (node (lf 925797) (lf 1130525561388253192) (lf 925797) (lf 925797))) (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 6272640665065582018582) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1035913684658733084) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 1008908577824047162) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626131) (lf 126453166162010) (lf 7010510435711887654948) (lf 99516339626131)) (node (lf 4228309031) (lf 6863008549512073887796) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 112158642372680) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391773) (lf 5460866824533992112136) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 8264961083723387158552) (lf 8191291208715307974694) (lf 102814874558611)) (node (lf 5033730115) (lf 1080962874132348980) (lf 5033730115) (lf 5033730115)) (node (lf 15101305049) (lf 1035944469373681748) (lf 15101305049) (lf 15101305049)) (node (lf 3539291) (lf 7231889363602151653384) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 963856091493089308) (lf 7453340366678639755276) (lf 10000343173)) (node (lf 3288653833) (lf 8486313007608072929308) (lf 3288653833) (lf 3288653833)) (node (lf 8634004080183119200394) (lf 1008906378800791606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110621361578709332299202606) (lf 1130485979774369812) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695889) (lf 1053944576446644282) (lf 8191147084731138834454) (lf 1695889)) (node (lf 12819226795) (lf 6863008545114027376684) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 1035933474257174592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056427) (lf 1130522265135022122) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 126452293746699) (lf 7969849213937586257956) (lf 7822230220957885309060)) (node (lf 4362526773) (lf 8633913994989921583156) (lf 4362526773) (lf 4362526773)) (node (lf 53332287234073) (lf 126450683035720) (lf 53332287234073) (lf 53332287234073)) (node (lf 3506485) (lf 7453151213295266594824) (lf 3506485) (lf 3506485))) (node (node (lf 14832345229) (lf 864774697379168280) (lf 7674728336952530599984) (lf 14832345229)) (node (lf 55531042086981) (lf 1080962875072053300) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1035945568885309526) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 8191210127429340741640) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 94567329153068) (lf 7969732111551181389844) (lf 1368199)) (node (lf 58827026571307) (lf 7896071240443822080028) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301325) (lf 7527136375461634375738) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210993) (lf 1130500273559961622) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456909) (lf 117656804573256) (lf 7969885235038023893014) (lf 11879456909)) (node (lf 132503030833297) (lf 7527136367765052981292) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522515988) (lf 963875879414054976) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 1130517868430622782) (lf 3547567) (lf 3547567))) (node (node (lf 963870386017198214) (lf 6641602569237720039448) (lf 7010555472807673069606) (lf 963870386017198214)) (node (lf 105015911276715) (lf 98962086887476) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 954875277900152908) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 8559964864919107715080) (lf 3547567) (lf 3547567))) (node (node (lf 15100747921) (lf 83571340017688) (lf 8560181067388035842110) (lf 15100747921)) (node (lf 98531217821735768226848774) (lf 7896071254737473241142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1080990361923141722) (lf 128108608413863) (lf 128108608413863)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 864774700399067160) (lf 7453151215494289850380) (lf 548899)) (node (lf 15235113123) (lf 963853891597418520) (lf 8191327255104513048646) (lf 15235113123)) (node (lf 48933703852101) (lf 918834385582129206) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130485978969063432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 864791193073483830) (lf 6493947550754970746902) (lf 1155085)) (node (lf 24741897609229) (lf 8265105201110486532124) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8855392020763685584954) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1130531060154433562) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 117656804606038) (lf 8191102050933888303130) (lf 14161207443)) (node (lf 12550824083) (lf 8634031084182186917932) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 8634112159970596012096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 1130531063375659082) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 810731502521712664) (lf 8191237165519779430438) (lf 119307280490633)) (node (lf 106115691372719) (lf 954862085505450036) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 963886875201421396) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 6494001586253917896712) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 1053925882802143243) (lf 7674539165976971395084) (lf 1597603)) (node (lf 127005338427555) (lf 1035911485635477528) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979639883) (lf 8265105215404137693238) (lf 58829979639883) (lf 58829979639883)) (node (lf 827437) (lf 1130485979237498892) (lf 827437) (lf 827437))) (node (node (lf 7527046286980775231620) (lf 1053942375476805643) (lf 7305658333195195957270) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7084360466799689891884) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 8634112156672061128762) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 1130514568285077542) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190661) (lf 9329164378) (lf 7969741127546529169444) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 7822239241346715402292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1053958868151468104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 6493884492663606050824) (lf 3227943) (lf 3227943))) (node (node (lf 102264984453258) (lf 8855256894083166552088) (lf 8560262118987189125158) (lf 102264984453258)) (node (lf 14161584323) (lf 8634085131775761973300) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1035944470984310868) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 7305703361494888349704) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 85771236130844) (lf 7231799298206673846292) (lf 11074117765)) (node (lf 401445) (lf 7084369465202851627036) (lf 401445) (lf 401445)) (node (lf 1679437) (lf 1008906380545622070) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 1130496974890811412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 105562176553024) (lf 7453340372176197894166) (lf 1695879)) (node (lf 16040583343) (lf 7896026213243641315372) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 1130507971886301232) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 128652189614186) (lf 8191237164420267802660) (lf 47832447000599)) (node (lf 4362526745) (lf 7822284277342989189172) (lf 4362526745) (lf 4362526745)) (node (lf 14564384921) (lf 123152013983816) (lf 14564384921) (lf 14564384921)) (node (lf 3178809) (lf 8559955857719852957704) (lf 3178809) (lf 3178809))) (node (node (lf 4228112411) (lf 8633941001194523066392) (lf 8191246178216592326704) (lf 4228112411)) (node (lf 116561924366530) (lf 7822257256844736544822) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 1035945570495938646) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 7453367386077380771848) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899086345) (lf 98965375221812) (lf 6494019607249497178132) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 8855301932278463594524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 864793389747929146) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7583965233) (lf 1130517865746268182) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026940553) (lf 9328951368) (lf 7969930271034297679894) (lf 14026940553)) (node (lf 1080961229026328720) (lf 864785693166534700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307530389) (lf 8634040102376557953088) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 1130534361105285182) (lf 3227913) (lf 3227913))) (node (node (lf 1677910037) (lf 7527046284777389129752) (lf 7674638259462424887334) (lf 1677910037)) (node (lf 1126004372998013082) (lf 1053941275965325364) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008927826794610844) (lf 8855401037858544992332) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227975) (lf 7231817306008113594376) (lf 3227975) (lf 3227975))) (node (node (lf 123155772539024) (lf 8486421091800106762264) (lf 8781587032269226901566) (lf 123155772539024)) (node (lf 127008023109831) (lf 8486367065097252634678) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 131949851967578) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3416479) (lf 8191291192222633558024) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 918817896196046872) (lf 8559955859918876213260) (lf 1204357)) (node (lf 6778429477) (lf 1053925882802683928) (lf 8781650092559614853200) (lf 6778429477)) (node (lf 48933166948361) (lf 8633995060882726027318) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764498763946) (lf 1130496974085505032) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 42334217805837) (lf 918834388870463542) (lf 7674539171474529533974) (lf 42334217805837)) (node (lf 97318390292621) (lf 8855446047466539712540) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8855401027962940342330) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1130500274499485732) (lf 2056371) (lf 2056371))) (node (node (lf 29139004497941) (lf 1035945571099918422) (lf 8191147086930162090010) (lf 29139004497941)) (node (lf 3557072917) (lf 94566456442924) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 1080969472141819968) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 1130531063778312272) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 810731504266543128) (lf 8191246172719034187814) (lf 32437673631771)) (node (lf 105565935550638) (lf 8486466143189543338036) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457315920) (lf 963886876946251860) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408215) (lf 7453232278088559411208) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 83572212875288) (lf 7231871351402665394188) (lf 1409359877)) (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 8855401025763917086774) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574827) (lf 1130496974353940492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385035) (lf 100064618856502) (lf 8560036930209727168534) (lf 385035)) (node (lf 4228243495) (lf 7896017206044386557996) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1053944575842664506) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 1130531060959739942) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1080987064931844192) (lf 7969759141945038684196) (lf 117108525670533)) (node (lf 105015642742935) (lf 819754094939258932) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1008923970718318664) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162411) (lf 7674476113383164837896) (lf 3162411) (lf 3162411))) (node (node (lf 156132597514252) (lf 8264979098121896673304) (lf 7969786166841337839658) (lf 156132597514252)) (node (lf 15235342531) (lf 1053941275965554740) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 117654455795798) (lf 15772475619) (lf 15772475619)) (node (lf 3514795) (lf 8191147077034557440008) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 94567328710700) (lf 7969669061156398088212) (lf 13221798021)) (node (lf 7046733833) (lf 8264961085922410414108) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 100064014663734) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796814) (lf 1130514567077117972) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 105562176782400) (lf 8781505945485701529622) (lf 1140957193)) (node (lf 7583703085) (lf 8855256905078282829868) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 1130517867491098672) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 702645109585575960) (lf 7674755351953225105444) (lf 84023517546408279848181766)) (node (lf 434201) (lf 864790091213045812) (lf 434201) (lf 434201)) (node (lf 15101272217) (lf 128649974808648) (lf 15101272217) (lf 15101272217)) (node (lf 3506491) (lf 6493929528659879837704) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 954846689523990552) (lf 8781695110963702595632) (lf 6375858207)) (node (lf 116561924366468) (lf 837769592960401462) (lf 116561924366468) (lf 116561924366468)) (node (lf 108203214782563847118569510) (lf 123152013983834) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342703) (lf 8560172030501967134728) (lf 3342703) (lf 3342703)))) (node (node (node (lf 684626317392527492) (lf 963869285632622644) (lf 7305793440084505690132) (lf 684626317392527492)) (node (lf 129204227498147) (lf 1008892084880998428) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 954865381221662778) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 1130534358420930582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 9060728904) (lf 8560289131788860375062) (lf 1204243)) (node (lf 1466419) (lf 864785694911365164) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 105559827890240) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 1130525565414785092) (lf 3244301) (lf 3244301))) (node (node (lf 1677893641) (lf 8486276976612030644248) (lf 8781442903887011250214) (lf 1677893641)) (node (lf 35738356244535) (lf 918833286741590068) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1008918473428697164) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457353) (lf 6125057697579801018376) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 7896161310237346398232) (lf 8191246189211708604484) (lf 1335331)) (node (lf 1035945575865442438) (lf 918834384642572342) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 8634112177562782056544) (lf 1908841) (lf 1908841)) (node (lf 3441023) (lf 8781623031379431981064) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 963853892469833752) (lf 7231799293808627335180) (lf 1204359)) (node (lf 98967590576290) (lf 8486511163792654336024) (lf 98967590576290) (lf 98967590576290)) (node (lf 57729796874249) (lf 954863182601158710) (lf 57729796874249) (lf 57729796874249)) (node (lf 925803) (lf 1130512367248523272) (lf 925803) (lf 925803))) (node (node (lf 81000834017453136398098442) (lf 100064886997046) (lf 7010501420816051503126) (lf 81000834017453136398098442)) (node (lf 96768634470564) (lf 1080949679992897564) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040845519) (lf 1035930175722438714) (lf 16040845519) (lf 16040845519)) (node (lf 1126035161941164210) (lf 1130517866685792292) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 83417800140907063963435012) (lf 117656804900950) (lf 7674755346455666966554) (lf 83417800140907063963435012)) (node (lf 12148162708) (lf 1035922479141126188) (lf 12148162708) (lf 12148162708)) (node (lf 119311441649815) (lf 112156897542216) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244315) (lf 1130534362850115672) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 7527091320773662916632) (lf 8191264187117543702566) (lf 85231410240267290920763402)) (node (lf 12953575601) (lf 1008905279020679220) (lf 12953575601) (lf 12953575601)) (node (lf 123710025179345) (lf 1008922871475208276) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359067) (lf 8560036922513145774088) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 85770967253020) (lf 8560036924712169029644) (lf 2483134469)) (node (lf 3288653861) (lf 7527082315773431414812) (lf 3288653861) (lf 3288653861)) (node (lf 129206375243971) (lf 1035927976699183158) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324303) (lf 1130514566540247052) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 102263910334522) (lf 8191120063133374562326) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8486313016404165951532) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 963875879145504832) (lf 132506252353741) (lf 132506252353741)) (node (lf 2015464) (lf 1130511270018580522) (lf 2015464) (lf 2015464))) (node (node (lf 7822122132367603810436) (lf 128652189450340) (lf 7969786163542802956324) (lf 7822122132367603810436)) (node (lf 1107989974220161174) (lf 819754096684089396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106505241) (lf 1080981565829988424) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309867) (lf 6124985639985762959368) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 864774696171208728) (lf 7674755355251759988778) (lf 86322065875085)) (node (lf 46734143692867) (lf 8855473082258443518004) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 117656200626262) (lf 15772442787) (lf 15772442787)) (node (lf 3457381) (lf 7305766411889671651336) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 94567328858156) (lf 7231862348601457147924) (lf 319495)) (node (lf 860169) (lf 8855256896282189807644) (lf 860169) (lf 860169)) (node (lf 114912724082829) (lf 8855491097756464660534) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 1130488178931875862) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957257) (lf 1080969472745799744) (lf 7969876227838769135638) (lf 5435957257)) (node (lf 132503030849709) (lf 837764094731173932) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 8486457142587358347328) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1130534360165761072) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 8486204919017992585240) (lf 6494019617145101828134) (lf 118209782145171)) (node (lf 34638576050203) (lf 864790092957876276) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 126452293746760) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 7453160220494521352200) (lf 3277119) (lf 3277119))) (node (node (lf 12953297041) (lf 83569595187224) (lf 8781532989073698357310) (lf 12953297041)) (node (lf 56630687883331) (lf 837769594705231926) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 126450683117658) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424627) (lf 8191246156226359771144) (lf 3424627) (lf 3424627)))) (node (node (node (lf 106507) (lf 1035926879402246196) (lf 7674737328758622568468) (lf 106507)) (node (lf 8633859947400709554314) (lf 85770363273244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1053944574500208698) (lf 7449747535) (lf 7449747535)) (node (lf 132506722107568) (lf 1130500273828397082) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 3422773267) (lf 112159514984524) (lf 7231862351899992031258) (lf 3422773267)) (node (lf 12282405043) (lf 7822338316140471222316) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 1008911876358930496) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211535) (lf 1130517868967493702) (lf 3211535) (lf 3211535))) (node (node (lf 10268893333) (lf 6862999526919656341528) (lf 7969849215037097885734) (lf 10268893333)) (node (lf 69823216705583) (lf 918833288486420532) (lf 69823216705583) (lf 69823216705583)) (node (lf 105784551419033653416149022) (lf 1080976068271964236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 7305649318299359805448) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 8486457120597125791768) (lf 8560226106682844512324) (lf 11208532131)) (node (lf 57729259987013) (lf 1008906378532159542) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 1080990361923141732) (lf 7047258185) (lf 7047258185)) (node (lf 702645113813434392) (lf 5682263784414951669772) (lf 702645113813434392) (lf 702645113813434392)))))) (node (node (node (node (node (lf 548875) (lf 819738704125280280) (lf 7010429357724455305228) (lf 548875)) (node (lf 12013854883) (lf 8265105198911463276568) (lf 7969930297422576746566) (lf 12013854883)) (node (lf 57730333745223) (lf 100064014434358) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960523) (lf 1080992561886003306) (lf 7449960523) (lf 7449960523))) (node (node (lf 1269899) (lf 98965375664180) (lf 8781650059574266019860) (lf 1269899)) (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8633995063081749282874) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1130517866014703642) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 7305658335394219212826) (lf 14161191059)) (node (lf 12282388643) (lf 8855355984270085161004) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1053947873035321408) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 1130517869235929162) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507017) (lf 7896017195049270280216) (lf 7453367402570055188518) (lf 119307280507017)) (node (lf 96114251522628260181950494) (lf 8486457135990288580660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15034212558) (lf 1080976069211586636) (lf 15034212558) (lf 15034212558)) (node (lf 3375445) (lf 8560027915313891016712) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 83572212662296) (lf 6125012663782550487052) (lf 1597579)) (node (lf 1368103) (lf 1053925882802765848) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 8855392018564662329398) (lf 58829174317131) (lf 58829174317131)) (node (lf 925773) (lf 1130531058946473992) (lf 925773) (lf 925773))) (node (node (lf 7526974222789667537028) (lf 1035927979182309430) (lf 6494001593950499291158) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1053928083168247836) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 8855446063959214129210) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 128652189450330) (lf 7305658340891777351716) (lf 117110136283283)) (node (lf 4228309015) (lf 7084369478396991160372) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 963886874261880904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3440925) (lf 6051162634893771505672) (lf 3440925) (lf 3440925))) (node (node (lf 85772310036618) (lf 819738701776470040) (lf 8560226090190170095654) (lf 85772310036618)) (node (lf 5033746499) (lf 98964502954036) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 1053958868151599188) (lf 15101305041) (lf 15101305041)) (node (lf 3211615) (lf 7453250292487068925960) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 85771235917852) (lf 8191264172823892541452) (lf 11074084997)) (node (lf 319497) (lf 8633886960198017777692) (lf 319497) (lf 319497)) (node (lf 1053955576194228362) (lf 8486511180285328752694) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 110621361574202983892762670) (lf 1130488178797658132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 1053944576715079738) (lf 8560081966206000955414) (lf 1433739)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 1053947873035092032) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056379) (lf 1130525563669954602) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 126453166358630) (lf 8560145024297365651492) (lf 1237015)) (node (lf 450613) (lf 8855274923874838855732) (lf 450613) (lf 450613)) (node (lf 123709622509781) (lf 128649974726728) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522869) (lf 7674512142180183867400) (lf 3522869) (lf 3522869))) (node (node (lf 121506572181645) (lf 8265006119719660945432) (lf 7969876242132420296752) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 7084387493895012302902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1080981565830103126) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457383) (lf 8560145008904202862600) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 819754097288069172) (lf 7453232284685629177876) (lf 1630343)) (node (lf 58827831877675) (lf 8265006121918684200988) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 7822284280641524072506) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 1130507970141470742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940557) (lf 123154362794056) (lf 8191246163922941165590) (lf 14026940557)) (node (lf 132504104607889) (lf 7822284272944942678060) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531270608053633044) (lf 8265105220901695832128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 1130522266477199422) (lf 3383707) (lf 3383707))) (node (node (lf 963870385950048390) (lf 6715389545532692463640) (lf 7231916401692590342182) (lf 963870385950048390)) (node (lf 105015911276699) (lf 1008905279020531764) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 8855392030659290234956) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 8781325793804024987656) (lf 3178821) (lf 3178821))) (node (node (lf 15101075609) (lf 7822338305145354944536) (lf 7674755366246876266558) (lf 15101075609)) (node (lf 98531217821735768159698950) (lf 864791190053584950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 126452293746778) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 8191264170624869285896) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943997464) (lf 7674512144379207122956) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1008889885857890328) (lf 8560262136579375169606) (lf 1351717)) (node (lf 57729796874309) (lf 8265060179407863906358) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 1130488177992351752) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740152582149) (lf 864791193341919286) (lf 7010456384819777716246) (lf 24740152582149)) (node (lf 3020251149) (lf 8855401011470265925660) (lf 3020251149) (lf 3020251149)) (node (lf 14966989007) (lf 954865384040333370) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1130534358689366042) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 117657073041494) (lf 8560036932408750424090) (lf 12013756563)) (node (lf 1482805) (lf 963864884297777196) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1035933475868033088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 1130534361910591562) (lf 3211543) (lf 3211543))) (node (node (lf 14563877001) (lf 8486313005409049673752) (lf 7453376409769309945894) (lf 14563877001)) (node (lf 864796144299327662) (lf 963869282344288308) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018385) (lf 8486466160781729382484) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 7010510420318724866056) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 1053925885017407512) (lf 7453223273088327909388) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 8855491081263790243864) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 963870382527004726) (lf 58829979607107) (lf 58829979607107)) (node (lf 630829) (lf 1130488178260787212) (lf 630829) (lf 630829))) (node (node (lf 253969) (lf 1053942377691824182) (lf 7453232285785140805654) (lf 253969)) (node (lf 3154468903) (lf 810742495758942252) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 8855473085556978401338) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023639) (lf 1130517866820010022) (lf 2023639) (lf 2023639))) (node (node (lf 117108257235077) (lf 123154362826848) (lf 8191102056431446442020) (lf 117108257235077)) (node (lf 105015642841255) (lf 7896026217641687826484) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 1080980466318344264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 7231754255613330292744) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 819738703521300504) (lf 8781623047872106397734) (lf 1286173)) (node (lf 15235326147) (lf 8855446060660679245876) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 8855491114249139077204) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 7453277314084833198088) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 819749699509993516) (lf 7305586274501646270484) (lf 13221601413)) (node (lf 3288637449) (lf 819740898920677404) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921925) (lf 1035927976699265078) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058063) (lf 1130500273425743892) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695919) (lf 954868683179196480) (lf 7969849206241004863510) (lf 1695919)) (node (lf 8781505959783715651750) (lf 8264961094718503436332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 918839883811356736) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 1130511270421233712) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 6346382606463792283672) (lf 7674737337554715590692) (lf 84022336846697872777953286)) (node (lf 450585) (lf 7896071253637961613364) (lf 450585) (lf 450585)) (node (lf 15101272277) (lf 1053965465221333064) (lf 15101272277) (lf 15101272277)) (node (lf 3227961) (lf 5682272789415183171592) (lf 3227961) (lf 3227961))) (node (node (lf 6375596059) (lf 8855301930079440338968) (lf 8560226095687728234544) (lf 6375596059)) (node (lf 954875284410613892) (lf 7896044233139708969014) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 8855491115348650704982) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244399) (lf 7674728314962298044424) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4899151881) (lf 954862086109429812) (lf 7453277320681902964756) (lf 4899151881)) (node (lf 90068884478223274941366282) (lf 864776898818342940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989769868) (lf 8486367067296275890234) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192074449) (lf 1130522263792844822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1450129) (lf 126452897726536) (lf 8191291199919214952470) (lf 1450129)) (node (lf 8855301943827497320592) (lf 8486367059599694495788) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510599237829) (lf 8855401031261475225664) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 1130512371275055172) (lf 3326217) (lf 3326217))) (node (node (lf 1677910025) (lf 7822194189957278826520) (lf 7969786164642314584102) (lf 1677910025)) (node (lf 1126002723126591642) (lf 1080962874132201524) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 1008918473160212556) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 7453178234893030866952) (lf 3260743) (lf 3260743))) (node (node (lf 123158188490904) (lf 8633995044390051610648) (lf 8191327250706466537534) (lf 123158188490904)) (node (lf 963883583311200390) (lf 8633941017687197483062) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076843046387410583718) (lf 1053965465221365856) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359103) (lf 8560226073697495678984) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 954846692946640920) (lf 8781316788803793485836) (lf 1335429)) (node (lf 99517413499043) (lf 1080947480969560088) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259970569) (lf 8855355989767643299894) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764498567338) (lf 1130500272620437512) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 8191048005539336503318) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1008892086894460956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 963872583295090746) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1130507971080994852) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 1035945568885194763) (lf 7453340374375221149722) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 1008900881242652716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 954875276826345544) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 1130534362313244752) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 6863008534118911098904) (lf 8560181054193896308774) (lf 50029725442067)) (node (lf 105015844192430) (lf 8634040095779488186420) (lf 105015844192430) (lf 105015844192430)) (node (lf 193520556769360) (lf 1008922871206723668) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424599) (lf 7674593206973476683784) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 774704907143184412) (lf 7453232280287582666764) (lf 2483101701)) (node (lf 1035927981061849222) (lf 6715425576528734748700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 963870384271835190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 1130500272888872972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 918836587893719098) (lf 8781397859094644441110) (lf 385055)) (node (lf 7449468967) (lf 810742496966901804) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 1080966173606936634) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 123154363039840) (lf 7231916400593078714404) (lf 117110136348821)) (node (lf 135802505322647) (lf 8486322028001467220020) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 117654455763016) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195179) (lf 7969624018563054534664) (lf 3195179) (lf 3195179))) (node (node (lf 156132597465100) (lf 8633913979596758794264) (lf 8781505956480817807402) (lf 156132597465100)) (node (lf 14161633475) (lf 1080962874132430900) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1035945568885227606) (lf 15504007363) (lf 15504007363)) (node (lf 3309923) (lf 8560081958509419560968) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7231862348606289805445) (lf 918828891312324652) (lf 7453178241490100633620) (lf 7231862348606289805445)) (node (lf 401417) (lf 819740900799725596) (lf 401417) (lf 401417)) (node (lf 44535388872717) (lf 8634112154473037873206) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913796782) (lf 1130517865612050452) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473613) (lf 105562445217856) (lf 7305793441184017317910) (lf 3288473613)) (node (lf 62126769446957) (lf 819749698637578284) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 954868680159297600) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 1130522265537675312) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 702645110793535512) (lf 7969930278730879074340) (lf 84023517546408279781031942)) (node (lf 532505) (lf 8486367063997741006900) (lf 532505) (lf 532505)) (node (lf 1008925627905638552) (lf 131948912345160) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522875) (lf 7010438362724686807048) (lf 3522875) (lf 3522875))) (node (node (lf 10537345169) (lf 963853888912949272) (lf 7305793463174249873470) (lf 10537345169)) (node (lf 1630279) (lf 8486340043499488362550) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 1053965465221333082) (lf 131407277777123) (lf 131407277777123)) (node (lf 3482023) (lf 8781532959386884407304) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 1008905281637974068) (lf 7453367392674450538516) (lf 79174032212100)) (node (lf 129205167038635) (lf 85768618442780) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 102260621770810) (lf 5436465227) (lf 5436465227)) (node (lf 132507124957392) (lf 1130493676758532122) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1543675923) (lf 963882479772155980) (lf 8781650060673777647638) (lf 1543675923)) (node (lf 3691421747) (lf 918828887084433452) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217476) (lf 1035933474257322048) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293453) (lf 1130531062973005892) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 8633850929201975492632) (lf 7231979452087373643814) (lf 48929945329673)) (node (lf 69823350956091) (lf 8486421107193269551156) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 8855446073854818779212) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195211) (lf 6272631650169745866760) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 954846689926742040) (lf 8560181070686570725444) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 954863182198407222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 8855491120846208843872) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473791) (lf 8560289124092278980616) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335431) (lf 83571944144920) (lf 7453160222693544607756) (lf 1335431)) (node (lf 94569074278532) (lf 8634085116382599184408) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 8265096208204882935862) (lf 57730333745161) (lf 57730333745161)) (node (lf 876645) (lf 1130514566271811592) (lf 876645) (lf 876645))) (node (node (lf 112711552868493) (lf 1008906381149601846) (lf 7231862349700968775702) (lf 112711552868493)) (node (lf 96768634470540) (lf 85770363502620) (lf 96768634470540) (lf 96768634470540)) (node (lf 8781650092566125297862) (lf 1053944574500356154) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 1130525563267301412) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 117657073336406) (lf 7969903251635556663322) (lf 83418980732527781374738436)) (node (lf 99517749035156) (lf 1053936877919043628) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804250415255) (lf 1035940071326974024) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277083) (lf 1130531064717836382) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 7822239225953552613400) (lf 8560199068592405823526) (lf 85232590831888008332066826)) (node (lf 12953567408) (lf 98962758123572) (lf 12953567408) (lf 12953567408)) (node (lf 15101321433) (lf 8634085149367948017748) (lf 15101321433) (lf 15101321433)) (node (lf 3391835) (lf 8781397851398063046664) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 85771235688476) (lf 7453250294686092181516) (lf 4630618117)) (node (lf 319525) (lf 7822230220953321111580) (lf 319525) (lf 319525)) (node (lf 129206509461699) (lf 1053942375477100598) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438291535) (lf 1130517865075179532) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 1035930177937129530) (lf 7305703369191469744150) (lf 1187979)) (node (lf 12819243183) (lf 8633886968994110799916) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 105559156654144) (lf 123709085556881) (lf 123709085556881)) (node (lf 2015448) (lf 1130512369530224682) (lf 2015448) (lf 2015448))) (node (node (lf 7822230220957885309074) (lf 131950724382820) (lf 8191147092427720228900) (lf 7822230220957885309074)) (node (lf 1107986125593821334) (lf 7084387492795500675124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332425) (lf 117656200593480) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326251) (lf 6493920521460625080328) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230805) (lf 7527136356769936703512) (lf 7969849220534656024624) (lf 121506572230805)) (node (lf 46734412161093) (lf 1035926878798266420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1053968771877191842) (lf 1008923970986836054) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3506533) (lf 7453340364479616499720) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 7305649324896429572116) (lf 581639)) (node (lf 10920940892388130586632) (lf 819740902544556060) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 112713566560397) (lf 1053942376819408950) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1130493676490096662) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 105562176995392) (lf 8191237156723686408214) (lf 5436219409)) (node (lf 132504104607919) (lf 8633913990591875072044) (lf 132504104607919) (lf 132504104607919)) (node (lf 963886882651390098) (lf 8634031095177303195712) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3285391) (lf 1130511271360757822) (lf 3285391) (lf 3285391))) (node (node (lf 819738705199775878) (lf 8633778871607937433624) (lf 7010528451209908797478) (lf 819738705199775878)) (node (lf 1414164371814629418) (lf 918833285130944564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 1080992560946430024) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 7674521149379438624776) (lf 3309887) (lf 3309887))) (node (node (lf 15100780689) (lf 1035911484024619032) (lf 7674737351848366751806) (lf 15100780689)) (node (lf 98530627489893313900199942) (lf 864791188845625398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 128649974808666) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473779) (lf 8560181037701221892104) (lf 3473779) (lf 3473779)))) (node (node (node (lf 221195) (lf 1035926879670681652) (lf 7969885233938512265236) (lf 221195)) (node (lf 8633913991695816810634) (lf 954848888949997596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1080966172667084858) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1130507970409906202) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 1053954472319729740) (lf 7453223280784909303834) (lf 5570256915)) (node (lf 12550840499) (lf 8265060173910305767468) (lf 12550840499) (lf 12550840499)) (node (lf 990910679573102740) (lf 8486511185782886891584) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3244303) (lf 1130522267014070342) (lf 3244303) (lf 3244303))) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 8191210143922015158310) (lf 84122774184073)) (node (lf 69823216705567) (lf 7896161325630509187124) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 112158642569292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178833) (lf 7453223270889304653832) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 8634031073187070640152) (lf 8191327254005001420868) (lf 11476967587)) (node (lf 40136939708425) (lf 100062269603894) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 1080992560946430052) (lf 7584161865) (lf 7584161865)) (node (lf 702645114081869848) (lf 6051198665889813790732) (lf 702645114081869848) (lf 702645114081869848)))))))
set_option maxRecDepth 524288 in
private def p39015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca997c0fb0396016c23a80bd0dfe1b6c388814f02d205b49979347091a1d02997c073008a011c724532780ca4c7c12b932f1c1e39dc074804726894c7e34a92d1260e06e400a802903b2077418e807304364c7c99346d9a602088c98c82c900ca1b1c71b8393072e0c8c19a86d91cca016c1598081244e3b5406c847d26a239f499980fb017a1bfc36d871102ae053c28081730b0a167c76b53518d2a4d4236cce650566020434a8ed909121b6473e9351a5a24c1c0dc8015005207640ee831d00e6086c70b82511d291b660e9805b01f64d4438886d90db606c437f8e4f017a034c06a8e1703120114039535183a6016c0a7816902da05bc7278e17269f011403c46d98e1e1c4436c86db0e361bfc0cf80bd0ab2034c06c8ed31daa4d36045848b01a14d0e9a180bca6971f9438853498e221f9437f53438e024c5e934814e8dbf095c12c8e2684470b24071932903fa0134042931700ca4c043638393072e03441cc8323066a11d40dd8223050a4cdc11a85c526864d149a48eb91cca0acc02d80fb2696179403b8ed11c2e05bc0a787110e261b6c36f86ff0ede02f406e806d1daa0f8424583a71da54d2e76d825d00ee385a9a4c47500ca1a4434493490bd2123403b933f00b6095c3a0534980ca179403b933f04ae4d1e02d84750d8a1a4c3448e1d1c2a1d04245848f2496387c2978e250c1a142c6dc4741855a4cd471086e1817a19a416cc70305b21b843a053459cfa095c03b8e0ea6874ccc03b933f03964d0612b8e0ea67f095c706533da6763a2c0e98e5ca677072c0e78e70a6731834735533780fe020473d533581be036c710422383fa013434a92e7063a088a999ce7d03963992998ce7b0396398a973c08503824b9a995c7e90e194ca6995804326514cbe1268e7ca5d34ba4374532d8a16055a995c2c9010a4c5c14e80650d8e0e4c07180a503b201cc994d31f1d2a4c9e12b8e10a63f09341288e16a62f1b1c3629326a6031b1c3629301263e021498b932505924c3414e9327840a0a0a992d3171d4208fc75b5317a63e4c0414c8edd262e095c71453238396053a0ddc1bb260d4c5e98f804d00c24c5c03b532180c201ca98fd301263b4c3498c531b8fd61c6a98cc6c70d8a0a7c1518089058a4c5298bd3010d8e1b1405f80c307260b84071829f05464c560ff8282a6273c8423b92f6a4731134362927308be11747828ef91e2e017c23c83a307f21b5479084950b0e162c2c6850124714c463f487688dab11e402f81cf017a1bec37f86d50db61dfc3b684b30ae20f7a987c7eb0df94c36363930b857e0e741c95309808601da983c6c7260b021c0d452e18d2a1a240318065067e4b82981c10102bd1c263f58708a6034c0c980821d1d4209341ce8edca6031b1c34a868906360c74028821f03fa4c0475b8397067e090c1238e2902fe49e476e53038d8e0e4c980c2c9057e4bfe75b82431db94bf636386c525e3022497852fb830601d297cc45d088d4bde9138f16a4bf022c92f52f58dc21cc2979c2c9067d4bae36392eaa5e30b1413f52ef8d124bb62c3859f0d7d08969138f20843b087400b8224a5d704240d652e98fd21bea973c04b01494b96362848509024b8e78292731e1d4b8636380cb072d4b7e0618396a5bb019496dc2c925b307f411952d78d121af296ac065059207f411a52d381d60bb2968c6c7259f021c0d652cd8d121afa965c54f0d7d4b2636382cd07251d2e2b384f68dcb1b943a552c78a921afa962c20704121a72961c15b067d06ce0cc81b2a58304a495e52bf8d4e0f6428652bd85fa0c7295dc35115754ae635886bea56f1fbc37387ad0b254ad630086bca5674a6c2c952b1840200ba957c5310d7d4ab62c984cf0f624aae3c584e4a5531abc2a686bea54f013410f52a189aa152495052a58d4a1b4a951c129253d4a8609b84f8a53f0bfc18e529d8b224a6e3c487ed0f5d4a66098831ca52f134427247dd8fba1a1a3cec4c10cf51c9e393878b8fce1e2a391c79d0fe21c8a94ac0f101a14a4e30092918d5a1af2947c7f10f394a3630086baa5171434944c7870f271fc43c9528785ce0b7c06845bf805200ac2df52858d5614ec0a6850e89970b1413d44c38986031426552838a6a4a0626784e2a4ff005401583cea4fb0dac1b7927b811207fc162827ca4f301840758072a4ef15840f6407980c201e293ac56303d949ce04584930762112a938c13b005208821b7c6c706dd1d663f48758a4df03140f6526d80c203a40c48074a4d71dbc934c7d10e25499e17f831aa4cb0324066802e84030804101869ca4c7019c24983eea4c3022c3628e2524bf1254225525d8d5e1612926c06101e2493292dc0e9030607aa92cc49d01a1495e2b1846ea4ab1ab4360525388ee12da928c0e9030607b2927c0e900c249360c78074a497489c9185249820204f2923c56308e5491636286c71969490e30192418d5a1afa91fc061247b03ac03b523b80c201da91cc3df096648de3b492358fd21dfa296c121042e00ba294c52d0d1a14a2919c5a70d9548c670f85591c49489604583ab244948be246922d80ce0ea41f8522b891a1322914c06101da01da913c5a1091e161a912c4590916110a911c56b0d954886102827a8f771fb43dd521f8ac61b2a90ec7f10fdd486e26b84d9005d486610282c30475485e2b884d30ab5) (ReplayFast.packedGroup 6 0x79c0d48c491c8e15cc01a8e8b0b0e489c23a84991d0e3a0c06e92e9880a491605e92e900e13926455894b0ff623149228e491c8e49b40b78e449c931fec462924502ea22ae45587fb118a1b14457894b1a264f843638e0f1c1649b470681a903b205b492248ab8d8a22bc4a588c50ff6344c9f086c90d2a1b1c34980e9115607640c78a5b03520c7427c8e471672046c61248ab91561b2434a86c50d264914039804700920c7c27e8c511672309410a81191c91252e363894b25b3021c9e8494b8ff6344c9f08373073e1fec96c81891c1e2314455824704a24c0a455c6c512960dec45553039cee374473c52d9918a1fec6fc8e5d248a05bc9a78e0ea48b1b144d5837b146137e60319302918b1b1436388c51bf24b6472e9245278f04040be815ea5b719cc32c52d98d8a1b1c46381a90372491636386c50d2a491418e8b44a48b1b14363834717b137e636286c717b20c9c3fd4dd1857a4b623fdc6c50d8e1fec9228bd927de1fec34a831b063a37449fc8e7e9ba31b1c36288c71bf11fee9ea86c51ba222ac34a86c70ff62ce418d831d27724b6c9e38e7d27d30afc1cb47fb8d8a374417c83610eae1d943fd93e906aa26aa9f4c6c518be1a2435f854d0aaa30cc9ee8c48a7ab1b146e888af27d22fbc3638e7f27aa0d544d581d9035137469f88dd10d2a1b1c9fc8e7f010e4f4c9f753f98d8e4c341cb82c927ea4fde9e38e7ca7eb4c3434a93b925a206ec18e8029002a4c6410d53f18d2a0c6c9f853f38bca08e29f8cdd127df1a24362834f068e26445d186bf0a9a15545cb8bad09a615e49ee93ed8aba1fcc3cfc7ed0f3d37e636393d09ba31b144a68deb0d2a1a24363834f068e1afc5188bc30a9a155418e8dd10b0a37e409081290ae206ac74553eba6961ce29f4c6c707320e4434486c506960d5c62f8c3f13561afc2a68555186616142bc8ee8a7cf1c0c05e53e59cfe49b473353df8f361ed43fc47898fda1e22689c3990d8a1b1c68993df24894f8636286c727c14f8e3348cb2a7c331c4689c6c527c20dd41bd8d12a7c31b1462f837717dd4f7e1bc8bd8a7bb1a8c2ba86d2a7b73b8c2418eeca7b3021c36286c705024f5e01492d0a7ab49b404386950d121b14363833d16724f4e18e93d1820606b20dec0870d8e06f29e7c0870d8e00cc01a8e391ca206f608181bd03554b9e07192e6a6a31b1416684910cde1962748ce7b0c1a3a1216cc2d105b2088c9708243049a095c74893511c254f3607492fa85b31a5434486c7059a0e5c16c833f0486093412b8e911c26011c9e5c18300f14f261218eaca78f090c73c532fa462383a994c2431d650b6636382cd072e4b8497e86c5066a4f1c32b865d046a197c23a8491093a00a40fe92d1266e4cf43638397066a0b441c98399265e4ca402d824d1d2638c474e82a701b20b629e3c6890bbe1af29e2c6c5244e127433e8658a787096478f53c1892203429dfc2a705523a8a996c49d0b0d1d0602d8ec71d7e1d040e9932ca77b093c74853bb81c24dc29dcc10325a14ede36286570cba197c23a82d8a62f4c5c02e87010e5e02f431f822aa74702f498787368e6b1fa439a538da7464e3471a53b581c201ca9d9c04700f14ec63628ec124e63afa9d7c6c5088e4e3c226803301314eb60fd85cd04554eae3f2872ca753398c7268e15274f05ac0a753a581b6035c70453a385220a2474953a18fca1bb29cfc6c51c3e49cc70e539d8c1a3ab29cdc6c50906121c75692731d554e6602d80bd2692055a9cbc5010a16162c759539581be02f29c9c0f10b5207ca99ac0db01ae4cd497c8e08a7230ca462b538f8d8a022c93984471c76117477e538d850e38c29c5c6c70d2a1a2419f8396a7133ab42e68efaa70f1fac37953859d5e4be471953838d8a39e474285cd24e63a0a3f7d36d24a11b9e37387ef0da54e0677e937b1e254dfe02680a4a6e7018c0219372a6fb1fac39b537b89324cc29bcc6351bcd4dde37d87e90de14dd602780a8a6e7038497d5371810a010c052536f8d8e1b14658863519592a8e3638de5195e0664551536d80c64bec9b5c6c9008601140e452f989164be29b4c483090e3bea9b3c7730dc702f437187048db71b6c9b2c6ff01794d8e05e83e10dfe4d863f2876ca6bf017402f8eaaa6bb07d4141535b80c64bea97cc0850d8a4be29acc16f029d4d5e1d3850b07cd4d4e0148282a66314942c5531f8d8a120c24392eb9da649cc768526d810e4baa370c04524d91b669398f008447088c98c92fd0592019498086c70db23ae471a82ad00fa035c1c9839706460cd4731874126a61b8498f93308dc3016c12b80bd1c2a1bfc07486db0dc24d56388814ea6a711f42448ec3244e3b1a3a0c0f501f64b4473d46e182d205b403980451c991b6636c930104464c6497e82c900ca1b1c1c9839706460cd43a08e2d0dc20a1c718935104ae38229a8c0e9264d4d1602392288dc3016c1cc82b301024d143708e3f01e2095c704824d1c624d1e023923a8dc3037c23e86e085b30b6405e53458396074c7178e41260e06e491381d91c5619ec71f816d0cd225e23a0c741265f019499f824d01d2397c993c04700ed1d0614483990102019402d93270396095c126932f01e203a43a0847d1c414cbe06b828907320acc04086c70d8a4cbc06880130116217442988630332183441b8e1f03b2)) (q (ReplayFast.packedGroup 6 0x84a5854a5850e0b62a2bc01b0ab23b8c98682571da5006e2ac86c50d8e0d74a52801f0036008406580cd0506515aa61c39729830cd41238eb2a97f4c3476c54bd8d8a1b1c1ae8ec7011220b416394bb85063acc0ff82411d3d52e6786824b1d5952de0458497088e112c06883ab01c611caa5ac6c71dc60b341cb8335295952ce26080d0a963038c06854af905a52b61238eaca94f4c3476954a58ab21b14363835d294a51c4044882d058e0a0c0ff94a9294d52ae07382a2a9531b1c04486c5058e0a0c01684970895529ea4c8eaca94b0d742ac8199033601fc02c86c507ae1214a4e84a101e21244a508ec1291a022c22380d5006603442268099054a4fc2a4ec5590d921b14a51808b092e111c225844d005a0e841d58473293a038ca4f80d1058e3b0aa51c6c50d8e3b04044882d058e526aa50c4910d221a243628089105a0b1c32c865d0cde17baa4fc07f0dab037420286d4a93b1b1436382a50556034414180e51d71526e1418ead03fe52661208e9aa92f1b1432c85e71da219cc77e54959e42142c73a54938d261a241eb852f1d76398c7638ecb0a161b346de54919c824be478954518d8e5142a47ce4325f23c5aa24cee91dca38e42ac9448a91b3b1c71a8ec30ab24be4760548b9d7219cc76154898d9a181c6f5548786ba068aa42ce671cd6520ea29945aa8471b34a1154818e0a02f2a3fc35d28ab1834a299454a8fb39c42ac8e6aa8f739d42418e6aa8ef4f5475f85e728ed51e6a3c82b105663b842f38eeca8f34f5475d8ebf0bce5082a3bd3b109063b2aa37d42128dd51d6a0e9340a5c71b1497154738d8a3b8477492730ab23b8aa38d3b10ab23b1aa37cebb05663bb2a36c44b28b20eac76f48aba66e1b1ca368ca3034603ec455546da8020d747318ec70d9a142c2c0546b889a111aa34c40502d601c2a33c44d096551960b58150a8c708e4174832307320e02a30c0170469517e456945d9d223a3aa2dc60d086d50861589420a8b31bfc3f2876d074200b402c83ff28320f82a2bc44b1d815156138862f0865179e36285e6a8a70ac41ae800b001a068c2178272a8a3142c3668c96a89f49cc785544d8a164e629aac7e526a94da69b48f0508fe3c3aa25c6fb0179512697c8ee2a88f50941558ebaa88b3b6c2ee8ed0a887101425c54418d8a12042428ee3287f49cc770543da87a0adc15c8ea6a87b3adc15a8eec8db31b6478545eb9d860fd426486750bd5506e2e6941aa8731834a1c543b8c1a327aa1cc26f0c5e10d2a0ad415017950de3068ebaa86b1fb43edc7db0d0d50ce0b79340a86307ec1ae828504d950be33a82f0a82f1b1ca0b837506f2328aa16c6c717ce33ec1bd8c6aa8570d741c054298a0216342c254279d964f4c7504a87950e39f2a12c2b1054e3b322f3c5e70cb9508e3068f0a837b00cc01a8e33037a392aa10c2b91d95507e1938ee2a83b0c9c75d541b87fe0f82a0cc5c504694b9624492e4a82f1b1c621837717a1505638094138fa21d72a08cecd06563992a07c0fb039602041ae832b033a4d04a06d34b0e39502e6898c70a61f003c05e930f0dad5026381826d280f1eac39e53158ce2195a74ac6c50d8e3a5475c808926295006a008e8ea7a707fc9e954058a3a17caa01c0630a320582a00c35d1d951d7e0e6807f0ebd4ffe11081ff053d4ff615d8ea2a7f71d8c3b953f98ce20bc214ac0850d8a1b1c14a827e8ebf0e040ce875f0f561c829f8d37701794fbe37e80bca7af3ae41ae8ecca7ab022441653d38d8a1b1c044829305014f4602c80d5012e01c49d0d3a10de94d0607d814ea59b134c2b8855c9d1315c46f94e4780ca37424a5c2bf072522b60d483e9129649b434a868903764c7419e464f8c9e1a4434488ac9297252c12883e924da06a434a8689067a4c3412b8e9492970fa404386950d8e252c9eb93d3043505de0bb81711c89252e04386c7002a06b2456c5e9091a19da417c2bb050520b636286c711591d4e3f6875290571f4439d43e987d239f49a0894b10564d3c72343e99056391c1f487cf80c2011491e43e99c1e4c340d486950d120cf40d486950d124b344158e4702fa04040318e7f00b21b1436387cf146226dc416882f06fa0dfc744825104ba03bc73b8e8d02c2034402881fd0a0211d493283e9046a0e8474185c50bbe0f9c747876d0d9a1f9474586ff244e02f406e8e869d134dfc0d447cf83521a54344833b00de20ac723817d0202018c73f805904a209740bd8e771d1a3a240b081fd0a02146428e82351d163a0c2e285df090a0f94747876d05721b343f287cf0c8d4dfe34a868906754c0e3b186f8a59b0af419d4e498e7a1eac37b4a879cee039414c82e8905720ac4a5c1a912964b324afc08501ca0a649bf494b8d2a1a240c781851c1e0cf412b88c5a61a39f2371c6e30f0922b610282c30505220644089911712045c52348819102045408c8a86910327fc08d895e9057044c45686890d8a22041aa8315105639dc35e93b31c1e091c12b8e791cfa0af40fe82350bca088474189e100aa0ffc74048818d8a22044c881751c1e03a403d48ad8d2a0c72455ce710d9a39d23fdc2bd046506a60d488c50ff60dec4a586950d8a0c741a38bc291531a24349852f030a149a0d4c94b118a1fec68993e10d8a1b1c4548c5f115a30fc457837d06fe22ac724816903b2) (q (ReplayFast.packedGroup 6 0x3b04159845925ca073c03f8059018a537405e80db01aa3b4c71e930d1dc60d74366864f05da0a641288e9a8c9f123477d86c70cea193c78685c71961537600d85591dee3b0422c93f329973b8c12394bb1d594fce38187ab0fa61c043e8875d1e1e0acc97281cf06ba1b341c1839927e60e6c76953f3891a3bec0628f0f05e2197c33a86450b8e3c3277bc55927e5116600d855925ca073c03f80591e0e037422c82a5017a1c043e8875d29363b0477b94339dc60b2415f94b89def15647838f0f0d8e0d743668ef7057a50ca77bc5591dee3c3aa4dc0c7105a0aeca5c44598ab2006c22c93f31d8252b4032949b1dc652ee9868222a9373c1c78786c706ba1b3446580d101de50ce33d8ed30cd232da9f9c6c50d8e526a22cc5591e0e037400d8f0f25ca073c03f80590d8e0334062849f07ae116476082b3017a1bfc38087e50fa21c443ae93f328e60e5c19182471d5a0cd4a19947ca7e7156478782b31e0e073c1ae86cd07060e1c1cc83231dee52ec9f98676a9771b1c65b866905e23b4a77bc35d039e0acc36683870ab21b561928eac88b303242ac86c50d8e1b5200dc6c508b2006c0459273092e111c2258f01089a0e841d58ef507fe52ec7898ef72987022c24b86c508960084a59d4b30cb152ee77b847901ba1b1432c865d0cbe171425a92372969006e22c8ef70036124422c86c50cb219cc3378ed904b63c7a00dc45900363bde16082cb2981006e22c8f130d8e006c77b8ec72976073499d94c31dd1530676c82451d6552ee362865d0b8a116478594cb1dd252eca60937588ee01641d39374a9971b1432e85c508ee037403f8059056202f437e86ff0fd61f9438d87370eda514ca5a94c19e02179c2ee8eb304963c7aa5ac05926eb10141f04ef78d8a116436380891ded006e22c8f0b1e261b1c06480c509363c04a5a8ee9072e5274763801b29824cea00dc40508b23c2c1d3847701ba006c03f80590d8a52ec1f085c50cae197c9ba82a71db219c4a5fc25d1e3d4dd623b80bd0df61bf43f487eb0efe1cdc9ba54bb9e1611dc06e807f00b21db43f286ff017a0a9ca5f54b588b2126c7808405074e0314064847701ba006c03f80590d8a0734a4e8ec7056202f437d86fd0dfe1fa43f587e50efe1cdc3b683e10b8a195c32f9375896a1134215844f08a609c477a8e41050a4dd2a4ec6c50d8e3bde41694ba88b3532ca4e82cb05820a9406780c70ab2073c00d807f0d8a5374939844725f2116422583a129ca539c33784bd296a3bdc77784171e053bde20583ff1ded539e36286550b8a531c36dc059090a1b6ca7154e581b6035471b54e380b21db41f083ff1d52091476754e19d72537e1228ea2a9bb0b2c16094b885170a2c13654db888e112c22683a1293d532ea4e82cb05820a9406780c70ab21b14a5c9273088e112c22683a1299553660e7807f00b2037423d949f017a3bbc37d84110fd2535e3bf84b4a997532ca6aceaf29a3091476a54cba93e531e75594c5848a3b42a5cced3296f0914756549d8ab21b14a62949ca95f1b14a5c549d8d921b14a57949d011652daa5ac6c7190215cc63c549d8d8a52bc32e8659293a156477194b5261a19f42ef938aa95f5274a578559039e01fc36384750936125c77d8ee3296a3c1c1cb947d01ba0c8c07d850b27320a9ca5354af8ab21b1436394af0cb21974a63808b088e52a4225844d1d863aec9d8802107420e4c943949f0cfa3ae42ef93bea98f1b143638ee31d820e4c044882d04fe3ab417182451da552be0648497295e3b02a4ec5590d8a5274a62c4910cb2515ca5cc08b08960084a59545789221b1432c86730cde515aa55c6c50d8e0224141801f2955527636486c5293a022c24b94b7a98a111aa4ed49d056252dc2ac81cf003601fc02c86c528fa3c1c07d80dd08f602f437d86fd0dfe1fa43f587e50efe1c6c39b876d0e5a0674a5c86590cba197c2e294d31df6179c756832b03f608aaa5ccf0708f6037406480cd018a126c77d84052832532c136549d8ab21b14a63949d0116125c010844aa96f156400d86c50d8e018ca5b84910cb219cca5594b31d823b4c07880d1010a38f414f828910a552ce362808b2966111aa55c6c50d8e022413f828301a207fca5554b780c6006c36486c5293a0ac4a5b8559039e01fc02c86c51e0e037423d80bd0df61bfc3f487e50efe1db4a6886590cba197c2e294d31df6179c2ee94b8a9a711ec06e8059080a12e42b883e4a9a301fc2ac8f0701ba073c02c847b017a1bfc3f2876d0dfa1fac39b871b0df61fa43bf86e900c60324062849b1df61014a0c826d2996067407a800b0002533e1ef8071299b14040b48160a83301640fa800d03f60f84a0c8eaca99706bc364828529960294055804f08d1532e783847b0d921b1c2378e3d012a322c2b984b2a93b1564a6394a9293a4ec2a63c6c50d8e3b04a4dc0890dab20b4a4d401b803652f4774930d04ae3b6200dc199033601fc02c801b0daa1284a6382a505820b3416394491d76510476680d500660a249f88096a98f1b5424886c50cb2531c045844708961304a64c02101a1531e36a84910d8a196433786730ab2515e769825b1e191b5600d807f0d921b14a2b808b092e111c225844d07420eac239808d298e0a9416694490daa51caa63c6c528ae022c24b84470d92531622583ab08e6) (ReplayFast.packedGroup 6 0x1f443ae86ff0fca1db437d87e90efe019436292731e0a3c5c550838707060c8c1cc88c91953171411c48c980b202f437f87e50eda1bec3f4877f01161b14a5a94d30742197c22586db818a0bc225fc64f08b2006c25f88c90db6036c06a80dd28920afc65446db8036116432784bf1192381404586c5019e112c1d583a1054a49cc97281cf00fe016405e86ff0fca1db477b82bf298e1b6c2e694e29def006c702805928e63a9ca0d8ede9193022c36280cf08960eac1d08447089a0a9434492730d2217cc13092e5039e01fc02c86c706e60d7416788c9017a035406e938f291e1b3465885cd2709232615286890d2217cc0e786c50d8e1c043e8875d11921b341c38cb1196a18cc65b94d904523aac75785c70cea3ad2464c7010fa21d7437f87e50eda4b9402c8eb71e0a3be477b83ff0af20f7a25fc459119212fc06d80d501ba51249868ca8897f193c00d88c91c0a0acc362845924e6022c97281cf00fe016405e86fb0dfe1fa43f2877f0e5a52bca6384bf29da50cc245844b00424a52a76d2e500fe073c70282b300b202f438187ab0fa61bfc3f2876d0df61fa43bf94e30b9a534c30e8646a9c7095c75244bf8e5a1db404586c50ae62a84a19922509165234223844b00420e8406894e3097e18ec31b8df6a95f006c972807f039e193c4648e050566016405e86ff0fca1cb43b686fb0fd21dfc362845924e648e4a7694ef295d53c62e694c8a95f01fc0e782b300b202f4a5794c8a9df1b149398aa11dd953b6a198efca95f52bc77654c9a61a3a9aa57c7030f561f4c15985cd1d4148e604586c5247150ce15980590d8e3abc77281fb0b9a0e5c191822a9ddb4c3477048c980361a24362845924e61a442f9864f039e01fc363835d056250cc3668cb1196a18cc65b948d1192037477648c98d9a1b1c3628cb50d1249cc34885f3196218cc65b948d0cf64b9402c80bd0df61c043f487d10efe1d741c3838307322322a46c48b295d232636686c70d8a32d434492730d2217cc6588633196e232404586c9291a111c22580d1295e527e1d580e508e5523636686c70d8a1a2493986910be632c497280c50916527c2e6948d1d5d527e1928eaaa91b1b143638cb50c66101425c858d0ae207cc4548c96a86750cc06a80dd291d50ce75b82b125ca016405e86fb0dfe1c043f487e50fa21dfc3b6875d29b61b149398f0501164b9477b8aa11e2e48e624580f32992112a550c059080a022c36285790ae60f7c25983a1089a1122327c01b0c9e2a849ea94bb1d752a8632788cb15420b1415d8aa59d4e2a8e1228ecc9543232c00d864f1c0a1164a198aa1287a0ab415b930d1d492a86362808b0d8e0a0c0168449089a112c24581ff04fe0a1434492730d2217cc97281cf00fe016405e86fb0fd21bc43bf949b2472117c14a80a30cf62a942b98aa1154612dc776ceaf0b9a3bf2550c6c50c6a18dc9b78199154138169808eec9197091c751464f88b2022c00d92e5039e01fc02c86c51196033c152844708961134016801907420eac32793d5057a51c475e8eb9293e00e406d948d017a023437d829f0fd21bc404d821f2719193e22c808b0d8a232c067844b005a0a9406586c71c0a0aec140864f29d7036c06e8ca9a9ca4be476a464f850a006c34486c508b249cc34885f30116112c1d5802b088e4b940e7807f00b21b1c34980bd0e021f443ae94db0d9a2a9425092f90c9e32d41c38cb1064618cc65b84bd195215c464b852f0a4e06140af464f80fe016405e86fb0fd21bc4362808b088e11340cc809d275e38cc71b85cd0c9d2a9636486c50d8e11cc33d80a3154a066465a8cb10c6632da552c6c51549536e75b9459848a3b72702c45901161b1446580cf08960e84223844d054a006ca388ecb293e381406a948c91971164045801b25ca073c03f80590d8a50cc465806527aa51c4a1080bd29b648942458ebd28b2112aa6dd3d52842022c3628ec329ba0314a6d54e98d8e3202a6ed3d51d861014972807f039e0164a1080bd0e061eac3e987010fa21d7437d87e90efe3b2c36686c51d421714a6e867b1d7219a470394e78c4212d2a6ec06501161b1411c8235064600b41c2844907321134178865f09693a867508646a867022c36286c701a6036c06a80dd291a0a0c00f80d109163b5414a8e3e9197006c1b9943d0d121b1422c92730d2217cc04592e5039e01fc02c86c7017a1bec3f486f111961b34702827f05060a1401681ff08961124245844d2866066465a8cb10c6632dc33d82952472526e019809aa86711341428059017a1bec3f486f10d121a442f986c5013a48e414a80a30cf62a965548aa70c662a9291cce33048238c2702c6cd00364b9403f81cf06e650f402c80bd0e061eac3e986890d8a116493986910be651c475185cd1c0a3a8630e86449197022c03f86c50d8e3b2c13f8283050a00b40ff84491d42113491c80370136390a22cc55908b250cc2ac88cb1d821164152801b1e1e4b940e7807f00b20d74366949b057a3b4c06d80bd0e021f443ae94cb87360e0aa4dc01b0ab23c3c36688cb1d820d74756832506e61a5434486c706762f7277bc325070d232e22c85592935193e05e87030f561f4c332864488b3116400d85591e1e3bdc32788cb2995529e06d94a691973b04363835d0d9a232c46492948c9f006c2ac8f0f1dee)))) (q (q (ReplayFast.packedGroup 6 0xbc41c2c39907095346a2c82b9039a006ca75842929a2006c0e682b900fe016405e86ff0fca1c44a7994f980b23aac9bd84991cc2162c07d85010a2e05440b88eb0a9e70ae402c80bd0dfe1f94388837329e6033c2c58501298a4dec28b824529ef0164a088ed71cca05c40aa54f5a44e3bf2a79c0890d8a1b1c13f8283003e07fc15194c5093252c2a68c2b9039a1166a5c807f00b202f437f87e50eda0e9c22c8ea529a2033c2c585870a020f7c204840529df3ac42ce8eaea9a3022436286c7050607fc9de4459874e016405e86ff0fca1db42e6937507ce14042c5848f29a110a6044807f00b202f400d86c50d8e0aec9e9829504fe0a0c142801f03ea1164a7684291df553b624c8e3181de0342214c6fd0fd61b5c37d87e90de201fc02c8e991c7600dc214445980fe016405e86fd0fd61b5c37d87e90de238c401b82411d5a38cc1d384589c631bf43f586d70df61fa4378807f00b23a6c71883a70066116622c8096a9d70ae403f81cd00b202f437f87e50eda3b0475194ed1d7e4dec24c94eb1cc553b602c83a70b9a0f9c9ba85011d86123c2c55459803632a47658089105a3adca139458a9d7162c07d832b0a024e62a24c48f0b3a161aa13cecb011220b475b8241284d32a60e6807f00b21b1424e85870b1a51249ea82cb0bce196432e8ebf2996197c2ef8ca91d921da43b6840b0fd21f943bf86ff097202f4155948aa893127432794912892532c77a94e0a99752bc77d8ebf08ee528477e54af87ae11fc23c8ec129423c1aa48c2ab056a3a92a24c64f039a01fc02c80bd0dfe1f943b68ca9298e12742c58501039a01fc9bd8ef51d4612fc7314ef58d8a0b1c32c865d0bba52ac33e4ca9893a162c280858700b21b14a5183a707ce0f7c2e28409080a19741638ae19d861674762464f893a162c28081cd00fe1a4434486c505a20b0432c865d0ce217bc033937b01de03440448ec11d46522c73182b508ee12fe07d82d786564e6200dc01b05ae12fc32788bf1dd22b84a2448bf995201fc0e6835d117d32a606a80dd292122fe79082b329961b149398f01090e022c02c80bd0df61bfc3f487e50de21ba43b6872d117e52bc76c8ef529d23c4c97c848b19523902a74c6c50d8e1284334867b196e18ec6594ef580b202f437f87e50eda1bf43f5873707c2093c00683a31d3e09b477a81fd00aa5366142821ea95f1b1493994cb1e423c0424382b300b202f437d87e90dd21bfc3f2876d0e5a22fc03287010fa21d7437e87eb0e6e1dfc15e92391e2652bca5a85c5046a08e40fa832304e618ec1c354af8566022c36283a1001a1124139844d29d218d425a48bf9e420acc780848700b21a4434486c71d6617cc0fd85cd045622fc1f083e506460cac00185011ce201c40b481648c9f0b5c25f8ec7011620b475994af0c9d532e36292731e020ffc2028ef5244a3c4aa57c08b0576527225fc01b05ae3c8478584bf01b6035476c8e41261a3ba414a8ec70c1a0d74a5754bb8cea3c7aa57c6c50d8e52360368c7ca8ff3acc79086910d121b143638f0128cf17cc77bc5cd19590a5615d8294897f006c16b8f0b097e3ba477b9449a9763aca77bc2d715c34c3432744bf80360b5c790848300fe01640e682b9017a1bf43f5871b0e6e1ddc25f93d528fe3b1a25fc01b05ae3c84241807f039a016415c80bd0dfa1fac39b8eb3097e3b1c306835d03f609ca25fc2d71d66006c790848300fe073402c82b9017a12fc327c2451db112fe04486fd0fd61b5c37d87e90de20b5c03f80590d8a1b1c15d829504fe0a0c720828503ea00cc214d49b012e10a422cc197001d0b5e00d84590c9e12fc16b8ae101aa0374a5d944895c3193c00d8459097e0b5c70282b301164b940e7807f00b21b1405e86fb0dfe1c0c3f487e50f561bc43bf876d0fa62b841118ecd28e62a847728ef7289132a61448ca895432a84334941b0c852b8600d92e50c9e116425f82d715c23812a0dc08b00b21b142028ea10c66519a750c40501160164362941a95c30af491c807f039e0acc46486c524e63bb402c80bd0df61fa43bf86ff0fca1db415e8ae101161b142028ea12866519e25c84b50ae211341ef83a1089150ce36293858c663582750c059017a1bec3f4877f0dfe1f943b68ae10e061eac3e98ea095c348e4a7788c9a61a3b9216bc1cf00fe0d7446482bd29d6022c36288c9019e112c1d583a1005a0af4158826124e64b9402c86c7017a4e1437d86ff0e021c0c36687e90fca1f443d5877f0eda1d743e99433070e0e0ca3392f9053e2b84a578645291a0b5c76854af864601942e28236a91b016432283e105ae0ffc76748c99192035406e948f0d9a1b1c0368c8091930ac413086c524e64b9402c86c7017a1bec37f87010fd21f943e8877f0eda1d7446493850d9a0e0ca19946725f24894a46829f196e2b8416b8ecf19020ffc768546787363b52a19c6c50d8e32d4939808b25ca0164250867b196e18cc3348ed1080a506ea5a83e5074215c4a338448a70b4b941588059017a1c043e8875d0dfe1f943b686fb0fd21dfc37886c524e63c1476e93851542532a9c2c08b0d8a523c78b8ef78512122c654d46b293523269728059017a1c0c3d587d30e021f443ae806511921b341c3838306460e6465480650c8a197c17880e51ba20a8417548c9a4724b9402c80bd0e02) (q (ReplayFast.packedGroup 6 0x49cc0108eab1de6510ca624f098c4609b2779c6c524e6108c971847d29e90a960cb801b059e12542c386c5090e11e41528c7105961aeca618ef1a8b21962638c08b0d8a12542258021288626de91394d4884b10241ff8ef2854b4bdc00d419780360b3c24a85870b1a162c280808b0d8a112c1d583a1088e113493982a50562073403f8059017a1bec37f87e90fca1bc43bf876d0e2210947778039032e53e435d8ed1136e4e3c144809a936f104425946bb81161b1422583ab0042111c15e923901a203949234197859e022c362801b092a112c1d592730b0e111c22683a10b16140415282b100fe073402c80bd0df61fa43bf86ff0fca1db42128eef00721bf43f586d70de216340fd84bf001e39a40cb8519275e3bfc20d84b2884b016475483df08120ffc779859d1de10b3e152835d039a006c03f8059059e11d42c585010d76109477d806726f6145c7358f0901f605c40a887130fa21cec4db85e71e1e11f4a7d45e78596179a4dbce6b08ea0ac41b986950d121b1c756834303f60cac139888b17ba18f41228f0f28863b4a212c01b054a0b3c35d84750b0e0d7436286c7090611dc212842d190e26dc97b82cb292e0b44a8049b788ea161c2c583730ade1a5434486c50d8e53d49bd85170686344c63881e7244e26dca8581711e21540636286590cba12f477e85dd0cf9510e34886890d8a0b0432c865d29da540a35dc47f08f253ea167c2a50562073400d807f00b202f437e86ff0fd61f9438d87370eee1c4416786bb1e363bec9bd84991cd6162c07d85010a2e05440b88f088d770b3c15282b100fe073402c80bd0dfe1f9438886fb0fd21dfc00d94190b16140478e8f0329f21aec25f8efb26f639aa781c5870b1a1b14165865d1e06494e2ef93c49e3b50642c5850100b23c14a80851701f605440b88f1c9e070af416886c5292e179c32c865f0ce212e420e8f028d77006ca0c85870b1a162c28082a5056201fc0e68059017a1bfc3f287110dfa1fac39b86fb0fd21dfc1ae856f0d121b14a7c81fb04e610ac25f95012886542432a865f24a6542c2ce866f0d75542e9c08e6caa130914a83c24b2889510e1609442aa033c149bd8e74897f073403f84bea887506402c80bd0df61fa43bf83730d2a1a24363944329fa3c14033937b29da0d0c73a832b111553f636286590ce619c41258f14a88750642c3858d0b161b1492984b30cbe106c32c8f1d0a2e3c12a0cc499093a3c12167c2a5056201fc0e68059017a1bfc3f2876d0dfa1fac3bb87370e360d7400d82cf1e3650642c585870a02539ca2183dea9cf10242028f090b3a3c1aa21c73700fe00343048272a8330a94158807f039a016405e86fd0fd61c6c39b8777059e3c6ca2180650dfe1f943b686fb0fd21dfc1ae801b019e123c7838405283209cc136828529fa3b4c33494e6a9fb101406280cf00ca01fc0e68059017a1c043e8875d0dfe1f943b686fd0fd61c6c37d87e90efe1ba4a7e94b50b8a518aa7ec0c5019e01fc02c8003001601c40ce8169035e0bb432f926f28ab163425c5443859e0a94158807f039a016405e86fd0fd61ddc39b871b295a3c6e1ae82b1039a01fca2a42cf80361b14a2182cf1e363c3c24e82cb0cb2515ca2cc65d0bbe19f278dc2a5056201fc0e68059017a1bfc3f2876d0dfa1fac39b871b0036514ca8380cf0596162c2c3850107be10242029458859f510ca5c82a5056201fc0e68059017a1bfc3f2876d0dfa1fac39b871b0df61fa43bf835d04c20dcc00d86c528a653f4a1494d10b16161c167850107be0f9c20584090b8a1954a80859d0cde3c6aa80c59f1e21510e15282b100fe073402c80bd0df61fa43bf801b0d8a540415e95071e1e127432c94570b0e197c783858d2885541e03282a5056201fc0e68059017a1bfc3f2876d0dfa1fac39b871b0df61fa43bf835d00361b14363945329a210149ba8ea907be1714226842b08a61404a3088c704e2162c14280c5093a02a4721550187ae006c34886890d8a5404787849d2a0b0b0432c865d2a0719c42f75501854a0ac403f81cd00b202f437f87e50eda1bf43f587370e361bec3f4877f06ba006ca2994fd285253442c585870582140478b83df0b3a53fe2048f1ca9fb01642028ea907be10ac28082730b1607ec24e8eb6a9a3016436294290b16161c28083df07ce10242e2865d28b33c5c2ce8f1ca853123c24e8f169d53016420283df285212ca152c1cd003601fc36286c728b2022c9398495089600b41528ae1105a52a414182bb298e121ca6d4ae188464ec423c92271d850a9624a858b0a02022c362844b07560e84016927306e6016436382a5105a52a4141943d057602f437f87e50eda536ca63805907be0f9c1ff85cd1d510a9624a85870b1a022c362844b07560e84223844d084601649d88ebd15c20ffc3b4876d0fd21f943bf86ff096602f476182a529865082a2cc01b28b2534423e848329f7489c78354d1a8b20ae40e6801b00fe016405e86fb0dfe1c043f487e50fa21dfc3b687110eba53449ea8ec129e63afc9bd84991cc6162c07d85010a2e05440b88ec4a9e74f5402c83a715c2123ca798ec31d7219a420284b928520f7a570c0590b16161c28083df0812101457054f3857a0e9c9ea806505720164062848f1d8610149ba83df0b8a14042c2858d047212e4191865f0c6e) (ReplayFast.packedGroup 6 0x1f9438d876d032e0f7a214c4290b963acc2858e6088533c7c2858e72855b0cec0b34197839a006c03f800b074e068c1ae94a28037006c0cb82ad01b603749b7930d29890ab600d86c508520ab438284410592494c11142ad855a006c4db8705855a006c0cb88c88883006c0cb936f055b110421481970e0a5414702847d2a1a088c76682ad2a05543638282bd261a065c21484410e0a5414702847d28f2540aa82c4a10d8a0b2c2f386590cba3b842ef930d0cf91c16220801b0852162c28081970e0a381423e9505261a3214a63937b2a1a543c0e582451cc1543e23e807f00b202f437f87e50e220914a7c550d80fe064c75293331cca03ec1949398aa0b50f4a81c441003610a42c58501032e01fc02c94fb9dc24dec28b8e671dce03ec0e5817129e302f49a481508e0b006c0cb84290c721284220870529df1b1416686590cba511633e85f50bba3bb4a224705832e2a9231cc4a10d921b1478d82c100ce49cca768659010a19c49868e3908de3bac7718453083a2382220c01b0852065c31c84410e0a53bc111936ea9df006ca74c6c50596494e929865c8e0b110431c8429032e006c03f80590e0a38142439433190a1db43f286ff017a066c913868907ae1a442f98eaf0cf61734643538f87420e9ca648f068e0b110431c83d70852065c00d94c50e0a0b349b7d2271dc91c1634886890d8a196432e85ef0cde32ca220c639003610a42c3858d0b1614040cb807f00b211e4202844127aa322c70282231d763b34159866909721e0c3c287e50ec61db438283e5017a066ca744c8b859653ba220c40508f218e400d84290b0e16342c58501032e01fc02c938f1c0a3214645819b017a3bcc2204c8b8d120f5c34885f319164dba9c7c40500b253bc1668aa48c73006c0cb8639119132be19a83968c7332bc00d84290b0e1aec0cb938f032e0164214801b0b1614042c3858d195e0af420294ef1c0a11e403f86c50d8e0e9c1ef87690eda1fa43f2877f0dfe12e42598453085618e405e819b18f918e69ea86c5056618e471a894d01ca5402a77c4790d8a196432e865f28ab1714a2a4caf832e006c65788c9a44e2322a19c48707ae162c280858700b250cc1d083a729924e24a7383e4a9931b14a47c08b08954b8697080d0a867121c2c585010b0e01641ef83e708121734a774caf832e0f5c2148f1b1c0a53c402c84290036162c28085870b1a065c1eb8f1b1c0a10146578441090e1a2434885f300fe50cc9b7c48726de51561f29237a46e12e2220c48707ae1b1437d86ff0fd21f943bf876d09660f7c1f2844d074211049c44caf880a065c1eb84291e36381424386890d2217cc00d85870b1a162c280807f00b20e9c1ef87690eda1fa43f2877f0dfe12e4259842b195e50ce0cd80bd056e5322657c65f0d8a1b1c65a8637190d10a60cb801b093212742148ee1195e3b441118eed848a3aaa657c197003612647768429832e006c24e848f08523b946578ed5044632ce1228eae995f065c00d848f119210a60cb801b093a381424a848f08ea01fc02c86c50d8e101421482b3195e19eca1982231dc63b3430686691966066c05e86fb0fd21dfc22884b4a867006c24e848f195e19ec0cb8e0508520acc24a849908ea01fc02c86910d121b1436385f32972183477980bd0336321c65a863719653bce37f87e50eda1bec3f4877f080a01641d3937507be17342808ea50b0a19a4a2a4caf832e006c24a938f1de6065c00d849d1c0a10a42028cae9de7006c24a81971de64e3e9868ee29de711d403f8197003612747028429056601640cd80bd0dfe1f943b686fb0fd21dfc20283a726ea0f7c28085850b1a12e431b9432995f1b14363860d18f910a600d849d032e10a465793d504463aea657c01b093a123c214867b032e381424a849908ea1a4434485f329c211640cd8c8719171734a748ea4990f1b1c9b78cae88b31164642c2ad056e3a92214c19708524f549c74429832e006c24e8e05092a126424780cf01921a4434485f30852321c642948f032e4c3471c4c858d920234229846f1909321e36286c71d824e24771827f26de0e4c1718cae990b1b143638c87191618ec6424429832e006c23a807f0336066477982a50852523e14a938fa61a3aea214c19700361274702849508ea38d42148e329de7065c00d849d1c0a125423a8ec11d5a10a615b8428854b00cc1d3845301321bd437987e50fd61db43c08ea8832f006c0cb80d301b6035406e94c5291a0d74a7d8085054a117ca80938f244e3bcaa21c32b0c1a2f62779c45f06e615bc34a86890d8a1b1c77e8f072702542c757806706860caca218bd90c1a3c5a22fc48f09323bf2152c01b032e035406e94fb010a036ca62948d06ba034c34886890d8a1b1c1eb8ef30b0e540478d82a5291e17cc97c84471d5e117c2cf85cd084a31eaa80c065057a0342779c01b092a3bcaa7dd2271c7d0a961eb8f1b244e3c1c78b860d054953169138ed4a91b489ca33ce3f052a3b0aa2ccecb052a390a78dc6910d121b14a824ef3832e037406a80db00361b14363848f28523c1c76a8e3f052a3b0c1ae860d29190b3e38d87370eee3c6a152c3d70d221a2436286c728ce3aba0cbc01b0d8a0b3c2119273092a161c0cb82a51de61aeca7a93af8d8a128423e92e31de30b2c7784ef381161b1400d84950896))) (q (ReplayFast.packedGroup 6 0x196433994fd1d5d1dce156801b0d8e1dcca1e935d07ba12347898eaf1e2e1b34651835d1d864f4c1208e9ca6bb073403f8059017a1c043e887a900361a4434483d70be64d747598eb70d9a16046f383d91a954d760e6807f00b202f437f87e50e5a033c064801b0d8a1b1c9f985cd193a379c1ae837b0d9a3b1c9ae822aa7e7073403f8059017a033c00d86c50d8e3c8478b942709164fcca4cc35d1e23182c64f4773819e03340e682ad00fe016434a8689092e124424d8f071e263abc77e83a7056a02f437f87e50eda18e49ab83e107ce39b420485011e221c160c287728c731b142e285cb0cae19c478a42ad855a1c14a4c847508f211f423b863925c552663828ea7055a006c03f80592932162c2c386390a021634a1e8e0529f61a4434486c507ae101475485cd0be61da46f38de30fd218d43bf84b8a933006c03f8499093a12547708e051dc617341d39375286252163b588ab8fd61dda382c2ad00361c1423a847908fa11dc32792e28e0b0734156801b00fe016436288ab0b161404327943d017a1bf437f87eb0fca1c6c39b87770eda1c4475487051e3a53e4033927326f612fca4294eb01de3bfe04482bb01a11c162c585010036193c03f81cd00b202f437f87e50eda3aa437e87eb0eee1cdc38d86fb0fd21dfc2c3858d0d8a3aac78284bf1cd2146477f841b096611343828efb1c77022c2234705803601fc382845328b638ec14a8ebe9d5301642028eb08c9f1b143638f1b0582019c93994ed0c9e3a661ae88ba91570734156801b00fe016424c849d092a50f405e86fb0dfa1bfc3f487eb0fca1dfc3bb876d11563aac7568eb7074e52f475448ab80fe073402c80bd0dfa1fac3bb87370df61fa437884950932033c064801b0d8a1b1ca4c840528323bec4558435086218340018e98a93301fc0e68059017a1bf43f587770e6e1c6c344849d0d2212642f98495019a006ca4c8efb11561c14218549980fe073402c80bd0dfe1f943b686fd0fd61c6c37d87e90dd2006c363949906ba068c64e80f50016000407d85cd07be01c4a668e74a93301fc0e68059017a1bfc3f2876d284e53ac2e693d326ea5262156c2ad048e3a9a981c6c508f611dc36c42ada6060ab400d86c72a0a543c03382471d663adc3668ca3125a0d7475182bb1c61543e34886890d8a1b1c7808f050be61b346f38ca31bd624ac319835d1bda3afca86c2bb2a05541600d86c50d8e3c6c160865900ce19c4a8182471d6a3a8c20e9252aa071b14363808904fe0b94068548981de07b2981c2ad003601fc02c86c50192033c23a93031dd23b840e7927309363b8ca1e8e05017a1bec37e87e90fd61bc439b87772862000c006948928723aeaa44c6c50d8e0a5413f8e39050a114c04d5431a8b610c475d8453052a38e2981c2ad00b2006c98183dd0d8a49cc12394309df31bf43f587370e36073403f92e3284e514c77c54318d8a3acc75694891d6d3be637e87eb0eee1c6c0e68475018a032400d807f25c6509c218835d089a113c22981a11df2390c0d7804f014d1606366858087bb006c3638f011d563c143668ca306ba0f72981c1cd08ea033c064807f0d8a1b1c24b849b1df63aac15a80bd0df61bf43f487eb0de21c6c39b8777115610c400194531d333afc14a827f1c760a1404d48ab856a0314064807f089a113c2298eef1c760a540278ebf286202a2382c1cd00fe514c1eecebf04824f4c74c42ad803601fc02c86910d121b141eb8479080a1c1478d943d0be60ab47748ea71c0a073c2e680bd1bce378c37d86ff0c6a1fa43f2877f0eda12e42ba8eb0855b0f5c3828f1b287a101423c801b00fe064c02c86950d121b140e680bd0dfa1bfc38087eb0fca1f4438d876d0f523ac428080ef07ba022c22580210056034415d82ad11550f7637f87e50eda1bf43f587770d120f5c34885f308f2006c03f83dd296a4c0c9c485cd086252f6a2d845329473a8c14a8e32a607006c20286c7284e494e1ae8c7687bb0e9c1ee8f0b1e1e3c7e3668de69d630f5c1ef83e507420e9ca6493891e1d1c16202847907ae006c03f80590d221a2436287051dd23a9c0e78eb11c0a50f42f985cd017a379c6f186fb0dfe18d43f487e50efe1db425c857507c93ac60678479003601fc02c86c5092e3b8c1d38eb126ea17142e586570ce23baa758c76b0eda1fac3f287770dfe10c405e8453055e397e71c82951d751c16202847907ae128403f8059039a1c14a1e849f017a1bec37f87e90fca1ba43b68eb10a02397c78f816902fa01c40018035296a396c2e68e4a9cbf01fc0e68059017a1c043e887a90dfa1fac38d80cf0192006c0c988ab293a4f4c2858e5f04823982758c6ff0fca1db437e87eb0e361bec3f4877f0dd2073406280c9080a11e400d807f00b21b141ef83a10006002c2248071033e11340b481af096616340f64705839a033c06680c908f201fc02c86c50d8e1c142809253017a0ac415a8eb31d46142c28282831cc23ac4014818502c1494e3828497019e101423c801b0d8a1b1c37d86fd0dfe1fa43f587e50efe1c6c3b68197296a171432b865f097231dc6a5857529793c7e0668e738d2a1a243b9c33b02c91c1624b81cd019e0324202847900fe016436286c7088202f415882b529463a8c1d3829504fe0f7c71982850ee6114c981949a8883016437e86ff0fd6) (q (ReplayFast.packedGroup 6 0xaf4032801b00fe01643628ef928f202f437d86ff0fd21f943bf871108a23c0c78e8e051dd23b8493994ed124b24947714f1d857a4f54032801b0d8a1b1c9ae858b0b0e3c7435d817106ba327c45d860d29da3bea0b8c50100b23afc29285171cc63b1407d817102a14d7636286c71e023b1c790927306ba50ec7854f038bce3c0c780445180fe016415680ab057a3be4a3c80bd0dfa1fac3bb93d500361b149fe935d08a14ff615680ab057a4f54032801b0d8e179c7708ebf06ba22ec7184ef9855a02ac9ea801b00fe01642028ef927fa51bc05e86fd0fd61ddca118ebb1c0a3ba476f85870d763b8aa11c6ff0fca1db437e87eb0eee1c6c05593d5003601fc02c88bf0b16161c28086bb07be48940059486917f006c03f8f211d8e22fc76f8f0aa7fb101405593d519164ff47744c8b880a01642c585870a02163464553fd80361b1c929d2531d8d3be615680ab057a4f54032801b00fe01643628ef928de02f437e87eb0eee4d7475d8e051dbe3b8c045946ca6bb0ab405582bd27aa019400d81930d8e03bc06888bb125a1b34a004ef9855a128405582bd00ca006c3648ef901de0344042808b1c7211bc77192f788a623e277cc0ab057a0ab4362865d0b8a019400d807f00b21b1c07780d1011622ec496819706fa02f2156d30d05593b7e1d3945a9baf0f7c00583a702ae39aa548cdeb1bae15d46dc46ed8d8e328c64c857519210ab637682ad039a17ac24c8ee0855b1bb405593d5055a51bc00d807f00b21b1405e86fd0fd61ddc54884519d763b8470292731dc618342288434952302ac9ea82ad28de01fc02c80bd0dda128400d86c50d8e3be43ae8a9106ba327c651860d0c6a18ec6508c9d0cee179478084951df52a4676384991d7d1d769ea86c50d8e1b346518deb06ba181c9d846ed855a02ac9ea801b00fe016436286c7080a1d740e685eb1d76381424a8ee3074e1834a188c9f0ef206543f282a515221bb471c81c11ca200d40ba80708ebb02ac9ea82ad28de006c03f8059017a3b7c37e87eb0eee1d747748e05092a3b8c1d394308ebb02ac9ea82ad28de01fc02c80bd0e021f443ae86ff0fca1db437e87eb0e6e1c6c76f80c5057a019400d92db06ba068c0058009296a09b42e2828528c54b6e9ea8ec7092a489638087d10eba1bfc3f2876d0df61fa43bf93d5284e53cc7604edf880a0ab406480ab057a019400d807f00b202f437f87e50eda489470292db1dbe171411a81fd04a23a5a76fc059017a1bfc3f2876d0df61fa4374840500ca52d412883a100060e8c74b80711dbe07f402a8175005e040472852db8ade0f5c34486c50d2614bc733850b1b720f9431d8dbca44b12841eb856f093e1014062801b0d8e494c25080ab057a5372156c0ab27aa006c36286c7093a125c24d85eb055a1dce7708ebf29323bea2f5c1cd039e3ba2156c07f00b21dcc05e80ab057a1b1415682b10bd6195c33892248bd70ac42ef9224855b02ac9ea82bd0d8a17ac9ea85df05591dce2028497093a02ac15e93d50d8a1bec0cb87e90b8a1dfc32b865f0ce212e4a5f86c5092e065c2e286570ce210143b98eb1244b09747754eb180361b1c220835d0aea328a3b9c6c5092e065c2e285eb8cae19c4156c25d1d91065e37f87e50eda1bf43f5871b26ea52d40cb8ee281574c3400d86c5055a02ac77280f30bd611d432793db0ee650fa2f5c2ad015617ac74ed36f1dd117ae15680ab1dca03cc753801b00fe016436281cf0bd6193ca1e8e05017a1bf43f587370eee1dcc770806724e63b8c49280d105763aec0fd9438924b1b140449437124d1dce7028ea70d221a2436286c707ae17342f98923124a378c64e8de701a218d415d8de51d760b741338b128c9f1b1416092da8bd70ab40558ee51d4e006c03f80590d221a24362848b091a12447718ee10be650f470283a70b9a02f46f18de70dfe18d43f28de50eda19d41f0840b1dd502ae156801b0d2a1a2436280ab08ea17ac327877329ea49cc9bd834328f64bdc9cd832b188618f461f477388ea161c00d81930d8e0f5c24393691e2e48e4912859d05761094a008c768bd711d436285eb25ca3c842438483289e543a2f5c4750d8a3c6c160865924e619cc78984811e0d02ae0e682ad003601fc02c80ab0bd6193ca1e80bd0dfe1f943b687110ee650cca7c80ab055a17ac0e6807f00b2006c327943d017a1bfc3f2876d0e221dcca19858b0a0215bc25f92272a151dce2c585010b0e016478b8f1d0b3a53fc75845eb80361a4434486c50d8e0324067848f0932127424a942908be3abc78385f30b9a378c64e8de70c1a0ddc31a94eb19ee3794171827e81570ab400d86c70ee63a740558eb31d5e3adc36680f3194624ac49680d106ba4ff2055c1cd00fe016415687731d3a50f405e87010fa21ea400d86c50d8e4d741eb9273015617ac1ae8c9f2846328a2f5c0670bd64fce7898ec701e63bfa2f5c067039a3a7400d86910d121b342c0892d0afe14042c680ef01a20aec2f540ab839a01fc02c80bd0dfa1fac3bb87370e36006c3638f17284e4b8c079835d03f6514c21888bb034209b42268095035e0a140558e42a6bb50f400d86910d121b1436385f32a1e4d742e689231bc632746f3835d0d9a18d4763950d1bc94d7637e87eb0e6e006c03f86c50d8e509c1ae81fb1e12327a74ec6c50582) (ReplayFast.packedGroup 6 0x1b141eb8caf0cf6065411193250be637943968ea50b9a4de46f14195894202ac657867b032a101400d80591d624f5422c8929039a17ac702858b0b0e19a46f285010b1a5152494ccaf1d624f54a37801b0156128433d8459032a101403f80590d8a02f437d86fd0fd21fac3bf87771de2381475d86691dbe24a425a946b1dc53bc66578eb127aa51bc03f8059017a1bf43f587370e361bec3f4877f003602ac250867b08b206542028ef106ba1d02778cecb0cd237b425c86cd0b1a161c7634eb1894202ac657867b032a0f5c00d807f00b21a44344943d0be63ac405e81cd1c0a37947664eb187ae1a2434885f3094219ec37f87e50eda3aa4280858b1bae4b6c6f2c6690e59375e1eb86890d2217cc7668ea51dba3b646dcc6cd0b9a379a657c195094202ac643825724a5321e3628ef085530914753419780fe01640559425017a1bfc3f2876d0dfa1fac38d86fb0fd21ba4130801b0d8e4f5c45c81a301ea002c00080fb07be01c4a668e64832b1284055801b0d8a0aa49ea8195044619ec22c8197039a17ac7028ebb092a19a4642cee30c1a37a20cbc01b01560aa49ea81950446128433d845928de01fc02c86c5017a1bf437f87eb0fca1c6c39b876d032e1d041ae8e050cd218246f44741803601fc36381a31942002416a826c88b31b1436393d71dba327c65186351941065e250867b0d8a3aec75c8ecb0cd237b46f486cd0c763b1c9ba84951d81065615480cf0d8e12740ca85eb195e4cea0cac497093a0aa49ea80cf080a0f5c055801b00b21a2436286c70d2606541cb8323066a14bc0cb8459054e11046dc82691921116620280ab00fe016405e86ff0fca1db43888dd704ae110676c850b1cc9065e1eb8ec71d82398c1d387410a161c5c9fd83de832b125c24e82a9018a033c06680c9080a02ac00d807f00b21b142209425017a1bec37e81970fd21fac2e2877f0e36195ca30865f097212d422681951e163ba4229835d1c8206840d780a6832b1bfc3f2876d080a006c02c8eb11dc60e9c0ca83de8883125c24e82a927aa033c20280ab003601fc02c86c51d763b1c75c82ab08810aa61eb84a10156006c34886890d8a0aa433d85f308b207340e78e050e5a19a47528ed91e3a173424a8de30c1a52e2396c6c51bda37a431d8de488b302ac15488c9019e01fc02c86c7017a116437f87e50e5a32141cb932506464eb4a714c8581560aa4464845904c201fc02c80bd07ae1a2434885f3094219ec00d8c8526c609147598ea71d6e12541ae8ef32712321a9b1c3d70d121a442f986c71d4a4f5c76e85cd19393216055801b154a091475392251d6d2a9676692251db92326a1e8c852649116605586c5019e032436384a105525384141802d07ae01fc02c80bd0df61fa43bf8aa51192127c22c92db848a3ada464c4050d8a112422684b50cd2536a154c0ab093a0aa40e794c08553127405594c101560aa413088c9277e0abc75248c98552033c36388c907260e6424b80ab24a652b403f8059017a1bfc3f2876d0dfa1fac3bb86fb0fd21dfc202801b0d8a0e9c9ba843707be17142808657276e197c13384b90b1a1bb2929c2471d490aa636380cf11920324055807f0d8a538414181ff24a64b6c15493bca5b7033c0558aa4a4a71b1406780c90d8e0e4c1cc94e104fe0a1424b8059017a1bfc3f2876d1e3a4edc2e2824526ea3ab278ec0cf154b3a94492c2411d29232624e80cf0192101400d86c711923ba4a4e92529193125c06780ab154a1014055801b00fe01643629491088302f437d819708821fa42e2877f0cae197c25c81958aea352a055c01b0d8a0b44055806527aa0af40ca8475055a2324a3b949725ca249470284830d7603cc068892d0c7a249a492d2e500361b1c9ae835d29ea22eca7648c9855a11d415e83d708fe121435d92390c9e4da235dcf131e0e1aec2c342ad88ea11e423e847726064b8c2c385e70d763bea0cac195055a073498688c90bd50ab698682ad032a02ac15e93d500ca0b4400d807f00b21144a4b9479017a1bfc3f28711124a3c7496d845e924b3b9470280f32472249406852db8d8e4b6a22fcecb1d763b0c36680f3125a0342228c45f08a23c0c7849363244a4d729b1cee5091a3b82912c6c706ba1b346514f0988a23c5c2468f049e073b0c2468ebe88a3124424d8efc855b4c340ca80ab057a4f5400d807f00b20ab4784946f017a1bf437f87eb0fca1ddc3b68f0308a2508c45f85870d764894a7383a71dbe5342228c07f01564f5415e8195055a3c24032801b0d8e114496dc35d194622ec36680d101e63c5a784c2d100b21b1432c865d0c9e19c4a4585c51dca4e3c78a82b108164d8a156c19501564f5403f8059055a3be4a3780bd1e123b942478ee89e131bf43f58777032a3be405593d5003601fc96d88bf091e1254a148edf1e0d3be624e84911e250ab60ca80ab057a4f5400d807f00b20ab4a3780bd0dfa1fac3bb8ef91e073aec7728e0524723b7c7714ef980fe016405e86fd0fd61cdc38d801b0d8a1b1c228835d193e068c0048f0888a3065405582bd27aa006c36294271d861b3491c8deb0c0e3b02156c6c50d8e125c2488f071dca5264761419581560af4032801b00fe1b1c1568451039a072c98680ef0bd6399c068858b0a4a021404588bb1dc238e477181950549114698682ad0156))))) (q (q (q (ReplayFast.packedGroup 6 0x1b142f98ee10b9a378a07ec0fd00d702ac06d806b1d9a065c76e80dd298a149476c406b803602ac06d80d501ba065c1129459291a397c1ee806527aa0af4763845f0d9a1234228949308b201ac50c44599d8e22a40c28dbd0a0a3b121eec0ab01aa528c06e948d032e516400d83dd08b2543c03393f30a4b1b34055801b00da352a22cc6910d120f5c2e685f31246379c36693f287bb006c05580db01aa03740cb82250d221a24362848d0be60f742e68de31bce351431a86cd081652ec39642258d221a2436286c71daa3b9478b946706ba489464f8ca31e26183431d8f07193a49cc24a86bb0be5065e0cb84910c9e02ac06d801b1d9a1d740cb84910c9e02ac06e80db08b23b341ae86c70036034ca72808511720344165937e832f02ac06e80d501b63b54772946701fb0d74055801b0d8e01b463b40ab8156065c11280fd2602088c2bf8245273503f61128197015601a416680fd26a2530c91386df084f3b4c2408ed881fb02ac07e819708ea3b546438cb2844b065c00d86c50d8e149421392e50b021d041ae8c9f194618f41124741832e109c97280fd0d8a4f6c7028ee924e6121ca7a44278a4a065c23a87410f5201942f382cb2986109c770847f1dc5109e36284750cb2530c00d86c706ba515c64f88bb084e03442608c828f53065c07e87a928823a723d4c01b01561dce9bf875d873e1b623a0c525032e11d407e80ab00361a5434486c50d8e3b94643835d1d5e1d0477e92731e0e1204a85938106560d0c5e847418156065c23a8c8701fa11fc2428f0718e23c4a36cd417285914960cb852525ca160411284870906489c307c6c50db116060cb92e501fa1b1478b8f13090e120ca7a92731e0d15fe98f8edc8a4b065c05585251d7615fc9d88423090232a4763457f890a52bc5708ec68a4b11d4a548ef52995116676a8eb9058e52aa21ac25b1d69065e12b819683434e7475b41978156065c0d0822324a50aa616294aa8517088c7528edd0d221a2436286c707ae17342f98de3193a090414582610c1a099c7698b1325f20a7a145ceb9058a3a520d0c19701fa02ac76a935104ba3b6a0cbc0fd01563b5400d807f00b23b340e681a11dba0ae405e86fd0dfe1c0438187eb0fca1f443d5871b0e6e1ddc38887a90fa6065c768817105164f54a418eb8851712340338ecd1dba0ae40e6801b1d4a149476c8aa50b021b3475c85010afe52ac2c680c32456197c32285c507e9065e0558ecd039a01fc02c81a11dba0ae405e86ff0fca1db437e87eb0eee03f476a801b05164f5475c8197154a102445f94491dad0a2e76e8ed51bae123ca1941a181563b340e680fd1daa1b1424881a127aa0b2ca4b8eb90cb2065c337840b1db5068607e80ab1daa124476681cd003601fc02c86c50d8e524405e86fd0fd61c6c0d08ed102e23bd475c93d71e2106860558ecd039a03f476a801b00fe0f5ca508eb927ae065c0d181a108120ffc07a80f901f606bc76b8ecf1c9e39940c0805309e604f207ec0ab00361a5434486c50d8e128407e847508f211f423b930325c64ebca7782a924e64dec7718ead051632a2154c47d08f211dc971930308ea006c36286c71dc23bec045844b29522b841d5835d1dde104463b428b868639ac0cac35d06562f420b8c6c525d503f612b8195015603f40b88223264a531c46484a10cf601fc0c980591d4a0a2c05e81cf26664dec76c428b8dfa1fac3bb828b1d720b14492428b8d8a49cc769801b00fe183421a8de90952351a0b8c4a1015603f433d8195003601fc02c86c705161d7415493d528de1f6c0e680bd0dfe1f9438884590cd21954650935d06ba05c42c5445981fa0aa49ea946f00fe016400d8195094202ac33d828b0fb6073405e86fd0fd61cdc38d81930e810aa63ae828b094202ac07e867b032a006c22c82a9039a072c30785ea85530a2c15480fd287a01fc02c80bd0dfe1f94388828b094202ac33d819500361dcc32a824529f23aca3b9c0fd25b60a2a3aec28b094202ac07e867b032a006c3b993d528de1f6c0e6875c8fb71b147028ee11d7619a49398c848ebb01fc02c80bd0dfa1fac39b871b27aa128405580fd0cf6065400d81930fb612649ae875d0e833b2ca0087408fb71b1c7828ebf0cd20d74650477385160aa400d819501fa1284055867b08b212641228eb71d66195633486cd1bd9116634886891e0a17cc6f2428b894202ac07e867b032a006c03f80590d8a3b347688edd08b2073415c8089105a02f475286ff0fca1c4432a85251db21b3414587728a4b162c29285010a2e53da3b9c1cd00fe016415c80bd0e061eac3e987010fa21ea400d86cd0afe19142578d4a8cab02ac044882d1d4a09840678924851737ac3198dec81fb065425080ab01fa095c07fced10936179ca7740fd832a1284055801b0d8a1b1c07e93d5190e125c24d877281fb12840ca80fd01fe0a2c0e681cb0bd63b84307d3311ccd0a2e0ca84a101fa0aa4250819501fa006c03f8059055602f437e87eb0e361cdc307835d03460024145460f815612840ca80fd01fe537c77a94c681ff126c77640fd8c6202ac00d807f00b21b143638ecd1da20734939849b1dea3b4c2f38eb927ae3a94a488c9f1946542405e860f0caa327437e867d0d421fac2fa85cf0e361f140d187ed01fe03f43ed4195894202ac00d86910d12) (ReplayFast.packedGroup 6 0x27406686c7019218f60d6802903430cf43fd409d8d8e033c36280c9035a00a4141810301ea49b400d88ad0d2a1a241a1809d092a0684259c1d11cea39ac125c60d1cc50686a1080dd08ea006c4568059049615fc04080bd0dfe1f9438881a100b2173473a8e5b05af0cac9d3424b87ae1a2434885f301ba11d406780c900b201ac7878ead051639ac72a81fb01020b5a04ed26d0d2a1a241a183d70d2217cc36380cf0d8a03240d680290506508408180f500564c1c0d7840501ba128423a801b115a016434980ab093e14bc224844d0c12092ca498081017a1bec3f486f10efe12d4259858d0dda099c04e863d0c66193e0dd8e428c7b379c2ba8db68c13006c05583d70d121a442f9942100b23c847638eb31ce2396404085cd03f60b5e195816b262e316a125d421080a037400d88ad00b2092c2bf8081017a1bec37f87e90fca1dfc3b684b3283615c473a82d71d6d15fe76585cd1d45092e1eb86890d2217cca1080dd00b20df4040824a86fb3b2c7518e630d9a0cac62d42ad803622b474782ad27aa182473d42ad80363a3c1eb88ad0d221a242f98e790b9a0df474884951d160ab478f437d80360b469e982411ced0ab600d8e8f1cf217341eb86890d2217cc15c80dd094211d402c80ab093e3a2c3668945049702f437d86ff0fd21f943bf876d1d4103f600d86c70582149431c80fd1cfe3b9404381ad003a38c400d93e51cfe1b1c04381ad020639440b593cf00b211d424b849d09363b8c7748ee1074e15fa07ec5250582006c36382ad0e5a0ab407e852500360b4431e86c505820ab432c867101fa006c34a86891e36019c94386d9068649b412542d18d92021c042808b1c5e11bc97b8e84855b03f4292863900361a243638693019211d424b849d093602ac32782ad1d0e3be4783926d035a020c736852f01ea142c6de8c9106fa0b42327c01b093a02ac24d8475019a032429286390582016436384511d060204158926d035a02f473480f502061bfc72987e502d61c440a7864f06563aaa156c01b093a02ac24d849708ea032407e85250c720b0434486c70d260ab41458e851e160204158926d035a39ac29780f50a1636f464882d186f64e62156c2ad27aa006c24e80ab08ea033406485250c720b0402c86c705a249b40d6802901ea040c21485c526ea01ac3b782b10fa23b1c7318e4d0e261166285946488531a54344833d04750b4615693d5003612740558475018a0324292863905820b443628e7b056201b4035844d089e114c2e28e811c5e195c02780a90ce20b8c7468255150d0ab600d849d0156125c23a80c90a4a18e416086c708523ab41458e851e160ad404082ac8853006c24e80ab08ea032416086c50d8e116493681ad00520a0c21482b10b030ad47514429874e020c20285250c720b0402c86c500d602f42e286ff0cae1f94338876d08520f7a22cc01b093a02ac23a85250c720b043628e79056a01ac2e285cb0cae19c474640fd8a4a18e4160801b0d8e03f473f8ee5010e06b400e8e3100364f9473f86c7010e06b40818e5102d64f3c456805908ea125c24e849b1dc63ba42c08ee081fb149431c82c100361b1c22c80fd0e5b3a1c36fc087035a007471840fd8a4a18e422c801b01fa1b7c2f38e83010e18f236fc6c50582149431c84590cb219c400d86df010e092e73c824b1d191b7e292863908b23c6c03382a9858238c207ec6c50582149431c84590cb2197c32e85c505520ac4040801b00b20f5c23c84051e36322c05580bd01fa1bec37f87e90fca1dfc3b694d3096a3a2c785844d010e111a31cc01b01aa037471f81bb1d0d116600d849d0156126c24b8475019a032415482b10102149416080590d8e02f437f87e50e22116432786391d0e3be493681ad1cda03d408186bb8a16519472b464f803601643638e8324da06b4734802901ea040c729816b029e0c8c3fd46398036016436380fd1d0a3c2c93681ad1cd603d4081850b28ca395222cc2a901020ac400d849d015611d402c80bd0dfa1fac36b849b092e032429282c10c72117c75784591e0d18e6040801b115a01643638e831d563bec0d681fb085e03d4081800f006a394a22fc01b093a02ac24b847501921b1c07e8e851e163ab4156d26d035a39ac07a832b28990aa629282c10036117c15493d51d8639ec15680870c7218f607795008c73006c73d926d1cc61b1c04381ad020639340b58035115a016424b849d09360a2c76384510b0310bc2bfc4050a1601c41ef93110dd11496248864e844b006c36286c71cfe3aec043822485530b0436282a91e361964033950311950aa622f82c10036032424b849d09360aa4228828b01560ad422c445f81aa0374a334459810611d4160801b00b202f437f87e50eda03f47438ef90c7249b49ab8e6c88a3006c36286c71d06089475f42a980361b143638e79044a3a8a145c01b0d8a1b1c7428ec1044b4d4c0d640fd803622b4215806c815707440ea8e7124da3a2a036c083080a0164362806b017a171437d86570fd2197ca6b406b80b2020c9b3937480371b1400d80ab01a6036c06e806b01fa539476a808525f2529c0cb930105163b4424682a91d7218340364197859a124497040fda61a01ae07e806b032e381400d80ab01b6035406e82251c724be4771860d0d8a01b60368d4687bb3a9c70286910d12)) (q (ReplayFast.packedGroup 6 0x18ce0dd94e48bdf0e9c23f808329221b1c04381ad020603d49368059017a1bf437f87eb0fca1b5c38894e10bde18267308e4b272e51922f7c6c7010e06b408180f500b207ec0078035048a393a0efc6c7010e06b400e930707ae1a4434486c50cba196406885c50bde034c337860903be161a304d491003602aca5c847f00d6535222fc06d006e006c3628e7d08be0b2c32e85df04b63a3222fc0370853006c07ece7d048a39e2036c0370036016436286c70192033406784750922127424d8639015603f493681ad005203d4081828306fa01b47688efb1cd2394c041816b017a1bfc3f28711048a053c75582d1864608ca036c0370d8e033c36280c901fa06b4014828306fa040c936801b093a02ac24880cd00da10a42e285df05a10df6a1294471d710b4632b8f1504b63b52156c63900b239347318ec3006a51a2036c03709225354a5c83a708ea00dca48801b093a02ac248863900b21b1c06786c5019203f40d68029050649b407a81030e5a020405e86ff0fca1db434a868906861a4c24d852f260e22b4202865708be01b41ef85c5282e1b642298441276e099c0dd81e10dda390207ec01b093a02ac2488639093611d406280cf0192016473e8e851d0e3a0c155808300da01ac226844f08a617147408e2f009e02a4142839b276d00de00d88ad00b21b1436380fd006e39fc9f28e05010e06b49e7802b020639440b582ad01020acc3068ee324e6112c77084750916125431c8ee51dd210140e99244855b00dc11282bb1d7500de07e86c90d8a00dc15693d5057a0df43d481a10942022c223844b293e5402156c03700361b1436382d1055a022c939844b1d0600ac0d642ad85a203f4a1e8037003622b402c86950d121b1c156808724da06b41be8343003a00ac07a8103057618242c585010e5e1d043068ead1df639ac72a81fb065605ac31981528e8349b47608e6303a21f6a397c0591cea3b2c75b8f0503a20cac0fd87410c671c4c3e8872f045617141f8460985761b1c04381ad020603d4936801b115a016405586090fb64ec43078ead1cd639540fd86cd065605ac5ee814f04ce1c4c56b87d105ba1cbc630863304551f6e3638087035a040c07a926d003622b402c8083090618347518e4d1cc605ac195814f0e261f4438080bd01aa1b7e0dd8e348c13006c05586c7010e06b408180f524da01647658f210e82020497287130fa21c043ed80bc85a303f401b801b00b21b14168858b0a021824211808b088e112c226802b07420eac9688e811d1e4e0c01c83ff090e0f9c3b487e90ece0f1c00d861f1159182601b82d10b16161c1eb80fd0d121a4c156926d08a3167c29542d18d1203f434883d70be650f401b801b00b21b1405582d10846022c225802b07420eac9688e811d1e3a2c9c183ff090e1b341f089450eda1f9437f80bd01aa18e497c8e2e85a31a2407e869107ae17cca1e8037003622b434a869326d2182436f926d06fa0d0c29782bb05a20204416860d27123c2c73586cd08a120b63638087035a03d4936801b015639d4a4a8eb706564e643edc0d50c9d1b7e344869107ae17cc00d8e871d1e39e474581a101e61b342e680890576250c068460981fa0f5c9b4801b015650f401b88ad00b21a5434486c701ba1b7c043926d035a0df41a180f502060aec1688609010202f437f87e50eda1c4475487410a164ce236fc0dd07ae4da400d8e8f1cf23a142e6806a86fb1b1c36f41a18036517a01bc03706fa033c06680fd27aa1ea493686c7019206b401486950d1206823d4c01b115a3a1c74792391d210df600d80370cce02ac06780c901fa22b436286c7287a0df478487a924da06b401480f502060a0c781860d0fb649cc91c8efc8fb71d7431c848d1df51ea6743848d1d05199e06780c9003622b436286c7091e50a424a8e871e0e06b4306802905063b0a1bec68901fa1a441eb85f3006e033c00d869306fa48e478b8e871d5e3c4c2e6926d0d9a39b429784518a1637321bec01b015603f4a1e80cf019222b434a86890d8a1b1c156926d035a0d0c01480f502060a0c3ae80d505a2193c30681bb1c790b46344869107ae17cc763857f06f90ab600d88ad1d1e39e41688e90806f11d406780cd019203f400d80590d8a1b1c06e82ad08a202ac3d493d5284200dc93681ad005203d408184290cce108c93993b11cd2394c040816b017a1fec37f832326a9199e2e293d52842006c05580dd094211d44568059093e17943ed8081017a1bec38187e90f561ba43e9882d0c1a183c78686cd0cce1912416c0dd00b239d472d8f23006a05ac20e80708fb7128433b8ecb1d8e3b243668667083a358a3d4c01b055a114405580fd287a1ea2228c0cf019a032400d88ad283253b424a84510c1a3bea3d4c0dd08ea033c06480590d8a1b1c01b926d035a00a407a810305061d74211927327623aac7348e5301020cac0b593428ebb11d400d88ad00b21cb404080bd0dfe1f9438887410c1a3ab473582d71ca91d0602c8e751cb60b5c75b472d88ea033c064805900d20a2c7518e6301060cac05e9349275100de06e8475019e032400d88ad00b21b143638e831d1e49cc7488e8527a60a5413f80831cee38bc14280bd006e114c9bb809a8caf101406e8475019e032402c806b051639ac72a8081006a05ac92242ad8d2a1a2407e82ad24da) (q (ReplayFast.packedGroup 6 0x6c4568039006e01b404e82c5059a0fdc98094e10c1a52da04ed26d271600da036c42900734c3401bc01b00b21b143638037007239fc76693e5010e49b40d68633005200ac07a810300da3b8c939844b08923b840678475092e122c24a844d044a0a0ca378e051dd202040e9825b017901b600d803927ca39fc3638087035a040c728816b01ea007401480370c6622b4041806d1d4e4f5475d837d0c1a381416580b9013a074c77480fd893a53a204ec059013a02f205cc47508fe179c770409d80b21bfc3f2871105a2053a036c037154600e601b801b00b21b14036808b24e6027403293d506fa02cc01c80af017202ac24a858b0b0e532422386390a020e841d5844d24da146473e8e831d1e10942d083df1d0e1da491a81de80731b14939808b0846006c02c86890d8e1a4c01c92e302e23a0c9d880db24da06b4040802b0896112423a848b092a113405e8efd0cf6183c29786fb0cd2195436687e91ba61dfc2b884b680731b14939808b00b21a243638693007203f498381ad0c6600ac07a81030896112423a848b092a11342978177037a096c05e808100fa1b7a12dc0590df61bfc3f487e50efe1c440ef8e6d0d763c4a0efc40503b719a425a41bd80b23b2c73a8e5b1e2e020401a816b25d105de0d7801b115a3b6473284411c9e3ae476e8ed50d9a514401a816b0102101413393d11622028c71b40fd8036016473e8e5d266e3a3c06d8487017a1bec37f87030fd21f943d5877f0eda1f4c07e94c907420eac74083ff07be1404285858b1d1500e600d805924da39f499b8e8f01b6121c05e86fb0dfe1c0c3f487e50f561ba43bf876d0fa603f4a64802b07420eac740803907fe533a07ec01b1d1e121c73e80db09161254743867b1d162a8432a40b380ca1b1424b82cb2966321a04ec0370d8a01b49398423013a3bb40b8409d806e01b405986c524e6022c34a86890d8e1a4c214926d035a0d0c015844b013a122c24a8e6d1d5e3c5c789852f06561b342858c368167006c24b94c900564b4407e406d803622b403680b327aa068493684b300da02cc9ea81a10d8e021c0d6810301ea00ac01480370c6649b4a1081df00b205dc77d8e6b1caa3b040b58081037a02f423a93af25ca3c1c9138f0a837b019402c86ff0fca1c440a8814f0a020c8c0de417780da02cc9ea81a10d8e021c0d6810301ea00ac01480370c6649b400d88ad07ee50840ef8059010605dc15680bc82ef006c45693d50496019402c80690dfe1f9438881770c1a3afc72693a902d60c8c0a88501037b08cc06783ee82ef1bfc3f2871100ca016472d8f0502d6054412d85011e4617941f940b383be01b401b801b0d921b1c214808724da4c1c0d68103016607440558e651cea39a473584990b16161c91381bb0a2e076c33d8e6d08de38b4737866908a605dc4f840b3806e077c05994b702e102ce036943d006e077c214808724da18cc36381ad005203d408180b3054a06f4156c48109064c4a0ded3d9050a020c3638087035a040c07a9307035e18cc9368059017a1bec37f87e90fca1bc438882ad048a06f404b8e33052e4ef2156c0591cca393c16b8ea4854b1b1c04381ad020603d4015801d24da1f6c39741df80da00dc00d88ad03be4f540d0926d0c6612cc0d086c7010e06b4081926d28420f5c9b48059084e0a947608e6b1caa020401a816b017a1bec3f486e900e21014a7386670b0d0a9693683d70d121a4c228942100b2020c05e86fb0fd21ba400d88ad24da1b1c04381ad02064c1c0d7848f0cce0ab4152860d0c9d109e0d086c7010e06b408180f524da0f5c9b4801b115a01642138083017a1bfc3f28711049610d4306949528ca396a21ac0591c9a1164763424b849639d2213c0591d8239ac72a8f0b010205ac28594f087ef3b4c75c860d1db9077e1eb806d006e006c214926d03be02ac31c809d0ccd077e01b806d287a10a43638087035a040c07a80290d1249b431983d70d2602cc228806d287a00dc214808724da18cc36381ad005203d408180b307ae4da402c83f7017a1bfc3f287110c1201b401b943d085249b43638087035a03d431983d726d209140ef43f78d261a241eb852f0d2217cc0418f0f1cd63c2c9c4850b122d077e76994111cca1104041939881671b1436380cf05061d72036c037003601b40ef80b300ca321c16585e71d06021c94a40b383be01b401b801b0d8e117c043926d260e06b40d7801d020617bc16383f7016607440ea80ab0c7239947228e630b16145c01a81bb244e39bc716950b02ee0a2420d93d087ef00dc03681df08be021c93686330d8e06b400e81030bde0b1c07a949100b20fdc2c58501084e3a8c7308e4b1d5a02040b581510e261f4438084350179109e036803703be117c04386c7035a00740158427048a0fc4768442783be09142134435806e11dc4db4427806e541a1fbc03700da077c22f80870d8e06b400e802b07ee3a9475583f10bba10d21fbc03700da077c22f808724da18cc36381ad003a03d40159491048a00dc7698ed12822399421380832732542428083f68bdf1b1432e865901a203c4a22445f80363a1400d8e831dea39ec30588ac83bf01b401b86c708be021c0d6801d03be321c165929483bf01b41eb845f24da18e401b863303be0b1c2f794b88c73006c3448693015611462c584510b0d) (ReplayFast.packedGroup 6 0x3b8c7728e5f1dd23b8405584530ab2399c297850b1ad102d636386c501120aec141801f2a06196201ac07f006a1494362803101120aec363827f050a0a549e9826126be532c05a8f1b018a1b1c362808905760a0c07fc01f01eb005c03b40b5803601b470f40ab8052007c34a86890d260cec0af8167030e149a036c01b1c2638847088e09056a00f422980d900734fc404d40318d221a2436286c7006200d40bb81cd039617ac7718ea71d763814733937b0c1a17cc77083dd0b9a066c6564035807239fc0e880ab006a397201cc1cd039617ac7338035a6f600d2018d33700361a54344806d068602d40bb819501ea00c470c8ee31d4e381473380eb0c1a0ca400d8e1900ce1b143638bd9187e066452d936b00ed00c634a8689068600e436286c706ba00c47568e6b1e1e01740fd80fb06562f745ec86cd0c763c2c11584990b161cc428087ab0e2a055a018c6950d120d0c01c83d706ba03fc0758031032f0c940de408f8ab251f41958eb280630d7436286c71112222c5e88bd9085a1564125860d085e03ec75b8f21283207ec2c58501097e055c38987110fa21f9436e873b0e3a003c136819d0062023c14281af014a390a07ac195016a1a54344806d06861a4436285f301ea3b8c7538ee11c0a399c2e6860d272103d634480b50d2217cc0ca81770d2a01b41a186c706ba03d47568e6b1e1e4e241958bd681eb065405a81770d2a1a24036834301ea0684247819683431a243498450832f0d7407f86c70342065c5e841a18d121a442f981a1037b0c9c73041a18d8a1b1c1958e691cea092c77b4197818a033436486c50d8e2f642158bcb261211ba07fc01b0d8a1b1c7098e0d288638a207ac35d0d2a1a241a186930a5e03fc2ac80f51e41065605a81770d2a1a24036834300723aec7608ea31cc63b2c1958483032a0f5c0cb84990b16140425f92270036385407580611d8603649848e34832f3b1ca3886cd1885065676586910d121b1475f85f30afe181c62b40b5816a036e7428e7b0c160fa205ac52505821a54344806d06861b2436280b5032a019c1eb849b0cba177406d94ed0b16021428b846f032e3b8c9b78eeb1c723b9c229841911c1065e36286c706ba222c45d88c7116e10ac36a40db8a4a0b0434a868906861b2406d80eb01a2021423781971dc651cc77292f71c71065e36286c706ba222c45d88c7116e51f4215832b1d59065634a868906861a4c01a852f01b606547718ea71dc23ba4733850b0ab20ca461541958d261a2401a852f0a4a1b1c1ae80ff28fa06547568efb1e160cac2858bce81ff1b1c36c8bd1192203fc0f389b3029a0c9473041958d261a2429786c90d8a1b1ca3e85591d663c041958bd9179e10ac2848bcb1e3211bc021924e81ff1b1c5e886ed1d660cac73840db8d2a1a241a1801b0d8e384c7068e19265e065205ac52505821a54344834300361b243628e151d763b047518e6300c203ac19580b50936034404288af113a11bc2158894816b398c3448693006a3afc2978ec70a161564615406d81b601b40bb80b50306018c34a868901fd05dea2e83e882e34dac9e640f58c1a51fa05ac01b0d221a2436286c71c26386470f8e2906ba183464f932f26f617cc77b8e1c80db036c031801b058203bc0368f1b01a24dec00980f5016a383a07ac0ef26b502d600d86c7265e3a6470c406d80c6006c34a868900da05c4707406d893a03bc06d80630072006c34a86890d8e05dc0368ee91d6638941ae8183016a0e6419d815f064a03d408089970ebe396418e8115164905de031801b0d2a1a2470f8171830603fe19d80fd82be00549e640b5a6da496a036c49b26be11d407780db00724cdc2ac806d0fd61bf43b587a7017a03f407f8501016a15f207fc18300c639ca07ec55909364d7c24e84750a4a018c00d86c90d2a1a243638e191c4238741ae83a7194603f464c857d0b56140438240fd8aea03f2036c559093611d429280630eee03fc0c181711dca3b841d3843108a601b471c4171893a1cdc38d85590d8a1b1c1ae80370c46327a07fc7370036384c70c81fb06ba182c13940fd89620f7a06dc01b1c2a060c075806300f502d62c687ee813b05fc039406d80864ed201cc03905620abc75340398b023aea01bc26d001207ec0d18ead0ab23aca00dc037261a006c036809d006d006e01b806d27aa02d401c81bb2632006c16c93f52719006e03680370072088c05a80870592019498386c707260e5c0ee80d1093a0cd400d8e6503a63b6205ac03700da1b1c1648397066a4f5400d933d03424c3407e40b3893a321a036c0370d8a1b1c0b8808b00da49b40d6802b0896033c9c54035893a3c6a00dc037003600d401c809d8166088a01ac01b01161b14363806d035a00ac22580cf0139006e01b801b01b64c34319401b806e05c436382c9072e0cd41c993d502ee06f40439307277206bc01c82230376077498c819703be006c16982d8803702d401b801b115a393c75c8e3701fe3b5401a816b04ca10149e841df9cca0a9c73141bd806e006c73d82a7118905de01b81710d8e0b241c9806500b205dc0439307035a03d401c81dd01a211d40de80bd0102020c14541bd806e1b1c16483970646016437f87e50e224d6401b86c705920e5c19a8069267e39920bbc01b0072095c73e40db81b600dc00d88c482e3)))) (q (q (ReplayFast.packedGroup 6 0x236c7348225049500d601a8065006e49b404386950d121b1c31e4035806e021c36381ad005201cc01a40b3805600541e940738d8a1b1c41740358d8e00dc04381ad002a007498380ef032649b434a8689068606a400d80351c323b8c7538ebb00e618340ec8e0505820bc433882491dd500d63638087035a005400e9307037203bc0dd8193035249b403b8034815702ac36c403580361b247098e1f1c1a382c70a8035065618340ec816d1c52268c292842b08de267201ac6d900361b247098e1f1c1a3854195842b0c1a00d4714852508dd02ae2158035806a2f82047c047247d00de01b93d501b6023c01b80ab1d9a02cc00d8e1901d2019499340b3849a3a5a055c01b059e3862047c1a106ba062401b93d500ca1a5434486c70166077c0b8833d052a096c15280ab011e39aa152c6c71cea0e6c1938bc682e305c492d42958596019434a86890d8e0cf436c82390bbe4f14a3e82951da6023ea0f808e852b15649e18ed883bf06241cf40b383420d740c4803727aa006c3638e1703be0e7c059839b18d502ce00d932f249602ca0efc01b1c2e387c71482a5244e19ec0ef41a1803600dc9ea8e1501d2019434482d1006e4f540c48eb907360e7c76086c91c6a035c14a8ecb03423b1c913867b1d8611bc334845319a10a560c4803700ca4f541cf801b1c2a0df40e693370d2a1a2416582251d7e532c02f80bd0dfe1f943888295002e4dac119925b06790a5600d93d51c2a03a403293cd00e6398c0b49474831300dc16993d528de07340c48295059f03bc03286950d120f7400b87fb067a060c03d429586ba0af40e693d5266e019400d86c50d8e387c7148483054a183491388c7059e53b43f58e1d0dfa1d6c1d382950036388436286c71c52183424180ef057a0b5c174828504e21cf43d5877b086612ac63e42d78d8a1b1c032869507320e0419183471ba20c6c5a2418981de00dc9ea806500361a5434486c71c2a0b5c74983f700864f340398e6302d2062402d80fb283a4d0418d833d1c9a1c3402083150fd22c945988707033204721fbc03727aa38d400d8e151d821b2434a82d71d260c6c1ee804526d601247268ebd08e206c418a845514790f76077806500ed0b4602182d085a70b4c01b42d780ca1a5434480471ba24f3419e42d3a5ae0af436285df26290b46039818f0d7d0ab60fe821e834315640d042958d8a1b1c9b480bd00be230c3068f0484cb4e8c13942258936179a01bc03700624fda01bc031006e06f676682431d4d01d692686be806f01fc018801b039a524401b81bd244e089470f8ead1da63c3c783805d08fa037c05e86ff0fca1c441cf807502d2060c73586d5268101d6074806103d64dac03a4225806e00c497f839f0d2a1a2419d82250c0e344a01ac03506ee3062055c6c50d8e0d7405541df80361b143638e151c420d7430693e2837b00dc01886950d120a540de8ed31e1e3c2c366833b0daa0e6c5f941bd852a00dc01886950d12077c0de833b04c90a9600d8e15265e4894712429580620e7a132c39b0449096e36286c707ee4f5ca0542258c0e4f820efc2251e4106863668cfa806f00c436286c7006e0224163828303fe06847568ed3047a3a6a0d0c0310d8a00dc04482c70d8e09fc14181ff0546038c00f80d1093a06f43b98559265100de01886950d121b1c01b8ed31d820d7419d839f0daa023e1cd8bc6806f00c40d0922703be0a5412d82a50ee6010c14a835d01e2489ca4881cd0ab200dc3f5875b073601840789227039a50ac97d808e806f01fc38d873704ca00da152d2270062006c997877284b70d740189491039a01fc36286c7053e096c14480d715ba214456f8559085a3acc05e81fb28110a5691381bc83bf489c0ef428b8e0202f20dec2251db106860188689034206f424e92ec837b089475941a1806206840de849d25dd09b623b9394837b0174a4881cd037a077c1ae81fb044a3c4c23b80e900fe3b6406f80bd0dfa1fac38d873704da0996142937125ce06bc72c80f90339077e1128ec6837b1b24363829f08de06f41ae825b03be3b5478982890ab22b7212dce41044b15643b941df8d8e114c56d8c830512156476c41bd8d2a1a243638e351d8e3b0c2ac8453190635cc1bd833b18190686a4881cd00fe006c7098e211c2a385c02e80df08ee0d740fd80bd0dfa1fac38d873704da0a1414482871c123844042804d25ce038c70580a501f206bc0ce40ab8c1a502a036c05d281d00d636286c717b22f442158bca8063006c36286c70062022415d8283002e007c01a923d1c1d00d636380310d8a022415d8283003e005c00d8035247a386201ac07f006a1b1c01886c501120aec141801f04fe0a1414a93d3039a02ac07a806d01d603fa036c01b00da387a07ac0f3091a0342036c01b1c52120c709805d00d902ae36380310d8a022415d8283003e4f4c14a827f050a00d403f81cd015603ac07a40aba6d24d7c00d8e1f00da05dc05541958306057a0bbc0f3016b123c06840ab8d121a442f9801b1c2638a470e932f1b72389201ac6c700621b1404482bb05060a5400d86c90d2a1a24349852508de02d424e849b006a3a2c7418e7f1d0a383c73c8e871c5e02ac22983431cba14bc195850b181500d601880b50936127436482950a4a11bc36386c501120aec141826100361a2434980351c32) (q (ReplayFast.packedGroup 6 0x1d240ce81f503ee1c7439091290dba501c023811d04e20c3c39b47df82e203ac3eec04324751f6e2588bd88fb312cc34c82030faf0c74110477b8ef61b2a3eac04301d6257c3e9c299244602a23e8c13d028a041418d47cd8cb619643e3c5b509651f0e1d183de8f7b192c06847a380760a343d147b786b60e4a3dac28503be4eea3d9c0eb0bcd05c60b8916b01b605c48b580e9047e4d1c89d47ab836200f2020c041062a04723d4c3af07a50cde19b83310d391e9e16692588f470c543cdc097023a1b7437a4171848605c23cbc3290bd500f6146803c8f1f197c30147858ace13e20b8d10902e245823bfc02d04411df624684c48ef7039c0e38465014d1dde01683d08eeb0b3432d476583e61d940f547738b1a07ca1f0c3a307c11db691981f28ed307cc3b2c565039115de9a2857708d11d8e32b860a8ea3106c202919b231e13cc153c3a907a500f601e81f7012e39241374171854e1d4481b828901ae05c407486e120ce06c407c803b012e1bd437886dd26961cd413781f72252011c9e59321215e05a43afc5eb068e04723aec32307291d5e07881ec875f0ebc1d6869c8ea30a540b8474f88ca1b2a3a4c1b10e551d1e33485908e8303c4262473d808e4c8239bc28504351cc691984c88e5f09cc9be875a8e5b058435b833a8e5703e40c4433986721a3c1a047298e76504c1c041a983aa06a2000c2b100011c96022932080d711fc035452d825a14b20c4c2b103111c7e0418ede897f0ad425f471b80be4eb2240c48126ad1c662b592748e2715a493b471180a249c2386c6c724f91c2e07781f081eb019c07a470588f252d2381c07d29351c0600d932e8dff006c918407180b201c20cec07f0339026e03e809a84df0204137419f80fe067a0d1c07f03450f8e02f83e287c3017c1f0409780fa025a219c08308650f7e02f83de87cf017c1f343e580be0f92115c05d0455055e02d815682a3016c0a8415380b6054a0aac05b02a9053e02d814e8863020c218409980fa0262139c08104e510de041843684e30204138403980c600e237ec7e70fb91bee3f387968de71f9c3a446ed8fda1c9236fc7e50e9d1b763f2870a8db31fa4a2546d78fd21f3236ac7650ead1aee3b287468d0f1d9439546698f6a1eca333c7b50f45195e3da879a8cab1ed43c7464f8f6a1ca231ec7d70f8d18e63eb87748c671f5c3de46078fe2181a30dc7f10f8518663b187d48c2f1d8c3c245b38f5616ca30ac7ab0fa5184e3d58750801f1fac007460f8fc61a1a305c7e10d0d18263ef86868c0f1f6434345b38f6e16ca007c6d7001d17be1ae81cd05620e022f5c0fb00b64c8a2f3c0432641160603287fa8aff15a4950457d8d5e4b1a265c089099515de02a923a8887022c22140ad810a02b2054c085015108ce0328232888b022c222444981161122292c6c50c2908ee032823a846f019411b423580ca08d211cc06504710a0e044828284f7022413d427d811209f213fc08904fd12de044922085030224140436b8d8e0daa259c6c50c310fc603383f082bf018c0af416580c605920b3c06302cd01ee030807a814f021405340a5810a02920b1c06302c50586031816089631b1430b44ab8d8a186a22fc6c50c250dc6363837086db1b1c1b643698d8e0da20d3c087034d06ae04381aa87e7019c1f943f580ce0fd21f7c06707dd116621180aa88a3006c9cf444b8d5a4a32223c3b124c511060329218886b006c714442f80363892216c01b1c4510a600d8e20884f006c70f4425803638721fbc01b1c350f7600d8e168737006c70a437d8036384a1a1c01b1c210b5e00d8e0c85a7006c70542d180363822167c01b1c1d0aae00d8e18854b006c71342958086038491d426d859a4f0212dcf4503623cca125c063278d08962dd802e83bf0714365419580c60652000c08106ba09cc39e87ab0dee06240008096831302040e6835d0312067207ec063030603f20dec1cd00ba0cac9a041bb82d206b60218061276906a62bc8577282a0e1a0d0c5a90991065e2cf81ec831309cc415871e82e3095c7ca40db8486091c7d740bd81720db45e88be706ee310a05cc325064e42ba055d30d0069027600d8e0d0652384a03bc575161d01d63b1877c80e7011c93c4039808a027201bc7e90e3100d600d86950d121b1c01b819324da00d41cf833d035200e470f8ee31da639aca0f806107362f1c03a93d51d82099c039829f0086038403b4075806a00e49e48ed2807300dc0c986950d1249b419e81a9006a021c00d86c7010606ec98381ad035e06e4014801d00724f9470c8ecd1c72394402d80e901ae00ec03a93d51d7618341448e05012e0b2c11280b90dea034411d8ee10fca12742e2876d26ae3ba203ac039006a06f2039c6c7158e2b141bb8ad6807300dc9368035073e06ec98381b903261a54344833d03521b64216842b00ea4f541be8039017a1b1c04381ad002a036c19380aa80734f5414f80830d8e39947228e2d1cc60e6c01d80d7051201cc57a8ad906fe00e203ac03703261a54344926d067a06a401a839f017a1b1c04381ad002a06ec3648197015601d423740db8d9248a423740bd81064c1c0dc81af037649b400d8e171c1a4e947048e0b0556016c0e8803b01b6025c37987eb0dfa09b405e8e210902489c71240db80360a1414493d91c2901ce9ea86c500be) (ReplayFast.packedGroup 6 0x1b481580d9223a0e741248577224101b674287d5012d0106020902b01b2447411f934521fd01060698041033900c60b8800f006200dc0fd800101621b847df863f06ba0c94080817d049609cc0b086b706761cec17e8305282625f41a885ee806300dc0fd81710002034c05880b7037a00c405e806d030601cc05d80f9031208fc8a1406d81ca01b406c91e7047e4d148a140bd83f6010c08f80bd0e721ed413741bd9f7e1cac7a2406d83f601b41c340e5a08a01b480f40bb847e418205bc1af03f602dc07280bb1e6641149e5823f008e0e3a05dc95f26e602ea072c1fb0c7e06f40fd895f27760a141378739269603920ded045037a407a31fc1fb1f7e3d740dec35d037a4fac139400187b6000230bc49b07e1168617e831a800305c40008fa7006e08fc04791328aef03cca1744bf89ea1b2a251c5a103e5000600083db848e00da1c7d02f0e9241821c3d01f0e924142000c171001e00021c0c1f303d60a3e2b286ca84c7109c3bd80ba801f0afc1ce871c800305c4077803702e2000488b8f6f055e098c0d780412056003c01e909321fe060c0394041808601049e590928083010c19281c120ae07140d782af03f6074407b814f0e1e1c249be804104de43fc14285770151098e0ce902b001e424c0c1825b80e6025a007c32b03a2003c3709056801f0abc0fd808100ba00ec07b814f0e1e1c54934800f25ea0a2c1d0822b08ea0f6c2e283f1223506764af8097847e43fa000c03702e2025c15781fb0102017405b819d1f7e0d740e68749000201b41398f45050a3d7439c873b26fa092c9d5941327de0c8c11587e3070e18fc7f482c105d10676157803d033a4d1c8a141a9858219c4176419d83f61d24036819d030601cc3709060816f023415781fb035e06c405b8fbf04b60d7413987390e764d2ca0981bd0fc63d740be81ea816f02dc3709072816f0abc0fd835d039a09cc39c873b2696504c0de819d24b60e6405b419d8dc2414204bc097006e0abc0fd819d1f7e3ccc1ae818900da09cc07c8f5d0e763d140be941303821f8c0f5419d812e00dc0fd87dd208a062403680f9203e00e480640bda6964f2c05e411f83f6062403680f92796414205bc3250701025e04b81af006e0abc0fd808100ba02dc7df8f3306ba073404282730e724df49a593ef037a11d47ae806301a102de01b82af03f6020402e8061016e41141ae81cd04e61ce49be934b27de06f423a901f030603441b6880a816f0abc0fd808100ba4eec142826f26fa02da072c0bd037a08fc85040bd8f2e433205bc043010a01849e580d108ea4fbc0e681cb2199025e0d7803702e20b0415781fb0102017407281f1012e168405b8fbf1fd23f9c1ae81cd0912099205bc171058207c42d08031055e020402e925b06721f748229049208e407c1ae80b9017a12240d484be812f05c41608081023e02dc3ee8fbf012e3fa208fd1e71fc60d7492d833901720db43ed40e5855e07ec1cc82db01ca41141ae81cd064a0476394827281cb257c9dd80bb847e3dfa05bc081208a412404bc35d039a11f4132403782e244248b086dd1f2a039481b811d0dee0afc06a803301de0e74251828f016e02ec15991a1071e1ba437586ef006e4e1c30b8097050a0a3413182ef2252067432f867301f64664857811f02fa1dcc25c428f82e2458436e80e5206e0a3c08e44a3873a03bc8848f950dee0afc06a803320ce03e414780b70566468439b838f80e20bc43388673233e10748cc428fa2123e5437b80d500660e3c3759387051e025a1c7c6f701aa0e7407782bf00661c1c0f982e9050a025c37a86f126961cd4138835b071e0c8c2f590af094606148cd47378dd21bac01b9387033a098c04b47079d5a01c491986cb2332169420d919a8def0afc06a8033035e06c483380ef073a07ac0c5817d233642bc25186e926561d742f544a380e2097420d82f10e6e467a08ec6dd1f2a45848bd82b101ca40dc06a84a3007a44a401991090f461ba403886f10132025c142811d20ce047c8cc844d039a016403f8ead02e203bc37b80cf08ea0ba414594130fc51bde07787e6823f01442088751230d04763d1870701f21d2408e811f03ea0c3c1df821b00aa461a251d10922f607348b0835d05621b747ca80e5206e0354019805900fe3ab40b881af0362419c077875900e2094489487d30eb60ba4142827126fa501c9f786f708ea1c0c22684a323321f9e91984c48eb7442481b81b120ce01448b0917b06ba0ac43f1875b26fa09cc13881f529b11f4e077917b039a0d741588059058246843e987e303d607c40c5817d233602e420d838723321b342d0919c8fa745ec0e682b100fe504c3e9828a8eb303bc0d8906722f607341ae82b101aa016403f86e90e6a1d6436c8271050a1f4c3f182e88fcb16840f847e3873217bc191824b01711f4e16091a108fa12248cc92272339039636e8f951d5a05c407282512252257c02687d28fc319d426447b78ace1b2a3d1c35d056200dc39a875f001209ca3bdc1df12bd1d7e1ae81cd03391c86833804b0ef51c761c98395060a0dba36ec1710fbe442481b80eb22c21b8483380f9007606c4390917b057e0e7417887a32252011c9e590af03961b7438e87b703391b7607c86dd26961d7a3d1c2530f46467c06c87378cea4662390c1b1007603e4158835d039a))) (q (ReplayFast.packedGroup 6 0x24842bc8938917715c42ba892c917319bc26447ef8d560bec3f280c7010a22e43f78329064e0e5c8bf47ef899e02fc0458089010e143c84b90bd0f2a099c14494350fde43142d681a9095522e681183292075217e063802504651fae28080c90b060bec043885f106e216442e819909a215c42ae9097064e1fac3d2446b87a611aa45bc54b0de122560458085004e004c44a48ada0320ca4813460b8c1622a632a84e291471954305446f8ad611ba44ec62f107522561e984708a8f18b445e43b58ac2151c1da46458c8a18549f3488b8422084c43d4889818e022c1cb80348fdf1fbc425483b8c5a23f2402c83b1112201408d88189113045c08a887090771ffc41d811910852146267853709c9213e355814d0a6e045c287928909c920be35d8790905b02140448087204a43e414490fa905724b41bd889c901720dc31688468ff7021404482e3053d1fc6311885c8fdf066449347e98fd2213a3f6c7ed0c4a187c4a447ed927a187449f47eb8daa0d823f4c62d11451f9e2b9855c806700cc03893a10e051f96011815f2552059a3f1c2c3040a08d23efc2bd086d013e02780a88417082c106869c886f07f411a43e788fe0e9c1f39485086d1f762cf85888fb703ec3b446d18d421b423eac49b07e91f4e33a848d098d1ed615d829303fe09ea3d9c7b31f6e091c8b947b384b2090c12b8f9c8f57114c22790088f4741bc838860d20d91e5e20d841121b91cfe30c873e8f171834321477b81120b1406847738a4a49ca3b6c0f701f63ff23b4c05b29e11d9602a802e8ebb16dc35a869c8eb703140618658813f0b8404f829e81ff033c06280ff04691d660848166876312641fa42f389260ec2175c2f301860baa3a8c389060a0da23a4c5550d851cee19390b08e73133c29984e48e43133c3904737899e14cc2ba8735a5661392397c5330e5715d4394d2b727b91c9633487f88e4314cc9ee84e50e3b1e2c3fa470f82520c72384c68f06391c1e2b086ca8def158427b4145820606aa09fc145002a04fa376c6ed0f5d1bd63cf80ba87ab0b141ca43b187620fc21e6c3cd00320f52378c6af0d7d1bbe34686be8dd715cc2c946dd85fe0dba31fc4cf0f12138a2f7c6c50d95179e17f831e88f71adc29743b385fa0eca1edc6b706790ed626a84f887671adc0ad833c871f09dc1b743878f1215d43d7859086c7134495587a085630b141c9427384ee1492132c27706d1098e13b825b85fe0da2112c2e30cf5086e17c836283ef07fc13e40bb8f5e164a05cc0bb01720ca48bd41bd810a52c20ddc0150435067602780a6831338eca4783ab248d053e0c481cb029d06260c4908f03a644620c4c1d1039a075484b417181e21f920a7c1cf039a434208fd3870ed5047602d850b090249ac0ab40e58b6a117a069c0d3239610548e140d387fe10248e340bd8086029a05dc0b9219902de193814e816303ac04dc0492475003e10e821f06020c72006c0d9007e115c04d400182e200040069161001e091c7d34097a44607b2018c0eb00f5003e0b48073047e44ca006c00d048e003c01886e11edd00c605e800f801a00040b48171001e096c7b7400f8062034c006800102e202c400780e502d2025c03981bb016e062405d40e582d216a4072839d03e503960b4807b012d02c601880d3000205a40b880b1073a4c341c040b1806205c4000800d016203640b4809700e6039411f902e81cb00040b4800d035a025a05ec03101a60034000816902e202f41ce930d023902f63708096808316f41124031801a091c018403d8ad21b2a018c00d055e07ec000816902e203bc018803d0dc2109c7b780410ed900f607781fb02d200f47b78f45017a06bc0de839d03e616a40bc8fe4817b03bc0b480e5012d00f6157816900e602f482b90ff023e06bc01e902b008649340bc911e823f05b40bc9093223e16a492840bd82d201cc077811f017a0e740f985a70bce072205ec169017906260bc91e8823f03bc0f58073073a02f60d680bc806305c4077800d055e07ec000816900621b842138f6f0082047603681ea812f0abc0fd8fbf06ba07341928357023901061ce8fbf06ba1cbc3f1403182e203bc00681fb00ba00040b480b100623dbc7a281791fca01040d781bd073a098c3b4404181de065c0f58fe7073a073c23d80411f7d00c60b88001001a05a4039809702e200040b48073001a03bc01887df017a0e743b4403182d201cc0778031017a03961ce81ea817b0abc05d80b7208a1eac8a140b783f608fc1c740b182d23f8c039823f22a900de1da83b30d39003601b8f951d5a000400680dd01aa466481b81750e4100360b880ef006e3e54756800102d205d4833817b02de466c857810102c214748c7800d080a46642d481ed00db070c365400d800205a401b8f9502f6466c0b790af02e205d48338101280646740b0851d231e121488481cf0a0203bc02c8ead001a45ec1ce8380801b02041588041290200349fd83de806f05c4000816901d61c9401b404181020ac41ae8264806f05c4000816900e644a4833910903ee03ac01890370e9245ec1ce8764806305a43d9400182e200dc000803100da3e9c06a903f1d820904020406d806e0004018806d207e03648de823f268a44ca036c171006e00c4760823f00831dec899403187b6000401b817100623dbc0209117057e) (q (ReplayFast.packedGroup 6 0x16443d6921d0da60dcc1a08807104a0f4c11483c3064e42aa424c81f0b2a033403280610b12212442a91a51f3619d412b917090ab165440f80cd0b12212442e88550cea218c2e288c50aa6218242ec061048e3fb2424c5c5019a032c060806700ca132432d91a52412173490a481f8b2a207c41486011171207e2ca86b9019a030403280610aa615342c4881f1092132442bcfed048e4692424c0210022007c30088a511de242449d83d3117a0f0c110887d042a453240fc0cd0182019403180210022207c264860111de242449d83d30786463419490de903f019403188568b2b16542a685530a6223a4948881f10ba229240fd29111d203342a685890a62032c0328063101221241ca88bf11ee23e435483d9103d23e647a8379119923de46c837912852126066854d0b1220242a985310d7a1a3c34f86ad103e23dc1ec8931121216443d7878903b2062c39c8849063a046c43e48f78aa614c447188e70b221ebc3c481d903161ce441e831d023621aa40fc0cd0b12019448e8911122a16443d6921d0d9e17342e391b09013019c032806321ce0ca48ca47478e8e1b4a2cac531019a208c41988e9100e1af434786af103616242ca837311ed1656411806500c622fc1bd880906d6064c2ca87af103e1e7c96648f7a54a1d1e3a387f891d31ac435e48cb845220a2410c29305d11ff641087fc91934a2427148c59052203c1ec881a900723141a7834710052316403835510cd22f6032806305fa0cfa45dc8bb06ae0d5443448bb90060d4440648b99062189441248ad80ce01942fd83d9232d2176448889f1136217444b489d87b221961e1918490c3008400883d300c22184432890912760f0c12182471f55219603088630b9a090c1238fb890c7019c0308243048e3eb2430c06700c223bc12182471f7217347d6485f8c4a23aa3b1c6a70ec64afa42ec4cf257e164442dc7930f592166466835110d5215e8d2832921dd215606680c11171214e00b8232909b0e8c1fd83de908f15a427b4049809201e2422d26507e1210e06280c30cb921069628232834715640d14157839603ec0ab483f80b6074c9f3483b83a203dc0b680b69073041400b8301027505f60be8160906f188430f8d7c905720ac41b895b02322a0a41bc115023627ea415c98d1486045c5c247fd8ffa205c08d88029043208441c81191081208608b811510dd2056031816100460342391c065046a009406841b58aba1c8c0da480b8d8e1b2a400c2f30a5d149e35b85268ab715cc2ad47ff81460a7a3e3c08b01121f1a3f8c3cf0ff61fc440e87ee8fe31fec3f647ef8c061af22a3c5530d7d0f3e1e7854710a51fa630691748f9b0c9c892446ba1aa0c9485b43cf8fca1fa41e781e1116e217c235885b0fde1afc40e87cd10c51fbe41b808b0046004c043854f0aaa04f442c8801099e045c0a6884f209641442ac885c8f9b18143f280c9018e1ab4430865d072e219431d837b21aa0ca48c1446b90be07843f280c7011211ac3f7884b04ce0e5c426837b0f991fbe45b8845017e009c0118013103a211c35f854f0aaa210c09e87ff107e4c841e9814d078641340ba8f5888d7217c45b87e50192031c04387f1033211ac35f881d072e162c3f7880b04ce24642bc894c901702240439101064a4442235c087010a22b404a80890a9e15542d285a90b3e1fbc405846b11fe23dc40a8267029a422a235c08b010a009c009846a901702fc00993210116009c04480870c0a225400083d311ee20540a688ba8fe3217c45b81e101160224043882b0fe2099c0008927103a1afc2a785550fca0214013801307a6202c2b185a3121e23e4410814d1069202e44a880a903b022c044868b0965202e3f280850046004c2aa813d121e240c47c8821012a045c0a68ffa8fe3217c3f280c701120e5c3e647eb822e21423e6d15f065242ea1e7c7e90fca032405f8085004e004c42f87eb0f9a1fc4405889d0de214c446284c5079e207448388e9124223ec26883bf09c623243c3928f0ab6114c41a8329231120763f287e910be1fac3f8880b004e004c46283cf019202fc2628889117a2074465883b10ad207640e88549197129c1df91890652436a45ec81d10b122763f587f11112216c40ed2231139202e04280870ad215f40e481d9026e20741a488748fe3202c3e687eb10be1fa43f280bf0fe20324043890f0b0622f2464d01d065240d23e6c7eb017e1f3446580bf0fe22322465c90f0fe34aa40f647cd8f9a23f42b5885f0fd21f94063808b072e02e446587f1085623ec2b98900919724cc493857312991f363f588cb0d7a031c045808909621f3433888da8f9b0324063808b01121f3247ec8890d95236e1cb839e91971abc48788c9922615cc48f48bb810a021c41a88f911c215647a79095082242423f5c8bb0fd520d641a9021089e407241ac45308aa436a3f5c7eb106a1fa2462c56b1129230e0ec8556906b140442f87e50192031c1cb858903b2022404387ef117e0dec1ae8835029a42f23f5c5010fd21f9406480c7004a021c2c187eb0d5a08ec1cb88bb0fde22fc1bd882b0332213245fd0d1065245fa3f5c0bf0d7e1fac2a981ec8fd7217c28080c90b061fa43f280870fd6210c48389030ae222f60cc87efa12e0ca488647eb8fca1fa43f586bd10be1afc29885010192160c3f788bb9176) (ReplayFast.packedGroup 6 0x1fc02f8505039e4d9c42648858ace13f243ec3f91fd921e626884e290df1e243d785968b47168c365486990d2104420b920a90d347c420e91f690cb090489c486387f23d7a2f6c4030bd9217634d868f0a5d21661ec9192880f101c2098fca909321248f9841f23ed212620a8417241d20f61ff840b0812480240fcfdf07f63f52409c3fb1f592026a52839a8fb7116421345f19fc6115479a40058ede4d849349365000a05422f6c3fd1f9d14a62f8868b0bd90d060518472862b072c3ed414b862a170a04cc8130a52052c04c834100ce0084008801f103e20242a9854d107a234c44688cf11a212bc3f088dd0c020f4c46a822110d223641e183d9229120f62948099103e20242a685531026052c1a0806700ca0184010801106a220f444f8897113612bc4588601114a22841e983d90786232c7e5483d8a5215342a9881302961ae4298834100ca018c3f0833f10ee21bc43982f5095e133c442860110f221f4418c5af0ec5202640488bb0fc2201a404c16911761f84404481f869e026429488310aa6207a418c81302960264294834100ce019401080110696234c40688cf095e153446e88d10c0223641e988d507b208a443248258786133c46492be9027026440988910696233240fc34b1019204e3f0809910b120261ab888c82970264060814b02d207ca0a5c809013214a406680cb00ca018c474839511ea2244466880f06f215342c488be81330264294834100ce01840a585490aa6208c40784a71092204c2b388090c022314483480986821af4431890282970d040a588e90d7a1ab443189031122202440f8065048e09748d8481f80ca018440f8f9a82970d0404c814b00ca0184010801d00220f4c41e88db102e23e44078141104a20c41e18f910fc2180442e48db8296062c29448bd899e4afa41ec341107a217e312892e907b12bc42f414b82960d040108011107a0f4c45c483d829602642948531101e239c471854d255a23920a5c0cb0022007c0a588bd03b2091c47e883d10d61f8494f832111d6087c31288f305c6236a47ec34100ce019420284111226461241ec8e3023620f245ec099048e22f247cc06700ca0084008880f080a10441e988cb848e461245ec34100ce01940108011101e101420883d32309052e04c85290296203c471854d03b220f408d886b0fc222f4066806500c2160c7cd48bd9122033403180610652232a0a5c0990682019c0328061004200440a588171092180441483d3104a0f0c7e58f91048617347d586711fad052e294854d029603340308021002216241e98fd282970d04066806700c20fe42c48fdc813314a4066806700ca018c45e86b901320cfc34d814b0b0e14ba45cc067117223be202841120e922e6033806111273d0c1fc8f40829705a40a585570a51052e031852900ca026419c83730a620d0406685490b12052c47388e50e5223d20a5c8ef00c6018420283f91ec63f4c0b684f31e950266294834100ce018c04c814b121e1014208817502de413c27990d6829714a404c816906820304033806500c601840a58f931ea605b479e84f303da3e4409b83f911f9052e29480990a92052c44888f911c9052e29480990a9222f41a0806700c2052c25384af117223e445888930c02159c45283d9120f109436548f9829a23e245cc91b0c0222e247cc5290a9203340318061119716247b1414b869e227a04cc8bd00c6018401080110132052c1e988cb113e239c48288f9125d232e465834091f30f0c1948f589197232c300834f112212bc45848cb804200441e988cb11f20d3c0b480c100c2224425383c311260fdc04b414b8682241c48741498296052498749078822008400883d302de019c03190d7080a243a04cc34100ca018c48385010132245c0b789132155245e208890e81330194030816900ce018c00e80111f263d4c23c816d1e7a04f40e081af1e5203644898f9107f20e8c01f845707be047c04c4913804200441e9490f869e2242483c52902d2155a45ec8e91179207e03180611ec63fdc194881e917b241c45e490380ce01844819211083a3f72483c34100c21af443188ef120710142018ff691df019c03180611fba05bc87348bd80ce01940318891117a1af4356886311de42cc87385cb21e923f6448834910d522f60a688e510ab1abc35e4849904612bc41845298a520d04033806500c601844248ff121e646ac9068329080a4ae444847e18d6222f2294c34100ce019403188490a521f8447e919510aa42ca3f0c06300ce14a403082471fba1f8420088e49203142484c486990d2085446a48ffa24e093c8b4452b8d5e14aa47ec06700ca0184200841b1f2523ee47d85330a7e239247dc8e70a6a244247cc8a1045224ea47bc23d04823eca295c06700c6135429548cb921208a444b48b9913608a448a4863819a1abc2c44861913e08a4498485d9196201a3f0c06700c601847f88f630a123f721a0c34100ce01940318061109214a43f08ff11ec63e6c7ee83290a124ae444d48558a1223923f0c34110921b0c06680c100ca091c12b91a50fc245c2424c0cd0de216221a0c341019a161a2cac4f10d950d06030842f068205a403185950182033426287190d95207e2e588a48b2b43bc0b78fec8683207c2ca86b90a6201940318021002221242a68549104620cc40788170d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ea756ca190ae228323facc6706f62f8a379c6f30fe91ece3d9825d04b209247c64ea98d623aa2755c105020e1a72754c30906753a9e1a8835513a13a962b584709d470dec45f4ea18d8a488a74ec5731c893a6e031839306713a662578e231a350e2e1c580d09d2f3a6474b85430a6a270a74cccd5197614f44e04e97937a14dc65e4e95a4ae062421c925e9d27436c7ac840521ad3a4606183949d1f1a3c35f4e8d87520fca745c4d1099e36ea743c2bf07293a1626884cf19c93a0e0378f829d0318f43cc46cf8d4615e426993ed0d9d39fe2aa86be9cfb07fc9534e7b8c5a2aca713ce4d1c4d39e619392a49cef1acc34e88fd8b6e23f273ac62d157139ce02a83d11ce300b410f4e6fa7be143a342c6850ab939b63168ab687db0fb42f94e6b8d6e4b0a709c4db0b6e384a734c4db0eb9361630f8c4895d718b45754af18c5a36145784b0d8c5a2c32680c61f1a01399e2a486c09ad715e46b54e658aae1b02731d293174139869118b049cbf4adc3694e5d842a2b0a6c6c5331b19396e02882ac963f2c7c30e86230c3e2c8272cc5730aea36ea03bc57300ed395e35186a5165d04ae095855309f138a62b985751409157e2b9855e9a6f0d4471447219a561c8469b4e5599322c12729c34f12fd137e01684de9ca3336c1ab89fa9a4f330c1ab89dc93eb14e45b0453b93ea349c29d89d49c97392c69a853713b5393e06285889c9b125471d4e4b8a6a150c50349f58a7215144fa43878a7e0e1c9414e498d7a1b0c35785569c8b0efc253853f253a21e2721c36f07aa0daa69cc6a11a7109f60ff827c9c8313442ae40a98392038c05447e789a21f9a71ace3508e538fe0b083389c7b15a4095855309f21a342a34e399c6e2e9c2b88b9a9c6f15d42b98b8e9c6b10e42644e2da7ba2f121b6c36b06da02247164e33810e02241b64e2f817e07ca716c30b061a00ba714c355068e2662713d2731c3d3346668847084fb0aec13e4e258bea4a42711c4ad094e35222afc57519c9064e0c9855e9c434524285909e9647143437d87a0963f2c8c3148625163d2c8e6ff862d1645387e0af852e9c3b47ec90483ff1fd9386e6268571186d32ce2b98cb29c330de49ee4e1786de0dac162827c9c2b15e46df4e138d661a72708c6c7060a1ac434e48a991521efa707c11909c9380629f83c309c5379e31d86a10d9d361630f8de6957f18b455f4d7f9c0218ac6c240a581c60292310c61f0c4235fa706c1171329378e2b18de29b6f36dc3df4e0b802e1602704c5750d9d2c96358833a8b9f16c431d85ce961b187c58646698cd2195c32a86a3099e15d45924e058d6a0cfa6f5c793064e143a6f4c54d0d5e1b024aac11912a906de04681b692d30d544b44de78c462bb26e8cdd11bcb2afc3168bb49bc712f42d54ddd8d6a4ad26e8c61f1ba1375e02680ac9ba3188c55d4dcd8d760c5a582cdcd160935ee182838906d52c166bd862d0c562c126bdcb1f0c5e35ea6e6c6210c3e188c5804dbd809a029a6dcc61f166936de32a84e895b7122c56d4db58916111261fc601187d36361e292809b132ed46c1c62b16f135ce26884cf1b6935a624584c89ab71ab42f9483185f2134c4184d458d6617ca689c56710153346a47848b08e532ce2ba8db4995f0aec1414cad8c4a37ba654c63b1bb9328e00c8220993f357c3128d54993b136c0174c998ad6202a648c6550f7d322e24b82c7050600b4a474c878212069a642c0f10991320e24b86588ab714fc1b1c3630ab518de35086370d9d31f60c586c298e3062c35f4c6b81e60bc261fc6ad0bd12f662b985751b11258e08d811912c526ce2a089b28ab713442ad4bc1818a07c2592c4e30a1a0fe42c84b0f947a14d45c844dd89ba1a72570c101067d2b7e02a83d295bb12ec56dc4970cf52b661a88d088b9f0f642e74ac58aea164a552c3c325052a8e1f785f290df14cc08d886f0e712a8629f85331a752a1e31b86d09507363429c8d2a94ef14e46c84a5b8c3e337a521c53f0a6632f251ec53f0a662d8a4ebc2e3073d26de10282c3050526ce29f853313ad256e30e861f1539252630e861f1be125166ce861f1b3d246e30e861f1b5122ee45d8bb50c3a2eda45dc6250c3e2f02424c485117504760e9811c80d70374035483d8942246a2f6c40b0bd9073e41e88488347073c0d147d381e61f4a427c4cf109d02de0e880b68e3f11fc38f471b85661c6a240c05f0901240e02a8902927f063c46d48d3857a234a1a0c56b068122562b188948e070354381401b8036498249ec6c50196018c01080cd291e01949c580349197176c465452b8a9214aa25bc2c3096d22263638888927746ec8dc83ff1f5124e624e82c701a1214608c885092671a34360492d8bea1af2494c2bd0471249e0148015044124960fe823692471a6c19f43e387460f8a490c051028520de41b89210c4e18946bd4921906e37fc3158d82906f187441b491f8ac213e20bcc1791e71246e2028868923324649c28d5c923318dc31a8d5a922f03ac178470d86de0a4c386490f96d234ac08d8a768223046c39040e182224b3a05ec0e10179241e022810102fe04f2481c29311ff07fc10f48fd8b7200ba47cc36f072d23ce2ee861690cb23fc122886491b703a403d48d38bbe08e21c0c0ef0701232e34586910d2e4b1415e823491933d240b790549177) (ReplayFast.packedGroup 6 0x882049c093004e008c00980251c4a21120e5c28d0512416a0d1c08501120a7a0cfc5f5081621a2049c25d0125054614881511e4e0a1c796415185120a347bc40938126004c2fa924f0d85047638486bc81273bec71290930bea1af4345868f018e009411d8089010e23e41b8809302a20474457415181160224259411d9282253446385cb06f63e3a049c7e5018e009411d80c90112181432e8093023a05242e588a7128e0dec46041499f1618347cf411d9f4618347e44093818e009411d808b1f7e3d747ca85c70656229a048c1cb01f60e9c23f850b0ab2047424083e70ed61dbc98d88ab24d2068c0cf843102a209a4135809101260522719ce3320ad1b7604480870db90a467958f7705223e82849ce25018e009411a82491f25424605182e324464c641cf508da4ce4a7c0288278a1171f8c4658524a0eb17cc223845ea0e730bc3128c34a0e331143128c4aa0df18b4555506d8c5a2592833c625166941864bd899f0236254a82bc7fb079d41560c2833ca0a32634756c62b130503de07b815295732ea41098ab88eff01543bf83d2842308541088b1681cf1174073848b098d1d9e9888766936726cc7568a22a09f16d4292427984ee09e410f504d8ace17ba825c4471ab50cbe2f99047065e1a72824c233040e0c6a823c2c91081287e30f8a1ea08b3e04204914e8eef005c3bb4c6f86020c6a154c49d0551099e5778d0d04ce31ba02dc05900b5410e14e8eec80b7016c02f8f5a9cdf1a8c73786d2a083133c35193dd0aea14cc737503f9da60eac01a5037a502133c94544fd8ad213f281acd0f18de0dec5f65031859208ca817c2c7050540ae24683f4a05340a412c82530492448a814d029047e09348b95029a282090c89845c7a052463c2e391a0a053172c2e49204a04f00ac0b35025a04a2cd41088ad0a04b08541098aaa91e318344785023859a1962810c029027540768618f55081242fa13dc20b04f5406e10584ca9fcf00547f3501985a61b2a7f4c08100fe40a27f3c02b07a13f9619290989fc70c9480d4fb7a2be18348c148fb865223ea7d8c0ed00f529ce53e8a750ae629ca7d7c34b068e2d4a161c205058608ca7d4c0eb057a0bc27d3c10902c13dfe10e82ad1edf0bf4028831c9ec704040b14f59859608e27a7c5710b253d2623b84b49e8b38a4017812106393bee2fa88e882b70bf477d815a9e4704dc95e4f218d1e0c6a78fc38d073d3a6e56d864b08bd3886325852483b718f43fb40df81be076a498c1fd046502d607680610169083613f827b041a117a497d113211a142c88a491d8d4e182a2eac2290ba924461a4889a9067007c4198098921b15d404c48e791ce1afa411c0cb00ca208c7088e9a91bf007c04c86af11be15d4468421b8a4a098410d48b19142189445844458c221112482c199259923ee193917891cf1abc456c8770131227e1ff91fc90ef007c43b891c906720cc2ba881a913b24f436548778aea15cc4864861864e0c94859485f823613a2411c06500c61a64345833e803f019c032801f113e0d3c1a3882310ee4aa4473891110be1a3c35692991262218448283d9115a23ec35c919290bf007c44f834f10464aa4488885f11ce019c032802100221af42a38601120a0f4c4988861113a24ba00fc0990ade019c03280630042004400f87e125721ac443b8221125e0cfc10a835511ce1a6c411847b0aa6244448283d30786388249ac2e30cf1217e42f89349e3b4af41104f158d5e3c52752c0a31d4904ae2b4812a99171844645417d820205f278dc6b11cfd052602d81489e33016c9a147d985261f62002c05b00093c5e17082db01a13c562a586c09e2706642ae4f1186060c72393c4d1022e139439381b29e1f0a8c15082db05053c362b992a49e17149425b85f29d7f073c7e88ebf1fe53c260ae833e9e0f1a64345833c89cf13442734f0586ee265a262c48b09893c0e06181f29e03136c1dc4efd8372390a77dc1fd1cd51d7617e875c9df31934771867a9def01bc21042d987ba0b64168467f8cfe1b4a26ec6b309b93bd675b81f29de740bc89d828922653b9e77391da9dbb022c76e4ef19de246d4821828d22793bc6778828705224102778d031051244d2777c37706c13bb61ee803510120d0a775c48f0b113ba605f80c705d13b9e8ff86cd24053b9615d827e9dc3033c7704ee385760b042924ee1818a0ba216cd2fd05b20a241cd428183fe0a02464c8c902ea05b47b04edf8212057a0ddc02903753b761d5802e8ec318643b04edb85c60a8a76cc2cd072d3b5e162828290131b1497888089dab18341374ed3a99200d2768c3b708853b3e27e8ecd8d360c72765c161067d056e0ad8e6b07b63b2616482349d8f0b3432e4ec589320fc218ac50b06291cb639683389d872f9c2b98be89d833ec48e283ff23913afe1fe8fda9d7b2b6c71d4ebb86ee2f2275cc33f021b043434e4eb781860e4a75ac4b30c9a09ea759c125005d38a61808303005d2c6e1838e288a3f147c58ac5150d392c4658d8b150ae22c42714c309005d36ce165823497b3129c2cb4a3d97b238a249bc4c50cf524ae2718879099e36ca48ec937125615c448e49f5947a27d45bf4eb189a615e495f446f814611ba293c5270d6e1a6c19d4bcf86ee0de45e74eaf86ea26ea714cd8b0af2365a4d9ce29141e15e4503453b9366)) (q (ReplayFast.packedGroup 6 0xc0fd819a81bf01c405782e306fe03d423a80cf019a032480a80091e4a1e2c2ef901701c2403c0bb848b202640340fa8157045e037c1ce9003200e0acc30686cd0c8e1d8413841f58586391c15040e1815e0dfc80a80091e4a038480980030eda400a057c0091e4a0f7c80080af1efe391a0cdc26f202618340cd40ff873a401a07ac0ff200217141bf901501ea095480b85cd20160bcc0fa900f0cea1f4c917848d070211c20fac0f501fe40040048f2503ea0aec1748293051709047ff41f585520dfc80a80f504aa405c07f90010b9a402c2e282f3201a120c04182b700123c9480181fb0c1a0a2c80483a9245a0fcc7628ee120260a14258876503ea501c808883f0ce50a2e2418411074a1e3c3c042558ce20b0417840f581fe40042e2837f202a0f8432f86710cea0b7c1719017201e0adc2e6900b055203d41cc80091e4a016412a82f3093240348098083073a401c36681d505165204a0986190706190c3b4835b0c0a3b9480143e186fe1714301901484ab019c068802707e103fe2e2800901fe3c92115d2c50469074e23c83f907c1055e0e981d502ad054e3ef8fff07ca126c0a982552029054e0a9822a87cb03bc39143858596177c39141a181e219bc24881a08703131c2b184c886ff002412e8f24866b0afc077839d05d109c615e8675046631ac1918384841318448174207a00a08160048d38833712548064153833638ac2909013040e08242899011040a00b400b83f1202e400c159808105520314249900d095618340a981f58b1e11f402c841b123235846a384b90af61b8a0cdc02d07e503d623e84870906403c805900d011603d20aac47d05724d9206fc0ef0eda0bb2038c00901be3c92001c405090e000c0ea81d3200e3fec15f839d00e217140aa4071857e1014243807102ab03bc1548e2b07020bc40c2865f202214142c7923707c901c62e69001066a24a2001c487056602040cd80030b9a1c5a001c0810566121c0cd805f05524f9c97a948127f61b6437484050e0a05541f280031ff6140403880ff02d2400438d81648337017c154948127f61b6437484050b8a1c140aa83e500063fec280807102d205840b282511ffe4af449340e1857a0bb41428631119611e41eb8e2b092a1cfc80693750ed61dc49be88ab0c2a07d42f1876d20060acc306871f00d6191c138835b06fe066c8038ffd01c20cba3b6c293015d07d63f18235200607d43b2c2b31da91cfe2e280091e4a0f7c38bc0ff20010f7e00482471e49001600283de8ce714747fd42a981ba0aa22e5c3f90f85149e00c932087c719cc264420b84160a0a154c0091e4908ae2f2823482ab142c1f24153a4763c9207fc7df015f09447ff400981d200240c7807a80131b0c07f900b0012172c80b9007015e401405882c1127e402480883fb0456400419282a901fa3fec28481d102aa1c5c9fd83e3109a11d40a942a980c20ce40c193cb00260054154852702c108ae95c88d281ff03a4115900101fe006491d45cb8012405c07485cb015e40122e5c2cd073a4fe2247c39d07010556284817302a908ae07493471961055e7fd8335200d0436085810c81ff179407f83f082a717142e5865b0ce2405206fc247200102d61d78764815f02bc1219000815f002480b82cb0bbe10dc1268ffe8013382c75d8ffb0012401446d81691d5e40040c79011090e03a404d900907f621343b7936124d21e0c0578323064e401c1648852815f01840a981550eda07440e98087200e404c16480b501a2403c24a888301bd002670584870162402449f901107f621343b7877126c249a497a8783006205a40579001056e1734194822b0012054a057c0b1201203a405783230e7d02be074815702aa3ff405781d103a6021ca80900720260e7424a848f1f524034807865f117d3aee074818300f5382e2808e0b0a1224fc8084e0b9ff603a40c18161002a4c82429c85324751cfe705923a84df0acc137873f0c813abe11e8fff048a3c94712c0e9268d3836074877a9a73095c7924cb1847e3ffa64bcc971fa210148fc4c9787f20ffc7f54c6d86364af4542c051027928ce5198a2a949725cc51ac62f13d528ce54f8dab19561c9c6f0496d8c5625b24aed03519620dd462d494f98aa342c1ba8caa8a47148c5f5837b18d9148e1bc837717a9146e81a837906ee2f5a289c51b0a261a72290c5210a464b124a6c8451d5e2742422c845135d251e32e8a0292832c6c1ed490b9216250451a81191465250608a81171565242e4b7894f02362592463c7ab20f11156441908308aa403a441c457089e4032425c84b1216046c441403381aa00ca3c0c44f117e18343c088ab08651c6e191871a9183014c0a148bf889e3d223c5c7e30fbe0a823b4c2b30f15002e3b4800500160f7a457c8af226209747ba48af84a2094c7ce486190c222fa434c95d150a046452248459e0a266232ec9631c1a292a195c32b0d79043e08781aa886318b4571432b88620cac32e47e586f23aea38ecc29191e0dd46714709992e30dc1ba8cf08cf33b8c32686788cbb1abc77545c78d4634e22cec71d10f1120627786ca88ff10141fc8fd4886319dc361864b0d7a1abc3ee43e787862cd21d3c5550a9a16121b8c017005a0f4a195c59d0d850a462d285ee851b09a413542878f8e1fb2135c08501120a82134c013004a) (q (ReplayFast.packedGroup 6 0x1e6e14589610236264a0e5c1cb0005035e01d80d7051203e607c81b10f352d1607984c89673141428390ca962b00aca644afb8bf2170a55fc53909a615c43b146d38d4215cc3694aa3868e2f8a545c5410e4d29fe3128c20928f4a6c37546f58fca320233fc6f51c81199e3d286670daa1fe433f465d8cba251c5458115171929060638b1b1481291e02a82a694831adc979894084e309c44fb811b131119fe33f8eee93ff18945bd499193f6187c4ff494f82f2348248cc94d0c4a240e48c8902929b25345ad8355139d25361a88357132524ce4998a290c3e28ba499c6250c3a289a491c9eb0c4a27c2417c4e9105e1cfa18bc82f062d24661ab83511319240e5aa83551391148e291894e91e31a3c34a869b0415234e08581669193134c2bc850c825f12bc2548d6e8247048c097802e84db03c413647658d421d92334c5350cd1191e1a3864688ff1a8c7044403880611fa45fc6c720851e2e2b0878a87c703cc1f143e58ac60f92455c0611c19172e23c85ca852f0a5c73e42d9a6320b62441c6c5051d21a6171829c82ff05fc6fc40a78382029a429c1b90969121603e8fe8862b121418a484d86123ae2422c6ad154520863638eec90131b1c40447e79a66352c2ba8d40833b038c0ce479580a24ac2322c68d124507560ea86cd0c8905e60bc8c97081210041fd8fce82f305e43ca8415081a3f623cad1f108363f2a0bcc17923e50b2616482388e8f15d43a3412b8aa624cc095476d8d5e399a2eac5fb0ba91da645d876913221db41ab8b588ed31e543b48bad0eda2d649548b970fce1ac45e18b390aea4adc70c47e7972e2db495a8bbb0d4e0f645cb87950ed22eb45e185750b261ec437d850d09a62e8a3dec5fd0d560f642d782290ba51db645d876d17691eae0cc87e68edb1db43cac7bd0f2a2e5a3b6c7ab25262eec3b68769175a4aa45cb8b6d0d4e2f0c1ec85750c562de46898b890fa70f0c81b47ab8eda26441a78b3907121eaa3b6d29317761db43508bc28edb2eec6c18b6d168a1da45d6876d17120f0c410899125522e5c1ec90370aea2f0a3b6c7d30eda1eda410c7d3148e1c9c5d147958f2a2db23e9cde521223622331c2e30cc63b6a3cac769175a15143ca47c39fda05d484247bd8ed22eb429c8b6c8f57275c55f4795a55226422eac6ab07b217523c7c2270ba51e2e2a784f88f07058478d81668ee3127432c476f8af210ba3b4c8bb1b121da46f185551322158c1ab8b5903c21b2c3b6ca470d8e4c1c1f48b4503322e8a3b4c8b725262e5c3b4854f1712133c5b685310ade2eec95f87950f122a945da47698ed22db23b5c5fb0452465a3b4c44b17762e5c1ec83b10ed2079c78d8b5906962ce23b4c9910a7a01bc46d8fda82f305e4903475f9bda066455443e389220f8a05bc0b7281a1d7a3b2c5b10c76174229dc53b1c9634a44fc853d1b151d862d487408ea7014c279927f02811cfe17c83168e631b1c0bbc305071205dc6bd471f867a0cfc164822a8ddb06cc3768f4e8e37187c57d47179d1e0c6a382c54f0d851ba62bc8f128dc70beca1a468582b61682339d2bd0b4204b4156466da5522702335c37727b9198e9ff821c88bb0104259443b88ba10ea323c34b1ca5190e28c81648c4317dc1ec92108c1f16bc353860e8c33177c7ac43618fe61d4c3cf868506c1114e7e784531f99185641a90d88c2318444cd834b137918461ab834f17bd181601b83ee8bcf005c014813c8bc7030c0f5458f80a61ea22bdc8690af6045c08d898e8af727f408a8b868abb0dd41bd8cca8a4302fc0f844b9820e327225ac103034d029e071804b014d126e01b83f28933159c6bf85670c41124e5e78be4890f15cc37a855c89073a647118d7088bb0924457443b915e091c11f8f8687cb1a2436543e18052005410f43df9bc232a46ef42e982660ba21d4ce6d173d0e96171867c870b19343de4383879622121c0cf6f0b410dfe17e831b07b608640ae802e86b70bf473542e98432179a154c02b003204ea145c28b022e0464524428b951204545c5427184de29fc08a8b8084df045c08c8a40840f122c22e8e3a840b022c24a80d083fb07f482981751ebd07f60b6816f1e8d07ee2b88dd283eb198c336866b23a907466ec8e591bd9066e937858882f71a3434d833c82d743dc7fc816b210d05e664b84111fb505de35888e925722c9419e839f11962c547d3406b80ca01aa0b9cc450c5a2b3a0abc2770965054e7b69105048243f2082c31b0642041402581c7014e159c09e40ff919205cc0bd817881eb0b3406840e1908a25341bc837b136101c621d80e480d707f405a4003840e03bc0014009830a0582001c20500123c94802837f202a000c035900f07be400415e85e502a501ae802837f202a19d4001848d1c561cc2001c37f202a38ac001806b0cea1cc2035c003201603d40048f25201e0aa4202847900e240349ba93610f06038480180891dfe5404800806b01be197c25a87ab12060a2a035c0631ff60024792815700d60ad407f415783a203fa070c26100e2403480580091e4a403c202800306fe40541ef900111960e14a8084ab11e2405a06fc2bb05e101c6001808b2a0201c2057c2bb1041000e80580f506fe405406780af01be09542bb82f1202e403c32f80032002232c61f878a80070a1423a80091e4a09047ff82932006) (ReplayFast.packedGroup 6 0x1ff44aa48a58bce0c7a450cbff0c4a3012008c01112711e56008879482470044091489d80222902136c01104d91176008845c840b0044102437f80220dfa25cc0110971226e00888fc912f004473b438580220e12448c011269902d600880b481eb004407a487780222502439c0111e2d21ae0088f4490cf004476e438b80220e2a42ec0111c5120ce0088b1a86db00441b6477b80221dea414c0111dfd208e0088e30837b00440de47a780221e9a40dc011250d14b6008852c81a30044068402f802200ba407c011243520363158b5e900f18ac4e947fd8236045c4c043c5878a274a3f0cfa7067905c60b88cc28fbb0104139478b8c3e18946af46238c3e34ea205c40b0c451c6e3158cb88adf095c7c8452b868e2daa26fc62d155d114e3168ac88327028c75281c90846064a205c62d0e3509062da8f0a8373028c15041718c4a332209dc02909bd043634e80418022010206fc1b903d503061e4874a8133142c0064067802204cc759406181de037a010c10102c1007e0868160803b114c797401182e2007c0108011116e019a008c171003a007c01080610182004404c856f115a1f7418e813d03862272060c52b00cf206c1a7889a80c712bc0fe406182e2007c0108061116e0902030c81b122221ca010c01f25721f84358840b004222dc411880711c9008604c80211159007e49e801f00ce03040b88063027601843c580ff026e20a23c5c40b00cd04ee28081711066019c49e8706803f019c2808171003e007400888ad08161afc34681e10276247a033c0670a0222b2033c0670d7e24f41a6c5a50d95019e03381710d1e0d3418e40678a0205c43c5806700c6018400e8011115a050440788230ffa201c356880d01fe231483f480d8b522032411c93d051d201e48986bf002205c400e81410ffa208c403480f901e0d54435481787fe46220b8c17101324aa443b478b8a62239c49e801f0f1614c40b8801d03c2004435f868f063a1c1c09e478b803e14c40f086bf0d1a1bc40b8806300c20074008813b0f1603fc40b881b0a6a203a3e6c7cd1fca4272414c70703d9208e06085a903d900862b78020901b244c403c06700c222e483e907907fe3d1a401c251048e44ba3eec06700c62172120c0990ade22b49548021100505c60f3801e819b090485340cb94d64342032c0a30545001628580048043019c03280630c8a11ea00fc01f00c601943228822803f007c1a5880c803f22d43ee801f004222c200fc54d0aaa226c486801e8043224440680cd06a2219c45087dd100e225c1e1802100220f4c45a80cb072a019c0318061032205e437881290cde05c444d85351dcd201e03180610aa60644098835110cd1f764068357100d102e2a7852b11590d3649e801d00220a3c09e40cd81960e54406806700ca018c1a680cd0fba2344414840b11f6432a414c06500c601847c783291ead1f76033806500c601845bc8327064a3d4c20590ac819b20340658395019a22821a6c8eb019b033444888f506f21b0c35e86af11ca0d3440785530aaa1f7447140cd8d861af435686af019a24544a188a506f20d3441485530aaa24243eec72f003d0336066806700c601842fb88dd16f222d444d83d921d23f7c0b787dd100e18842aa8575003d237603388d123ca0f6444d48d584863de2406c8d5101a189446e4b7980ca018c46fc327064a42d246cc5610b5523460328063119b2de48c0488d8b5e36dc2e1480d8196019c0328063119a237c45b88d1101a1ab4358839511b222341ec88cf91f6432c19290ac901b237c45b88d1119a019c030802100221afc35e85550a9e180440688cf07a6235446c806f07860f647e548df919a019c03280630042004446f80990d7e1af42b7860111aa236464488cf07a60f0c64b888d0c8a14bc4564c9780ce0194114834f230a20341ec854d11a132262a488ac98d7093c7cc4c3f94d6433a590cb210c5e35f244fc2c71609100e2018fef113e482a5ddc055001d2e8e8818329211d2be694c868f0a8d188e6aa862315f10b1e22f84b3058e09ea5cec2c511e120f60678396880720f42018fde95732ae463984ad18fd2ae625384af1911217e2d785fd192d2006074818f013613fa3b3c15f100108461088ab8878f38e45d18b9c812b025400141d38ada1b2a01fccf91a0615c4677400b90be046c18b400788ae00fc1fc83a303a61d9c1e340058016001c0024a6f8dba0e4a536c6950679141e284850723990c5603f831494d729ac285850723c129ae8f1850923dd29a617e833c94cf134c66b40f9a172432430690c0807700ec07c43b7876e1d7241ad3d5053d185641a8615203e115c87546f38de60cb2177c0ef073a0bba532cc6b019e2d12307c2151b9a183a531c6b1255e3c6c53392a914ca2f0c5318a6114d229ac9498a6d095e30fc1c38a6e94d31ac49548a651786298c35f8a610d4e0f6453485fd17760f0c2d7878d192f18cc31c863d0b86108412085d2987f0f0c5344bc38d62151a5ddca630a9a29845528a6482af055c24b8272976b37c46e385751c05172e2208524888b09dc14f411f892e1112006c5cb023e003249cc08912710d9e1b3810e975b2ff462383d918592bee2d7821515f52e8e5d8857917212e5e70a8df2971315cc2b88d3e8f9b0ca43e64b798652434a5b6c2131cb92d6694f92bd0721)))) (q (q (ReplayFast.packedGroup 6 0x362a5c4c25704a2091c89140079efa3e247938f751f023dec2e680068c7f3df47c083f91ef50b06160871706361a5431f834d0aad24ee49d8f968fcf499c2d08e0c8deb411c70a463f8582175e190818b0e2d127637a87e71712354a160c6030d5a1afc24e855705820e7c0f485a50c7e086470c85d70bbe0b34711817d027a4e2c755463f8d5a18fc644869905fe0c642424e198c061ab424e82c10d7e155c2d28e191c470c7470fc6950d95386610c86ad073e382c35f85570b4a0c640be813d067e00ac36586c70d22385641e88449c174b742ed8223257a3aac04842c18c061ab435f849d0aae382c16085a519061f6c3654e0d907a408a705c6ad0d7e155c1ce85a50d96376635686910d2a00d4550844714d2391c6ad46d98c5628a224ec6030d5a1afc0f386d91bb2062c0c2831d257a1a6c34a86991c8e068424e8a469a9335446a48a7a893b0b04077849d0fda034224ec49d0c3a0744430861f18a5291e4af86ad0be6111c523846d03a537661ce86d892773e441fc8f928db3180c35686bf073e062c94f831d257a1a6c34a869906ca4b7441e9023065e111c70686d8902f095c1238e0b22d91b660a4824301b7036c7dc860d1f41184e1e686cb08ce0a7a242d2dd001e0f3c00c883d01ea211223cc5a90b4a1b2c0c4803480b7016c0d8c247016f02dc2088405230902de40b919080b7053c02d8485062a385405b81b101b20d643a686130db211e423e8fe083633764192832907f2432a05bc93b1ebe3dc47e08f47036202da70acf2f1e6a0fe479843159e523e5c06c83149c1b095c12387e9a2ba1fa48b54e0b8822459a18acf531ed23e4c18a8f9a9c133824724414982923e52704c6bd0d120d343614ded9f3e0ae47c744b5896a23e2201c3f30b46067e0cf84029bcb3e947eb860d1f99377e0b78dcd1d25376674983271f75373620883ff21c5370616c839e80a7014c02a83209b7b1b0c6dbc6bd0d1e367e0c5831c9b171c5c0c68320907f062c190447987f211e4749883f1fa5362647d839e903f073c40f4d8388520fdc1fc84248e7b1cf4990813906410e0e27983c9070535fe9a793b306411d6e57c875b03d920e67238581063620e41904d6fa4de0fd20fdc6dd05fe4a7c2dc8d6e83a307ec0e8463f8b420bf431f44378b420bf4358838d086e13e26bec4a9095e303a2dcc6990b6e16e230dc61b0f0d35ee089929e83a3370c6fd857903a1352663f8d63180a0d846a441fb9cb207ec0e84cad907a1622550c31b063a01449244a7795f24aa40f38a771a7634b42998d4e94ef29dc55085351b8129de53b8d9e891b12bc65641a183423214067848d108217ca6bad26f190935c61c0821f0b4135be276869c9a4334841904d5587ca1af2543c5db1d91299e25e8e951bc513661bd8a86876b0ed426c48018c4a34420c9d29710f2044c0c940b1852a02c415144d98ac2200426c45519d0a299a26cc551123e064426c81669a8f12d41b7438387060c72657c2a1195e0a8a237c34110ce11ba6a0c21504262ab23cdc9a70c562672145c79b05162802636c4af1ae922b63fe88ad1475315e085831c973b187c62b43838d360e0a0d2c6dd03490cce347833291931a8c46448d3897a491a177c2bf05dd128e07884a286cb0d945ce43318662234a3c0c18b038613c409f447788ee1e02048c2fd18d9020e0418090816f03ec05b4d39a5fa406a699c137063a1a5401e4d2180a61f42659cf631e22058a658c62518a932763598699193a2172654c6990d1e1a6c1dc8c830be5279e1e183c113cd2c6e1e18c088b7316e458d4a6f818e29ba64ec3eb0be5326e264846c87070c041e5838310b9299e5338cd483270eec0c94c938ee2387a4aec1631ec6136448f49159966245249acc9b0ae2324a28dc93510d10d9e28d895c828b0d9c0a2831c992f0c6c190813310b9122642e80670639075624481d499130c6c18e8a8587c22a12452c30111491d7e49a829c8bdb1d7c65b419f833e17b47e5840f1fb12e5e0818e4296f3217458dc3cb063929ae17c800a9483206c1cf496b9d5604f24aac6990e3d250e08d8b90926b36f414f43a59c4a0642136c935074a09b44eb49418fbe0e7a25dc4c10976034249ec02d0032087a49ccfa7067105ee0bd822a922b2e5c6ea420d841a12c2489c2fd0b423dfc19d463f9efe13e227fc63f0fe50cce34d83330a5d13e619f82fd02c2040418e43cb8272244a091c567079613e427b83c902450f2e2b384d7101e048c1e584fe8fc30c143f0836a91cb0a74472829e9227049c01749118af2134c19d833f06e6051c737490d84620bb233fc1990ae619fa484c84d1d9523f61b98e5e862f133c08d831709c9225e17e92bd0a5a0c6a3eec4db112d0ba6081813c834b0bfc174838f034a1f721b0c37b1e1a15cc0cc836091f74b7c0f648f5980623ae30f8bfe8fcb18ac5fa46f58fce15cc2bc8d34832715ac0c94653879a0ee22aec6510ca603421bac37517be0dd42ae8c6286eb1bd41ba87e5180d239e278831c91cb013411048e386aa26f246ec35706a22602468c35713011e761a88b6885cf0b9c3ce48c58c5a25aa26ac4d5112d22e609892bc83e3030c0f8461582de05b47a641eb818a07aa2f8c0410955115e30a816f003b00742f8844f08ae3cca45ac355069e2ca20e4d2cf039122c6178829a915b) (q (ReplayFast.packedGroup 6 0xf4c07b822502f20b34763884311f2125c38c8461052e036c22b8d170a6e346207bd2330ead035e06980010096155c30085a50b520e7c21b80d700e9036e40389dc81af202c76c822481a70004025809985c601d4041c3e90d7d01d62ab85a51c3e3222000c001023a000463e405b8ff609b2019c45b098900066c58000800b3e648c58411234500062eb80330816012c300803303ce001453b805b073e01d4007801907e6013495e8e5d063a0cc45dd8695253e051482b927b03c6026405b8cad107a523c07a8083000102661cf814502d20c3c33780f9000232b404c8083848e090c7aa8fa11f5a3ee47968fb51ed617340414099813200046568e6b01ad0266883910507fe3da203ac05103160ab42304033800a29dc0258601054e00ca02dc04b0c020e6418782e30ce219d44af87df05be0f840fb8075253e0c74007930b0d1e2eec00c86bf07e6016a03ac04b05c6079c00286010226014410f81a1005a0fcc04c8d3b00ea34b204cc675031605e2008c46d16090016025860101ee14c495c86bf1cba1a24347831d00a200141cf81e302fa004410f81a111fe4b9c012802d07e6034c06d866f0f4e03d424b8099048611b41238f55003a0ca45fa409988da02648b6916722d2429c8b5844f0a12346206dc1490512090c12380da82930524144c0f90cf5026612b8f911e523e6c7cb8f931ea63e2c144809881f303e436541498292095c3f440d38a6205e433786cb01f20b04121853101a6204c6f240f988b636d2008c39f06e614c435f868f063a05f40f181130d124ae430081e70ff614b407c80cf15b612d415b82250faa004430f82af1ab21c846a642af829e090c298901d0a0e0ca4617414f829e3e5c2008f92829f102420d9190800b14c435f868f063a014495c8e5d0c0205a417186710cea257c1ce821f034223fc0be8e331482096c01692d907e605e447582af0a6205e423a8467017212540a78861000a37b418a4005800a0c9c7f1908908d642ac85680d505722122002d15f23060acc00244679f6e0c9c235860d214903de025860101ee4ae435f8e5d0d1e0c740288033043e06840be802d07e6119c230c4611f32095c8b744799c623e62233c675073a05e447583b987720ca419290ce87731cec8be40338d7e1a3c18e868b0d1a4ae472e842d0c02079c0b4828505c61fec4eb852d03c603e40678adb096a0a5c15b82250faa0ee41e6844d08c23e6481c84030065118612182471f65100e7cc9193080a468a15bc68b0d1a12ec3be865281f31fec171877b01ea0a7c3af874f044903de025860103ce05a41cc830f0d720a9c1f08a471cba062c94f800f05022eec00c804d07e60adc1cf8185035632b41cb883d291e0b3407c849d01ee035e8349171221a40ec06b916281f30b0407bc2430f4603e419483590e9a4cac2f5892f01ed0b060a4825722ce0ffc8b442b780961804153818b001e00641f9804d17764a7c14086b9148e39741f08399061e19c433a930b00b706140d5805b08150abe1948325048e3d5a002d033215245e406a800480b705a405b82af074e016a157c2af056e0ad48db42a780960b8c3fd82170432275c0f1818b10d60c7434d86950d320d94365851b0c260a7c2328461044a1f541dc404b809636f4712804a816f02dc49d40759ac21cdc6a7404b8096490c361404b854e0c6c34786bd0c06012c153807506421f4400c831b0d1e1af434c85a10aae0b041cf81e91072100a025c075054e0c843e8804b24ce229478742c1854e01d419087d100320c6c34786990d2a1a6c93385a10fce1bd2153c075054e0b04219c6bd07d31a3c64442c180ea0a9c35c82c11cba155c64486030d320c0410f801907d20e7c0f4840385da06a4067884487d30bfc34c86950d36383437a42c1a57a0e042f3821e854f0b0464f821900ea155c15386bd25221a2434783e5063a0f3409e802b08050a9e03a8603054e155c1cf85a512be1b2c23c8dd9092e02aa153c0750aae0a9c363834c854f01d42ab85a5054e388a1d6ca270c5627ba153c0750aae169435c8603054e397410c813d0056383441e88450d221b2a1d0c9ab08ae3052153ce2905fa13e419e85df073a382a03ac075107d068673883d280eb36dc2f0805302d20b041cc830f054e180c1e683d30d5a16dc2aa844d005a00ac1d083ad0756087c142881703560fa434a82fd0d9639740d084671ab640bc309800105b64c2c3b88659030a11d4219877900ea1b7c37c835910c2074454885590dfe123424e46ffa05a1c0c73643e987a60eac2aa86ad0f520fa41d386ff152210ba2f0cdb70582327c2f08b1e948f4af417e8f7f03020cfa2f0c5e1102f062c94f45e18bc21a546cf447388e638ea2f0c6031ca6397416085550d5a086410b85311cce0f5c22385d90bba178418e869b0342291c1cf8365028a32b400088171cda123462e8dcf1c0e37fc6d781d10d4a1f4a736cfed1ee239ae2ac8a90948f155452345e1863204842f04e678d5a062c18e8699060617cc706839f05b6196465492649cbb391c96e839e9ca7062c95e4e4ba43e0f32720c02b003204f2718d18b07fe464a715c0c303d938a665982fd154109f6149827c89f30bf435a84f89b7b1b8419045e18bc200dc9328604858338541608e091c2a0b046de4e1984ba091c8cb8405234d38566bf8d8b9c4a) (ReplayFast.packedGroup 6 0x10e4642404b80960abc20784111fe50abe7f58417242507ee2b4856b0799068e3db83d0833b278c4e984ad13b505ae878841121c1003e7de83f91f8100060008af9001e03a439e401d8566288425489e8801f0074007800106421b142ca8716803b003c00085ef003a13d4277812f9d1e0c7200ec001001e17bc00e86bd033a1b0a00ec00115f2003c362812f0f6e1c1c07b85ef003a07ec49e82af02d604e447f81a324de110a157c6c50f6e17bc35c84eb09e24a7c18e86991df20b1c13d8e21088507ee17189d71c561c4c07181b1888a0e5a097c12f001e000436286bd055e1b0a097c00f0d8a0004097860309024902097c00115f204bc659800f0d8a1c1c301904d0d9616d4356924103f6397427890750bba06c20fbc29f01c61d7a0d8c585098606c424e8d4910ae23ec24e858503ee21842568bfc8363161405680b703620ca40a489b303a235f40fe412f801e000400ed2bd257213c42f7400f800200742b0800f1c3e0c6a082c839208e0e7a007c10506ca000400e82c1025e0154739800f25ce299a160c365003a041400085611d9e4b9c160839f05b21c1a056ce931b9a02b2160c93d11a611243ed8706856f0adc8d242818dba0f3a100d2d51281007600e831b0d2a00043db8105160902b64318f5a803b0d94949865f020a000457c82010d7e4ae434686890d1e249449e87b7063a0fcc09c83d1015a23fc27b925d089203dc0bc849d0039080600082c106ca4a4c082893d07e60d9408283e10706000409786b90742161424e842f040224f421787b708924a4c32f8af9043e35c409c804d124a4a7c7678281003b00744218712803b0e8c7cd801d1fba3fe42e68d1e8747091c8ca918d234a46748d991630746037423b43a1825e1ae46c183a10403005c10084ed001d0e8649e812f1b061edc2249293043e35c40098925062a19c42c2849f10350e0e949800115f219d41cf8e2b24de00243a092d527161eda1b2c105163d0cc605f80c705d90c5605b824303623eb476083f91f5504be02a84f3001d0416000812f020a153c38b4105800204bc082420b836218fa082c31b06021a3c34a869b24ce2be47878105053a38ac105410586361a5457c82e1020a1b2a097c001025e1c1c34492ca825f04bc0008af9062a03c617181ed01e2210c33d4315825e180c361800105834b5c35e82af8d96067634788e6825f0004097819d0432085c0458b790756203c2a786f6833b04bc00082170432022c5bc83ab055e0b8c4af819c855f000410b821901162de41d5880f15f20abc3a5926f1c75067616d82170432022c4078447033a4af418e88850b0232a4224419d85c20b6c10b808b0b72111c1e58c83033a130c16092430bd214a435a8e468583108c27886cb08a20fdc2148e4d07f21274217419d8ace38d2097c12f033a0b02159c4a7095e27c20cec21700020acc383839f0d2a4c7418e8085033a0f241e542c1825e085c00082c10ac21c1c1cf880b0d264c740718ed70dee1d7c2d48468858304bc159c21724820abe0008af90d5a0e7c715926f037a0a7c98e81fb1dad05ae76684fa825f000435686bf025e13cc2778e22825f257c00082e305c22be435686bf0a9e0abc23682db042e1614159823319661f6c36581fb0eb613c424c839d0582115c0fe81f7025e05ac43083a10c6a305a097c1d1025e12bc6b542c180022be465985851366215c160886113350b060008af9056e11b44308247003a267215bcf9b08224632159c6ad0d7e4af427886cb263a00d2157c4c30992159c23880c907050a9e94f839685233e4c1fd8f9085130f8c44880e483ef2fd46928c731d46349468d85791a3103e62638491112203242f84099888e1f5422f408381063e5c20a91888107106c2068f908003000407c8d7e80eb168c361400181f20004041809900ea1684362831b24ce0e7c34c828880eb03e404c808305c601d438b409981f2020c00086c503ee4af494f831d0d3202641cf828981ee3be41cb409981f2026404141f781f2020c00086c50bce014409e8023051203dc33d86491b660e140f4855703ed0a261718a84834712cc2de821e83173fdc12391b081f3000404185d703ce17bc0f181a303161afc345881d070a149422f908d01f1068e2f792bd063a4a7c82b8699070a117c29280f980661ed433d40838106068c00080f90e2d09b66ad832f0b020e7a0d1c0830bad040e11f8f9a8107020c0d181030001068e0d1808318fa4a7a081c2ff253e014409e810304f20dba0fbc53b08c1068e04180010d8a180c2da86ad253e1afc028818b12d505267e9887d1fb9047658d8c108107020c08e41458a4a12c40458040823b000436186bd0d1e0c740c580f88107490c04180010c0603e42da839f03c6062c95e831d107a12143bd82190ebe068c259843d10b9020e00087b50c061ab435f808301f30a442ab408381de020c0c5924281074af418e8e470d32020c0d484ab2096180a041c2190fb21494301808b0ca221ca025d20123f210747e8400181061c5c025800100e9035e06b88f71f06091489e40d7a2de31ac89640d39f06455c20291508097020c025886913ae0d9418d408380024ecc04180d3000210ca069c08300b6012a041c0d70002020c025821901ae034c000860125721afc714839f25aa1a2434786cb063a04f4015810307e6))) (q (ReplayFast.packedGroup 6 0x7163ea902b0ced070617981c5005a07021d5c9d5078a27720d0c3db075606821edd1d71f7610248ed4083810618944b943d18a9e1bbc37b43cf82c603fa1d5c41507f63ef21c0c52307860aba1b1c36306f60de4632436397960ddc5f0435f9ad211c2181c0cf07290c0606180c50cb507062dd81c085db1c24249837b179e31a215bc2b70c5618b457e42e1981218ac61042bb9f92477420891ec856f2c2c3178d64855f1c74153c7f506ee0de45e642898c5a28d209ecb9702790a06491827b8c4e1b62136c62b0c4a305a130d1eb1f8610148f0421f800207ba0e2c3f10c2e0bcc067820c838718ac4f441c19d6a117a0d0cfc307fe478209bc5df0a49043e7448de081c7038c31486270c4a2c02071cb210c5618b458340ab92f2020e314862d14510006000869501061b8418e4001800207646bf8082814346b412191d0808b473c12191a68003020c712808300020c8418d80450d1e1a64954857d12d5020e05081e10106028495e80e3026e02ac171839d021d02ae04185a10002028407188e9257a04dc09283810c0606841428217053202ac932930d1da502ae16883eb03820eac05541c1884a1a4428083f71e020034157842883431b14176893d291e1f6a07ac60311d1038e04180a100da4af2041c0a103c2000405080830d2a1c3c18e88550636222407180f11cba03d430182e3026f07046e040f58d221a2434983eb1a8a4cb420340e38002028404186950e1e0c7409b813306361b2434486c50d26068449e81c101c633441e840838142020c07a86cb05c6275c0e181c5053e0b1415340f581ea1b7414387f0832f022c042881108ae238207ac0a1000215fc0419223079a215435780f1005a00ac00c84db0c06226c1f5826d1e02125c0ee80f510e60e7a078cc97042e08642444083810603c41cf82810142065c0ee883d01ea488c49b4197a53e39540e185ee81e3028407882ff0d321a3c34d8083050202841cf81dd1a7220f407a81538a4a2c7a041c0a1010603c6036831c8107000442a808301420bfc34d82df0d1e09ec34c8671244614945824083850203c472380a10002065c18e81250266087c10186f110aa144c30181530105074e4d681b18c4a269a0cbc0f10d361a3c34c82ff06020c6410f840b177601340cb846d113d065e34786bd01e2391c347869905fe065c49e87b511e61dca0cbc0a10d7a180c6ad815383ba06a2078c0a100da0c82050c001116e000405086890d2a0c7407892a90afa1af42f38aa107b60cfc76485df073a088a087c6891225041636486c5006a40fc23940f180024aa40508695063a0c6c02886c7000236243ed857d24de2c5409e40e3806a109c22c82d88143000495486af0afa1af405092bd07020bf42f3896b15423c1c543833e8143000495481d301421b2c949810505c6275c38c8e2b01c606c4078410580021b2c2be92a9020a0004357857d25523224181869b2526043c38c841f08261d9a087c00125520fa2082c05303423482050c00101421abc3f740a180021abc35e857d0de24aa40e9843901420c7418d858f0bce086421983c9086e0f3c2db925f1aea10640cb40a183a6000421c86af0de24aa434d82f50d320bfc180810f020a10f410c805301423c3c15082a304c20aec170828908da108c6458d5b07ae147428b88fb02a506ce62086251875054e190811300021abc35e85f50de214c42be92a902a606cc5198467174617b41b182b7069e26ea15bc46b08ea12bc1e191d883670adc6a4847714e606cc63c857318ed06ce1af87550c9e06cc3128d42856f11dc1fc8455056e116c2b984af19410ade15b84810ab612bc1a78a16890341c43e68ba30d4a12041a78a0e89034a5c26881990f1a1e1c3038959152618e42e08ef6856f0adc2b98c1d069e27da23bc8031f890ade60f8d97150206645d1415382a60adc1b1c9e51a62354c6408d4b151629f215bc2b718f231dc1b18c74856f0dec838899b149e2fdc5458bfa82a7054c15b87cd08aa0fe20a9ca3308ea0f0c0a986250bd911d63128db088d7288c54b8da30e4e376a233cbdd14be310c4d7872718510ade15b845506f6116c2578ca10ab6323222dc34f1369115622a8bcd17a6156c5e84455a0e212bc52e8c41184e1c9c4d6444f8c4a311215bc23f056e1b348d4443d80024aa4357869b020a1a6421c857d12d610f401383d3086510f617f83030d361abc954885d193a0fac21e926f2046324c16d839e887b0c8421e87d91b1110e62be92a919120bfca448d88886f1f1c1e54433810a022c05f80c91935107e260841981c611b2209d32d244e19ea205c2ed16890fe61fc8251048e44aa0e9c0010afa074a203cdf90a5d0fe67c0823f1f2d0fa6171828124de206a041c6b3113617ca002c08300090f8e3158c1887a3389c0158448857b0af442042ed819e031417643cf8d6604f425c896b02021764297436580aa0682025c3650096107c20984191f9d073e75f81cf080e207a007c3cf001e0ffc20891de879f47647dd840523ad05ae0b58f6487971b142da83c989ba1f7401743a391de41e41ff907c8743224c7a3438388aa231c83b436580960d9420a840d1fdd0d967ea841b23f90b1e35e8689051d000600081e1000207641638d330aad0b1e35f86890d1e0c740368000858343b43cb8f6085670f0c1c342af8986) (q (ReplayFast.packedGroup 6 0x4cc03388ff055a080c19d833f0a3a147c36386c525920e6c1be842526021734133427187b60d5c138861f0c5a41344bb43db80062bc482683da88d7000c1f883570105115e001862d087f10fc1ab835112c910fe4b48aac87d30fa41ab835113150fa65a98355138d0d7e46e82b791c62d22071c20f0b42000c6a0835701c508362f3802180423b245708eca8043008419e403386be130a001c6b100064aa42a38001043a00cc10682b70c5a0fa47508476856f1614316862b056e120474f9223079a2bdc1e1914c841b00cc0008215041a3a8426a42b7961a3a8415b42118d421a8c6c7415394ea34d45b38c79096634a2052c3c3154a13a44a18a8c80674ae40018001043a1ac42a392a903c606140c781532526124c108834307560e241c6839d006603440d48235002e00b41e980a5160a12ec56e846c842308445b68213042a101e55e8aaf1566178455a43aba5262904067817a806717bc1c2845f080e00cc25b867b066a0ce20a9d2b90006063c000821d11d2180c1d58389073a06a42ef85db096e054a1f6c21509e50eae95c818503c60ce4486839e80070004001433784222db4109824d04a2085455b85731f6905d60ba816d1ea1065e3588029046a2132001c003032e000c30f862d12ed05ee358817b0671083610a8dd0803b0f341d5801c832f0d5426e4177a27e095c7c2400da0b6095c79d4003843a23a43628177001a4a4c0018ea1007a17bc1e681c105be19c4018908b1036015e106843f2572077c3c0833500ae065a0e0c39f03ba0e342f9419790662c920a8d13704ae3dea001d489257224fc10e81a9257223a449f83370afa04fc280800d25261b140bb81c1043a1f8c0cb8017005200b405283d3028a19bc001813f02a20e8e12682511e7d000e2548002866f003436283368743200c7c24337a572155c949821d0d6238ac49f81cb073a1b2c120c4eb035208be962819683971ac400482350be100260148307001106a60e5822e801b4ae447486b1001a03d42da833704820e8419a81dd067206a4a0243a18b6a0e7c0ee838d0aba0fb4068424191d203d42f286c502ee177c3588240866f4ae4362800d007a155a117cb8911aa3dd20e5c24d047e09447c640e384260e8a006d48901ea16d436292b90d62038c0068307045e11aa006c0e325721b1407a85b502ee23a41cf84cb0742413c32885dd066e19142c3847a8007000c82c905f20c641740e5800c866f145419b43a1874223a21d1c21512c90546485825102a1038e95c8557209a038a1d0c5b5026d065e715823481f3004c01383d30046050405f80c7019222dc40a80f91106201207cc0bf00264c8406380230112225407c83a1032d007600e914a86130c2478443a187460e820e4c5572571007e00f85bf02c101de24e89b31bbe115c0a88b0900ee2bfa027cfe7009e1d4c0e44491853e0a8c0ff84908be703441c28adb041917c67548e3e8013002419e45ed8d621a5c34d8908862313443058879062217a63c686330b8517861e1857e8bb33d3c2ebc85b1d610d4e4e98353197116561e185350b291706182838920a916f669e8b6f1ac6044453d45bb895e12aa27fc4ff08fd16e63c485b78f5e2b122cac4cf123915fe29f86a107b215d481b44a7894e0e1a2adc53f099e15d495f44f585f213d229bcc81096629f2297ce0502023b2a0a5c7bb0f12138c274868102950cbe44e83928323026c0c842238d2a488a083c6b505fa024455081071c0a0cf411885df0bca176c19786c704463adc178452d81a221cc78f437f8d6e0bf418d8217257a3904550837f0a534b5419f446f824a11ba28dc2fd0d6a2a840488e05020e176c712842d0d39145e1c487e08a27210c05181ec87830f0c1e08ccc80e3157403842b985721902283c80907b913e60168ca2861b0c341b544f784ee0da227ac5af157d13ce312862d15810e2e13b826502ae027c1c544efa53e423417f8d4689bb187c3b444db8c5a2ad2162c2c5080d0676312819c89af18ac5bb44c7892e131a1d5c9e707551356316862b1561131e5db862716e9131600b924e89832cac25ac62b166912ce17c8316891f4c3424740c189ae03020eac2b903a912ae35187468953242c316882a893f00940428cae893318ac5bd44978c5627fa24ac62b0c4a361a144c38913ad09c6525828912d909be274887904de09c44ab44938d2e1a444aa4283936e23c414180290e5904d62b48015026a072213fce2b04fd12461c48ed6891b0bb41ba83d906cd07960f283848913059c0c8409b81d2026a242c2bf05e1120603b8b10821b1b1408643b79d36034205ac12505fa085c03380b5076e3a9223bcb190c3e2c5a0e7c1cf0cde05e223ac33f03024af2239c3bf206d11c60d68fb108d911ae28f833e88cf022404280bf018e22c2232c95b1535116e4328f93047a3eb2096c5b520e900be090812d005d11562b881b4887b189c3128cce85bb030c16e82c50ebe0a7c232867a887308dc4928c6e886f1894613443387b21daa214c9a30696271209cc13909a9109e2a792b8883312a463644138d461a846e2419d9be218ac6bb401d803a0672205c93906d5101e1c2852487f32a744828dc6815718b456a4083810602aa1f8c3f10c5218b468443f195e6189457643e98c5618b457f43db8c5618b45724369872a0da21e2c0cf0475) (ReplayFast.packedGroup 6 0x2e1c5c085d70b250726954819d050615d413a86b10d7e14c4949821506a233741ec81c90d8e0c1424d83a719ae187c8a9891119be4b5413241c98b5e1ac435f853118ce0be42a8876281771ac400586bd0bea1afc298803d2552000c949809f05120b8c4eb81d906e60e340f1818501a2124c74d81c9017608445b8872b16c5084610a82110a6e34fa108c72b0c4502ee26e83c313ae0dcc10a814b0f5e165c25082250c6202ec30f8cb514d62a9a05dc3c302961fcc05d86d10c3e372a0e4c211039234c2108c2111cbe15d430f8d90839336546d68b8d191e16bc17c810d957e366a005c03d2552027c005810d0c4a087a086c10d0572189419183db05b60722191ccef06a22e6216dc5b915490ae622b8a42856f2d8c1a88cbc8567488c38d410d8c4a0432141cb8d06a2338a13acb6106a232ea0cecb7f06a23352005c0f50b8a027c01e86b1257214c42e0800b04de18946e18baf194e187c10a82f91bee0c5c362819d24462a52137c6251b41002e35892b90b8214c447485f502d20c8c137862500162f146e98cb7042a187c17c8e07092a0c5c7508aa880170e640058b9916de0d641e1861f056619a43a684ff094a1fe436b82b927b9002e10a82751a7a32541e182f90c3e002c6e78a8f0c563a846b642758c3e18ac05d8d231abe31fc75082f9062e29ea05dc5750786052c05d426f8d624ae42e085310c4a364c6d88c8d0c3e18ac6d78d671d42366454484d30332121a10fcd0306a22eba100cb8306a233620e4cbc506a23452086cb8b06a2338204fcbc3007b043404f80030b42085c10c82fd007a0f2c00081c9143e0d5c680403d821a072404f80031afe4af42d0803d0d62155c29d86c1085a146c22580b50339043601e809f00064af42d08217000207241008219041e044c17e86b1004212e41bf88e9024a1afc2fa810d0a62287c1ab8283198108064fc835719b10726001803d013e4af42d0821700020864107811305fa1ac40e484b9043e23a430086bf0bea0dfc2988125021a09bc13a835704020a0e30f83c3111a343213ac2750c3e28c213acd7f04e9080630f820084eb187c50a83ad0ae6488c23784a3085d09be4c8835714b5087e001809f007a072407a85a1042e086417e83cb00020826312861f145e0d5c6884201998e0d5c4f041c3941626e42598960813f00f4358821f0d7e155c04f81c30506027c10f86b10d7a1804001803d0d7e155c1f481c304ce0a0429883c304020d5c3158b4b0c3e1da4362820924462d4459f826f060a09943c38373243a1b4c23a42098d8a488c5a88a8b1471080604f821f0d6200f435f855707d2070c140853108ea0f0c1008ead193209bc4a38988840325f430f862b0ed2260c3629223131219fc4a841c38d621af430086bf0a620d541a889bd0cda272c1e18afb0f7e195443c89c4813f000c01e86b1043e1afc35e86010bea14c417189d70e6224fc04f83cd0412070c5c18b6713160f0c037820083870d540e14209879a0adc40689d706e60b8c16d83c3040201bc23d899484033eac126824302a208047c8409f871a0b8c25d8225013e144c248409f897608943258385037a027c3318edb04ea082402a841e88f7263c3508e5f0ae6262216dcb8d170e1a8472f857317010ade4eb8373042a0d5415b89e513be1a8472f857313b10ade4eb8373056e0f0c0a587af0fe6165c5ec84a1044a18c416d89bb13e620bc30f89631d4228c216dc6eb0da2284a15bc9fd14061a8472f857313ed087e10f8918850723445a44281969a0d5c4c2421f807a087c31282da843f4ae42988731043e1cc43128b8b13262d1c30f8769092e3a845d28a8b1491087e1aa82150c4a28044f189b9078620bc499828b1d420a0201ec03d1e46087a133c26706ae263a01ec0030d620a0c2be86bf0d7a180401e86c7060a202c275871f1f4e0e3c00f403d807a11d41f486b10d7a18042fa86bf0a6215f423d82b70903261c1ab8b4e856f1a8c240835704ce0adc5a885af07b23ac455f879905ea18f43c78910890325fc4c0898f12fa262433593df1d6111ee1f4835506a226f44e189cb136216bc17c8abf138900f635886bd0c021afc298857d0a2e24fc01e847b09022ec223dc58508f60f1c315842f0f6e2df223dc35513ca28b450689bb09ea286201ec57d0b0a11ec2408b6713162eac5c883c700de0f642178fdd007a35ba240c355143a26d44ed8a07136620c4507447b8afa16144eb837308ee0d544d98e5f085e18ac35087b713d911de71b8e5f0d421a8c5ca44759d4e26541ab8b5c85b728841aa8bae850706e41aa88bb209a125a0dcc281209a24ca032c5ef01461b2c03281b905b64c74141426793960d545ab4067842a2af2001c06700061ac413386be88d70f64218caa5080f217c3c6426785fa1ac433984748007000c133806704e24a4c954840715d60d4473a4407880e10c41a884de880f11ac1a8862d080e2b0a235c62d15ce2bbc57a85e115d1115e1a889f487b72dbc1a88cc884e30fc41a884f284cf2f0c033420d85fa038c106831f07c2058676592d502c20cf2071c2fd0b424af40998125055a3b2a033c00301c6115c23588e90c0217d4138806706ae231435886bf0a6218b44b78975078616bc2e187bf0caa21e44b840678d621afc2ab88e90c020bf464482fd0d62168495e893d2766))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4276822a80ef4ae41cf82df03950036358800d0a8e4aa407a92b9030a24fc03b838d066a050407281a880ef1ac453683aa801b000c03b882b027e4ae4a44893f001901de0a292b90a9204441c687310d62522449f926f033606f40a1876107ea054413f801f035204e4764822f0eee3b4403b4151848217ba0a2c1110f6e050e95c9489127e0502003c23f048e001a0a0c507068502a62b484fd015217b400b8ec8827708fc05b413982ee09441268fb4822352241cf41038826397a07cc3a11006040a072c0e50469022654f80891771039609d822a801b0e8c00640bb97520d5450d408b8d62147c19e4089823636aa043c915078e26cc54f8115153e32ac6f98de10dda3722042c24323a5019e0938138804b1ad4297401d86ee15cc3d581990ccd004617c86a30332134c36789050c621e843d286fd0daa16b410d400b860a145c3a883890d6a1f8c20540038d62000c0128013018e002c00882fd01764a4c35f8235067e060478e831e8023000c06380bf002600941348011003a4a4c91d8235035209ac774401d8022000c134846704e1004600e800304d2031c05f808b010a009c011801301120094474923b07a6019c3fd9293046a06a43388675028a0042033c003051a000c045801d0026002c05f88e90c0648ec1348023066207640d481430bbe03941f6800d0c3e212a00ecbc30017000c06380230d62002c17e86dd0002007445b878307260cf200ec0011c5d002e00180bf00264c840638027004600943588269001622dc3c186bf0d7a153c1e98087003a0d7c1e183f700ce180411a817b091e06a2033c269017e004c99080c708ce0bc421f888b02a10076001800b0d621afc2a78087003a1fec033401d8006002c35886bf0a9e22dc064802707de03e43f6400b800602fc0f980030026002c13480bf2642031c0458085004e022401288e907a600743fd9293046a06a433886750962004200ec00311d2180c3988269003a1f1c24f401d8006022c0058013004e04441e98085017e0324264846d11d2180c95c8023028209a49908331104206a42ed85e50b0e0cdc199801d001a147c0ba4111a572002c2ab408790320d54438400b8afa000c088800b017e004c99080c9018e022c01280870d6220542c18701033a1af43008235092605ec3228e110725067613480c7017e022c042808908ce2534178843f111620b416a8ef30ab244fa088c00304d202fc0099321018e0094474857d01761fec30082350be20cd40d440bb800623a4143860280071ac400186bd0d7e153c45b8f1b0222180401080bb033a0d7c0f0893f0b4a1b2c09f88ad05a506760ce85310786187c271878d0f0e18cc3c981c3001611d40e484811d62099a0e4c35506a22bec4e541c383c224fc2d286cb0bde04fc44082d280cf3c6c45b86b10d7e153c35e8601004217d4298819d00ce07241e181c316c90726271878d0c6618b41d48afb1625019e03384df03870d544624153842a084c55740678786138c3c687870c661e4c31680670b8616bc4ba83551579019e5b6821500ce3ac455a40bb8d62000c78d88b70d7e153c35e81110c0200840a980bb0e62070c17181e103d224fc2cf85a50d964c142968adb0e01070e73d83550c5a25ba010c2fd041a4af401082170b41044635880030d7a3c6c301811100024af401e88830411044600186b10d7e153c29888b71e360444312894d0e6207840ce828b09ca1e1c94781c303922e920e1c355042a070a0e4cb99178a2d1c3748a48833b13442678b8f06aa2812088c0030d621afc2a78f1b0c4a04420a9c28106aa0d444e0411194020d545c540bb93ee0d545c0403d8d621afc000854f0d7a3c6c08340098e624ae435886cb014601946e08221073a0022005c00b06aa0d444e2400b96a20d5c4c440038d6200f400592bd0b42027c00186bf257a168404f88b90d6215340c08a6906e602ec3128dfa817709bc3128dc31aa2074455286a30dce1e1a04fc6b125261afc0c0809e80071ac435f8003001600f42d08897257a044c45c86b10a6215340c0818d14d2027c1b980bb0c4a36c474584e50f121ebc0e885928177153429888b9074e189472c842f0eba133439a87291b25029604f81810c061b0204fc2fd0a5229a2005c03d00061ac404f800b25261afc954853101760294100811116ce0d446604111878604445c88bab02972a941ec86a7080d04461e1835119fe339c57d8c911549029635886bf0a624aa4949828905c6275c0ec838d03c6061406884931d3625140528b67042a054a052c3c3014a1e34319861f1bea2bec3b440bb8d62002c35f8531007a4aa40019293017606740a582b7099e04445b88b4916d6171c2db85af286a187c17a87690e5e0dcc1bb82651681044695482b70d621afc298821506a2332c0e486c7060a0acc53181110c3e0dcc1328cc68393318c30f862b05f2331c65c83170d8a07220a5c19d0176002c35886bf0a6200f495480032526052c1088b9b169e087c182861f0ed209941b98476843f2d0c1bb847684230f0c552878d0f1216dc5df83d90d4e217a0a5c3c30d621af42fa86bf0a624aa49498351029633ac67885af0d420c4467241c9a446298a0a5c3c302961ebc1a88aa50f1a18cc57d8ac51a1d067605d800b007a027c00182752552067435886bf0a624a4c14185750392) (q (ReplayFast.packedGroup 6 0x85c07883eb004a4e4c2374025879a130c6c14021801a007c6ee86c5163d0036005800705fa007c734800d06b6225c339400d8016001c17e801f1cd2002445b800d01e207ba006c003000e002400f800b05fa00340338e51004201446ee88b707c20bac156889b1c0a147c9a78d2708c214fc2a18a1a803f002c35b800705fa0094363831d0b4201440ad8009116e1fbc2be801f012200cc77a833a80671b143f192d50fbe0ab401a87ff1d79009600580070d0a002c35b800705fa000c0068113000222dc2be86bf269e349c2c78e510a6200940cb833f0676147c28e837300661b2c1bf85a1038e06fc0998041007a1c340278315252e12843c3921d00ae0d5c685808919f9015e5128a1b0da628aa01ec2b112960a7a019c00b0d6e001c17e833f0a2a065c010893d0f290096003800b001a15f43f180250d960dfc2d081c70fbe0a7a012ce5b0041002e0058ddd004a002c00686b518e10096005800705fa4af401282310d6a002401986c7072605f419e4033807a0a3c019404f99ea0d5c508403d800e00cc2d082fd00164af40128e25024a1ad40718f230006002429d85570d8210b42f2806b016a155c261817919860d5c06d4033800e002400586b5001a00cc01e81071cc900ce004842703dd00862d08006801b4af4003400b800e002c00692bd013e1682006c00700161ac495e80a50b41002e17e86b100424af409381610b4100260008007800e3c6c0038003257222dc0a880710b4a167c49f86cb0ede02c2003c009000606740048057000e000c0bd92a911d24ae42be8151028614c40069293001600cc31389eb06aa2dd2019c7310006028c2b586cb00ca02c498e803509f24ecc2b9801a801b180c4eb837301621bac26885730f5e04b43c48bb31c1e2892004c0bb00ae001c0018009120602a49498bc301ea003404180b7009e03d42578903014615ac043838707760d040eb80328013015c00488c32571002602b8569000e02ec9498bc30bde002441b400b976e0d545144009801615a40518065026a4ecc00440bb800602ec05b89030152013c29c8bc3022102ee02b800711d24ae430189d703b20dcc05d8556811b023470e40d18276082a046c149080a10448fa40578006015c04689030d624a4c5e192a90d7e013c0548531022202da046c003011a15f40ba817a811b06e40018057000e275c1c4838d06e60b8c35892932572155c298818503c6124c0688e9b092202340818dbf152637cc6ce8ca51baa066448a84cf0369040e0818dc91b562a7c6f08cab099e066422a4103922a040a0dcc057000e275c1b980bb80061ac495c85470a6202ec038872b02a106769548902810f021c5dc40898ae64a7494b40578006015c0bd808902e905ee95480ba82eb000c95492b91056050c29880b1033605465dc8355145502c65cf8355142102262be8056810f0d446854083887a0d44263407197260d545044057800601c405b80f5009e12bc05485390d62015c2e289031786054400685750d4612ac2678669070e164430e83730ff21ccc1de87af0f621eb423f87890df6198433287390a1e143441d814707fe1c5419c833d044e0bd430385b303f2097a02bc903015203d405b86030d82154c02b815080e31ac495c80870b82151c29888e90c06001c00180830bde01c42b64083810602c448a89351b922a7c04486ed1bc102c62c987af08ca22ec3c480b11ae605d2058c91b1b4d01c60f180710a59021e0038003257214c40058557016202ec2c28087037220dc95c80030bde13c42618531127e164c3e187af02f6120c55c879f07f102c63db86930b0a021c217934f276602c4442419b8dd64a6c94b41978d6e0c220c0c575028105ee20c84ad1a3905de29c85d882eb046c272415d9d1a11a20a8cd591be62a7c6e48bb91b5612bc4374083929237ba02bc0571a56243c39b40578aea12bc02b80831b4a2a644378bb2828b15d42578082800f001c0a280031e36240a0a2c00703c2001c2138f1b000620ac09f92b9127e169480c4143970a0d544fd41418d46379c0ed85ce825b1a8472f408b8cd21fe4335400d970a0d4466d4007800e0034001804f8f3a330a006c007000602dc003808b001a013c09641378a7e01da096c6b1000603d494986bf255214c4054811182220d445dc8b8500ee2eca088cd0b1a0a336c03bc57500ed03d656c8bb6816f2ea41a88cfc8117000c003808a81532e4c1a88ce88117197c1f886292575020e2c887250c6d01de45e86fb0f622b1202bc53f1505013e5e1800c803f0054015815d065e21da006c0070006240a003d2b90d62007c2e0800725264aa44748b1f001a04b40f1855c803f000c003929301060d5455d8629176d00362da84b7026d001e10e800d03b203d4398800d257224fc003848f03820504730400781ea4ae4006801f0aae23a449f80030e6202ec1cf82df0cea19c440d804f079a015c03b8b2506721a5428c851d03be03e400380b71ab215cc6a14077a57223a44658235005a0c1c22480350115015e474867105be4ae449f86c50bde422c02b404f91d219c416f81dd257224fc358800324463a8434a8035055610d4772833d040a0f7c1cd926d085e0b3c2b9835d1955007e0ee92b9127e1cc42a485690bde01dc1c6848f02821edc24781410d62152400f8493032e15a402792cf0152) (ReplayFast.packedGroup 6 0x1b8421680e508c201b402b804304960ee444785e303d6208a02cd17d048646fa02bc0e500ae1f3c1ab80bd0086039407480e10242092c094842d0356016406c8f9904ba01fc8d640d9885a09241238ff300ff15dc91981f080b303bc02c823f0492091c7c18f731fe6257c12a80d91e6d0166077834b06ae468c7cc910b2162037402c825d00fe07342f591ad269609540aa91ae81b3073403f834b06ae0ad41238ff51ec23fac23e80fb01b23c62074d17d048e3f0a05ec04304b6499c94f8051017a09e413e40bd81ca4a7c02bc6e108c1010e1c8804305fe015c387929f015f0f546a340579d220e44021929f05fe015a023c0af0015010e0748e91060622ac1ca82bf2476010c023829b1de203c41a880bc81e32ab41a38ac681d303941ca82bf08c1039e7238c6f0b01039607480e704ae0944072913c81d3490449440e781ce490411b8239002e030c91d40e79f6609347c180e5a4822492071c39125ba499a04fcd37013d037e1b382af0a460bb41ec85350861036e0d18ade81af035c0018c1e81af036c06b800119b1036e1a38b8281af000c1a58c1e817b000c1a58aaa80cf1674786405d89ee099416681a48097000c4d080cd069600044e140419db20e7a009c00911b2378c70a801280570984013c05d0081007e17f836880170bfc00f40098b56159446c8de30012389400982690016243c30f802714762d843b481e50ff9009e0138a711a5a04540f289d4804f046c45681e514f1002e0048de311b216ac71280130d8615940138b5f1a2e378c46c80091c4a004c00581e701a5004e1e68012801716ac004856511b2378c00586c3004f19c41e6892709f208740fb8921052e047c1c1400b8b560024712856511b2378c00583cd1a3a004e0258067039d002e00583c319720d140018bf480170f34225861f0016389413484f903ca185c4a7400b827e4ecc83d90791e82106c1a940098d86036c00486f10151002633885ab0d92019c06d800b089623642808009059a009c0d440098a0219c42d5806701b6002c2258565017a004c0044027804e1ac40724009a5723d6400480d68027321c3c1801500560db400981e71e360dd205ec5010ce2019c06d800b0896013c3c180291b6606a2009c00302c9002e2d585651bc603a405e807b24760a8c0f381831e36005c0098015070a1afc378868f0152002c1c88375009f013c61f40db8b56019c3388de311b20f342b2817901d202f491d82a300260e1458240678de2019a066c347069e261a064c16b01923d4c2e48f668193107420b90da8103001c74683f3205600ac0b182c080fb005c810405f91be233202ec41b0812477a01ac14f0805006600c802d0d8e1b1406480cd01b6017c02e80350fb60e4476b800109f222fa02ec37d00ba197c3628019005600b4211927310ce11441fb8d8307fa081c15282d10cea19bc03e83dd05b210d499a82ab0b9a0754913842e80bf197c36293d5046e40c42c0823307361714155803507ba2b6c165808108463af499a84350cf6114425e805f0b0e075421740db819a006406486c5005600b406d90310b0200d41ee927310ce09346c1834301ce20d415640db8032032406686c5005600b406d87db08b249cc433845107ee360c1fd80f3091613242d4842c81b70064064837d04860f72066c0b50d1224b400c80c90d8a0a9430088f50d8e0064064802d046e0df406682291aba0dec1558391000214aa066cbc9045231ea064c6c7052a48ec06280ed25be041205ac0b5019a0322069c00306aa0d1c4cd40c98002032405840cd8162000c31280cb868e2ffa064c62516d102d600180b5114102de2aa8e7f01961b0a05ac34b02e102c60648d630162354405b8d57016a29ec95480a927ba1fcc3c480cd1a46363471e8d2e819b02d453d8d571d421e2a05ac0cd016a2dba066c1af0162354405b830f019a34bc95485bc819b154c6ab86bf0d1218ac3db8d22816302c466481e7019302c4664800116de03244f140cb8d5a180a05bcd63000630141bc8cc9000202da064c0030692301205dc541033502de1a38b6e816b000466480b180060d2c602404d84ee0b8c434844511ca249c27c804d04060c2c22e81570716110a054c0a916c6000c1a38bf88153000c0008cbd06962fe2052ce910909028e0699045083610047be409f92f60d2c4bf40918a7a3a0a044c0031651021e124825d1f1d020e41482a080cb019448a8dc880f345dc1238fba80e3111c815815c80d70e4401a40678bba1f52032c915021d0026004806500ce08f422d85091ea5019e7be85091ea10196432824f048a240202bc0df1c8500260048509213603347aa404f9672032a020cfbd08023f0201ec0cf0db500ce3638391006a108c155848d08a1009e49486190cf5009629e82ec804306b403d82e50545007e1b482bf04b5003607782f08017069c70b400988b644e2003c3f507e60314293400380123c6c00580070012000c960852080170004001c009000e032406380bf004e004c001826911d24aa45e183d311da48ec1f7800b25260a1a005c7230c0606a433a80d08013001c001882706ae235c0008003000e209c1aa887a800f001c005801f001a1b1c004800107660d6c11883928013001c00685a100161adc17e831d00a2007c0018079001222dc6ee857d0d7a1afc69381070042))) (q (ReplayFast.packedGroup 6 0x1040f380d7034a27d45c2862d1566066414a81a7074a3b6a0d3c1af24a106965c580b3016906760cd819500921afc3478113063a06740d1c1130d7e0124347831d068e0d3c0838040833b0d1c51f419b80921afc3478113063a07641a38114832f0d1c5c6411b8592046a0cac0ff032a012435f868f02260c743788b9b032e04942678b7117721ef430d8e00833312240148927046e44b41288f98832f065435f868f02260c7427081e103ce19720cac0490d7e1a3c089831d032a03fc0f38114832b138402486bf0d1e044c18e86c30bea1a2c92086f1257203fc092822913ea38e406f8769032a18642e541958b0a46aa0b1cb9902a318945c9411b92520e7a07fc34700931afc3478113063a1a7c92086f1257203fc5978b3716522cd41ec804903322cb2024c6bf0d1e0c7434686f125721e1427d81071d5a3f9c02483ce81ff044c35f868d0de24ae408d878509f63f9c083804902c603fc3cd41078d7e1a343c284fb1fce1bc495c8107032a122208dc6bf0d124ae408d8197244605445284197a5720b8408dc6bf0d1e044c18e869f0d12490437892b90336046c605862b185d046e0cb86bf0d3e490495c811b189e18ac609411b823605563f280ca8237046c0ce8a57182207840aa8c44833b14d41ec84cf0b5e0f0c42f83130c11066e08d922314b2294c0c88a4f07b2066629a83c30861065e35f868f02260c74344868d25722cf462a81971852046c3158a5f244630620cbc78507c5064e91184c082a31afc3478113063a490437892b901d205440208b2d165e2cf459b81e7024a15d429985930f621bec2ad8b2882a34ae435f868f02260c74074868b0236267c0f18c210c5a2b2c44c86250c3e064c6138c25009a05441cb41938c4a18b461389d71595064659a811b14ad0096070802506e9060e62c83d9186905f61ab862517d505ee31289c882eb05d41a7835717e105d64d6834b139d05ce0b98243048e3d520b9cf5304ae429a0b8c7b5211a09f2078c0f1133d05160a28fab048e459a0a2c2430add014e17f926700a60ebc06d41238c56187c6078ea1189102ce29c8144804700a40118123016505be1148439236232b4321805e80ff01fc001834712cd01fe187816d00064a4c45b807f009604cc1a382e3135200841ec81a909f20fcc21286cb00271694009416d82da26f400080d3008105b61cc809e82d7187c065416180062a8a0aec5450a86035a0adc2ed034202a208bc001008102ee08b80ba82ab0efc2534151818e0b120a4c04908e1050e0018d3682770b3416e412d89a2228c2734087810e3f1c12391808197049c0658b68824f000c5ff80010696330a065c0030195017617f86c70d96017413184f70c9a0b72092cbb116ce049c5d586a1025a262c9548ba9024a18ac2a38b73026b1a243db4021a7660082099c925088221a2096c003069e2cca093c11f25262eba02cc7890f3e0162092c0d707862e44587846a823f18945d44115869e0102088c0031f5e2fa41a88b32821f4d1c93341078a8e154c0c8868d09f5041669b8357069e2c9a020c0411319030606083f30b0a4832020c62500824142081c2c325ba0a7207dcf4b0a163ce2009c5a70b36004c33d40098b4a166c00440df9bce076c3b2405b8062001c02d834b0002271a02dc34f0063001c001803101be016c07ac35717d1016e003800301be03d402d907081eb001c001817301bf00c406f80f500060d5c5f540f58d7a1a2401880df000e18ac03a87b71c9103ce3128bf081e3000c1ab8be281bf000401880f301ea1af4357868900061894078805b01be30d2078c62d01e200c206fc6250006016c1368b3b0f6e037c61340f5800600041aa8b3481e7000c62a86bd0d12001c724862b0f6e306206fc5410aea4acc42840bd80060d5c5f9407580060d5c5f040318006269c0188625135900c600180311356269c704899b135e001c4d2876d134215d419586bd0d5a26a40e286208063000c4d38e09133626bc3b689a1000e26942ba86bd0d5a26a42fb8140800f001c38280751aaa274c4f583cd0c4a00c44f84075889a001c38283cd017a00c431589dc80633c5435e86ad038a01d433e8031033d01d635e868900e902f613d80079e2a001a04acaab1656375c04a4007817a0b1c00187052522000409f834f01be293c52c8a5314a228dc1ec8119000e42042fb8a5681931894617400780063a34003902b07ea0fcc3ea80cf005a059411d81fd019205bc30a840f1e81037e0018705017a00041a780e92522037c163813f06aa2cdc59785fb07b201bc84080071e9903c60018355155503a608b81151659037e00080dd800622d205ec2c70d861c1435e86ad0a620d3c001809f06ae2f945f18a4d17e62fb43f583d90f0e1e4c4648be6813f000c3084097965e2cf42bc8b3080ff000c04f406d82da3d0a020c993000625ec323898d00820b8c836404180822634949898f130217dc2d7800312f61aa44c5822900da0b9c31885d10c7a1fdc316896513ae26241b98f0d132901b6949800300da0b241cf406d80f60df404b4041897a158c405804120da2632020c00305c60104112405989a2064a021c04301ca45f40748059047e023c8a24057817a010c07280570dc203a412583b900da04c403f8bf101b31894291407f97e61bc422582ed06ea1a8c1c080de80db) (q (ReplayFast.packedGroup 6 0x8741ec83f51ef9018e1aa8125069e000c6428063167501560358055001101ae0018169020901560b4813f09e2153c1548003049638ac937807d04661b2c9c58ed280931b1c0354023868e254a009d06101d2294408c8a3680134ae4378802300020024597801303b20452009c0550002008c378800917264ae443a86bf0d161a3c34492410102136a004c0550002008c35f8689257202ac0208013024a002403d821d069e2ca481280908027490495c811b009215d436180550002008c0558041002617d435f868b0d1e1a2492086f12572028c1a78193013241ba055c0490d8601540008023002617d435f868b0d1e1a2492086f12572079c0ec81250aea026410e811b0146137c29c80ab045241ba055d1ab225a0ec442c815281472cd4065822907b214e48c983b123550266000828d01561da40c0816a8093015400080230026012435f868b0d1e1a2492086f12572221c5b88b3d17720264020862d03b22b0c040c0ab09b901560008023257201540518b3480ab1bc4040802302a20152040c0b1016a015400980230102010405981e7023d02c60118bb90147189402a408180aa18940b480230026012492086f125722e4c04080ca813305a4040c14d07b214f404090e51ec641fa02ac00100462edc26e802300aa00045db4055800201540118049178a02640928499209a1cdc5c540998046041c24c405580461bc40008b9880471bc402a80c90d7e012400980d1004602640588d931b8e0f0c2d782f70d3e04b46dd409981920154058802305ee034405180130132079c08680d68133004c06480550162008c17b80a30132079c70181371be102662d785948047034402a802301921afc34592410de24ae461a8c270162314c0c185350786187c8f9809918b9034602a802301921afc34692410de24ae405886f70b0a07443a58157098602340168005019a091c7f840cd819a10542068fec819b47ec20d8fd281474ae402a80c9068e0d544d6405580460c3c35f868d24821b0c37892b900aa0334051853b09f6055c4238711055216141f9811b035203e433a80d10939028e06680a3042a0154011830f00921afc344868d03c21bdc004807b027e087482e8f3b082a034a066c0a3042a0154011830f0026012435f86890d1a1bc495c80cd03c21bdc004813f043a4192066c0d3068e0d5402589af134a18ac09b899d0e96267a051c05525720d1c1aa89a680ab1b0c00985f50de24ae40f38055019603341a380a2819b1afc0ec830f0d161a3c344924125722074055830f043a4ae406683472049033602a81e70026490437892b9068e032c6178c5501b6311202ac6bf03ce076418780130d161a3c34492410de24ae402a881d01560874066862d042a0d1c5648acd15ae036e1ec85750a7245441d89158819b18b41a38ace8157275c365813502760e5a02ad2b90d7e004c0f380550d121bc41a380ab0c3e317a055cd850c3e30cc2f0809b984a18ac3db8c1480ab187c1a38c0280471afc34480550de24ae404d8023091207641878196814730bc62a8c450302314202ac0a300aa032c37892411d1a4ae418780130d7e1a2c3478689015600244eb828d0d9607ec47d81ed01ee04d4421822481570c3c05580cd185d02ae18783d9068e087481289a70a7a4542051c05501924ae462980550192004c35f92410de23a340658dc707b20d2451480a303ce2ed492e920c81471bc46e3853903ce37c202ac0c925720d1c02a80ab01920d1c95c805511661bc461a8c6107760c3c00980490d7e1a2c347924115f608543dc87c1243a1aec39f8bdb026a317431d847f18960d540f389ac80ab0c3c35f86892572026c05189d705c6040c0d4805509f2036a051d2412572026c187821d023606a495c86f10d860d1c04d92411d1a0c3c10e90250cea028c2294027864a009a0cbc4bf1181008e0118fe681934ae41a38cb10cbe02d406492b90d7e0d1c00980b30c4a311431383e5182103261a386f1257203220cac479052210542049184805b0fcc1fa802d0789055e37084fa81ff14e42dd401381fe490495c80130c5a0d1c6274013802603fc18780490d7e1a2c347868924821bc495c8157114e30c462d8c4f188e2b4c10a819517ae04d45ce41958e7e1d0c3a2921d0caa4f7439c83731846275c3db826c82af0d1c07f4135809a055c139877504c9002636582e30b4e002433d407b83ce07a403d4013826a1afc3449241020e004c0ca8b030c5a35e20cac62b0c5e2c72009c6cb032a18ac6fe82e30026032a0cacd8105c6004c68f4135a482189c3128d79020f0f9435f40ffa48200045d980012482135c000924101fe2e1c09a86be81ff490437880ff00022e5207fc001009249045df80ff0e6e049207fd2b924822efc59b80ff03ce291459b8041109e15e45d040ff899e01240f081250aea1ce43c3879303b24a14020404980921afc3478113063a490407f8107177a18945d9410780921afc3478113063a49040d180ff10fe1a2c3448bb3033615ec30f87690c5a2af44eb82e30d9604ec0f183b68093012435f868f02260c743788195032e041c1a38b7e820f065c02486bf0d1e044c18e86f1020e03320cccb8b0c4a2e12086c1991b5616bc0864199816636a42d78abf1b31065e35f868f02260c7402481950346065c0ce92410de24ae41148347069e) (ReplayFast.packedGroup 6 0x2cd2011c00301e100860ae8058802f005c00080110045005e2ff80110042005c001817d000606c2010c65f0a620084921803080b314fc4cf4045800603d44d240218006011422780030a7218940108c2e808b000c022853f14fd0116001844e802f4aa400b40218d5e151a00bc0170d5a151c32f80030042113c00180231962000c3128beb185e308404587371af62f52011c00320cd00860008098802f197c00186030046005c0228001024a2cf40108b2e802f08e401682370186033c00b8371099248ec0cf40458cbe180c02c87b320524d1c18080ed03ea011202cc65f00060bac01e8a6507ea386402c8295011e03ac04140599fbe3fbc2578bac8047000c02c85530256039438580a0804302cc59b4011812a0c3c026809b252602541a38355061e000c4cd89a70022267c1e1862d12ce0b8c0998021028a1dfc0d4401180060d541a38031134e01fc4d785f5252626a42be89a1030218ac4d5899d0d8a344c911899700460044036409b868e0d5400181d3061e013404ac34706a2000c5f580f300060d1c1a8807f0b1a050c5f98bdf17d63b0c9498bed25522f9429c83d9026e18ac0b08be10aa6030203fc351000601fc1a3830f022222dc5f281431cfe1ab45f68bdf07b22fcc036857909a61a7c3478beb010a05841da811310a6183c17c8e43178d021629a87d280ff0d1c1aa830f000601344d28009068e0d540018555134e18944d6862d00fd01662a98008809b002403680030a6202142fa92a90aa6155404a804d188a049406b8bfd185a08541e18aa502461e3452a8633013501362fa8003009a02d483985710132028c6108c53095e3914314859118222b443d7878900b2064494b40a3886e085431283c30c3e2a943158c5d0f1a305c750863314ba026e2e18683062d02668338b3a809b000c94980990ae201345968b371652209459a404d80064a4c04c8571009a032c6008c070d4e18b456488fd13ad013600192930132028c44c8c23184216bc55f82f9179a18b430f86c71596013404d40a380064a4c04c80a3189e04dc62a40a3954a1e243d78f4e813302a46178c31165e306c10a83c30b5e134445485c2812b15542a98085255217d4298806d068e0254949809901522e4c5ca8b7f10ea0f0c30f85af0d521344305876905f62d0c02684da81334a4c1a381250ae202645b880cb10da2dac114862b01be2d7c3b48ea11476137c1b0804d16810266355857109a60d1c04c80a3176608a41ec8063257e108c3cc863d0baa174c31885ad0b62117c3b440a38d560d1c70083c30f0e40dc90e879307b2143c19393dd177d02665c28b870f7a3a0495f4095868e154c0cc92a9068e155409280b502c61aac036857109a614c404a8bb71c021e1c90e87930a1e0c9c71640958d5615c426984af0c4a16443d886fb0a1e0c9c07f8bb8810b01b400192a90aaa4a441d38085000601f449282371252131409c4085878e0d1c70d80818ae615e4616407d80fa092411f808122b501f68d8825304ba09648978f9b011e45c2036c085068e01b45cf800100f901b6042834f068e01f4036811681231b1c17f92671a8e07fc1e4406d810a0d1c03e800116ca0024954806d0aa615545c78b81024a18941e18ba50afe398a042c003036601f40018009252630f40368c3b17f6000400989a3255215542a98c2b1872178460e407d8006026404a8091187601f461c85551cfe02145fd407d800602445f380a3252601f41a88b3100da026404a80ab0d1e1abc615831d022604c439b8c1c8157000c61d806d0a8e30745fd92a9078615fc61540a38122000c0d94091869602ac1a58cbf01220d1c5a88f21014502461a58cbf0696024405180ab99f2189467a40a3813202541a58e7f0a8e335c679806d25261afc03e854d19ea17846724091869633d41a58cbf0d5a01f42fc85af01320254357868f041e0244042834b068e33945a887bd0f8a1eec2e1831d078604c466b40858d12000c3158c0d010a487c61c40858006026404a868f17ce0d44598870f0d5a01f43578c2b07b201b42c68539010a49749068bc107e902660018357069e2f9a048c6ad00fa1ae40488031069e0256001842881231ae435780030b8a24942d7820f0bfa14c403683a70aaa154c0408a3d078602142f4892a810b000c2af8575069630aa040c18b2362023c042407d800633dc1a58c3c80f702fc06382f080db000c621806d068e2e9a036c001069633ea035c34b00a9018e2b8921709a61a9c1ec8539164501565ad862516a9004e0b488db06aa004c1a78003096a2cac7508db90ed1004e06e805502d20d3c018835500d60024001806f010249bc09280630a92004c0368c85167612bc7a3406d82d2000c1a7806b001201541aa803100de020493780630a92004c7158601047201f479e82e304863cfa031c06f02d20d3c018835500d6000c0b28b2f00f6018c30082e302362cdc1fa817307b201b2040ca370bea14c40b4854b0a9e167c0b28b2f165a004c3f580fb0f1a18e41f3842080fb01bc1a7800306aa28dc02a816900d6002403e854b0a9e167c2d48165165e2cb400987eb1e7a03ec3c8823f1e861a1c79d8447036e02541b2846c80fb01bc02a8003069e05a4035800924de01ec2a480131e7a08fc10e8f3a80f701bc0b4834f00620d540018165165e018c3008b37204a)))) (q (q (ReplayFast.packedGroup 6 0x2be494980130696000c35c8045004e385402483f507623a34815802d0606378c00283c1064a01e2024c031004e385401286b9008a00d43448af9252600c4009834b000610e490f83c1079a05e433a8144804f009435c803100061a3c357831d00ae01143878af92526004c1a584390636009c9a38907018a3a4472783f510c2233c2828cd50a7e339a013c031004a1a3c001929308721ae4357831d00ae0114387868915f2004c0248bc107ea009c365404980060e4474883030ef607c400f402780920f3423180268093065419281a0804f009c0a74045804a1ae4018868f0d5e2be4009834b000632ec0248cc114860112024c03500260d2c01286890c56487c65c40358062049c009834b2526341401286af19d200c457c8cdb0d1e1c3c0018535006a155402240358bf600c4009834b1a1633a40018cfd030215d43348d070ff24a942778522804b00c457c929300260d2c73f86bf0a621534012812719b633a46858cfd00ee3412012c6bf0a9a14c40188af91cfe4a4c009834b004a33fc6878ceb19ba33142ba86690d4a133c55287f90f0e37ac95240258d7e1534298803115f239fc35e85f500260d2c01280a919e23354673855f00260d2c0188cf1078608a406f8ced006a010e033806c806b000c1b982ed211a096a012c0130d521afc2988e7f00622be41a5802519c632ec06b87bd07b215d43e4863d0cae1fdc73c8510804b004c11480311cfe1af42fa834b000618ac0198cc1199632e42ba80df004a331c530862d15c60174036836118c500ce3de861b154900c6009834f002201041a5800300462d545a48b5d25264aa43528b57169e08a42d783d90f7a1f143e587890dca18ac5a58aa5169a154c2b3880b00e20e4459f82fb06f61b8c196850323c1008e009834f002200860268040803b063c00440179996343c2198cf0802700840098003002e2be45fb8023016a00945278c0700022f7c94992a9015201b4018921f17fa1cdc00e8113253e2f22018c00100061a2434a80330d7e00ae0c6831c804b088c38740238026000c0aa4021802e004c000809e8037499c0b8825a802f004c00880888027000c00b858d0042006c00988b700fe01043a48e7f0bea1ab459b8023165e1da404b81408047000c00b858d004201fc00d88b7165e004c0208e7f0d5a2cdc1ec8e57012e17bc2b1856116562cb429a8472803700040108017116e00d402580250036008c3838e4a804700940118017006a00ac01883d10006269c933929f00a20bfc1748c890c3e0e3c4d54031804a00840008017116e00d4025801b051d00ae0128023006a4a7c17f80030002005c45b804b0a7a015c2a78efd24ce4a7c02882ff0006000409e4025806a236a011c017006a008400088b70096008c00dc0030092006403685790035008e00080350006009402181750056005c2a780230722392c90f803101b201e2021c001006a005c2a780230a62008445b804b0d46000c949803300da168c365921f1c9615e42cc808d07ae40dc018c3bf023900ae0008017116e00d402580250a9e00c435c800302ca018c2f285db0056013c021869b06360144147896a809f012400c842505ae142c00d4043802e008401a80250002000c45b80310d72018c01585db0096210415e869d019e0c64036858b0af204e2015c0310d72000c0008ecd063a1a54420828f0bc5009600080030722005c45b803500961afc34686ad00861bdc4ae891f1d1a015c012804f094600aa021c0170d7e1a3c00088b7006a012c0018059004500d600b88b70002000c73f855515f21ab401a8c31184614d40378367008500d600b8e151cfe1a2457c8555116e0004001803507ae0f6403783911c96056a037ce7f0d1e1c3c000800300ea4a7a01ac0171c2a39fc347870f0d5a0004001803500c60c740378075815e39fc347831d10a60daa037c003002e22dc5f28e7f0d5a1a2c0108391179e01bc1798e8d20561f5422f82bb0c7630ca037cfbd048e45e2031c003087100d600b8e151cfe1ab40018439002e39fc356868f0aaa22dc0008021000600d41d88e8d20560c7403680570af2033201ac0170aaa1d240318257048e00d48b48675016d018e00b8af90aaa00040018fdb1f2614d4121823f1f5a3df403180ef008d018e1c882af1f79008600b80030042000405e89af116e39fc2aa8af9186e1a3c61480598a6a011602b831c8043000c0088b3c802f000c0088021167a000c0108c4d000202f44d78af9185214fc00b8c612526316c62a92a90786052c61b402180b2005c001806d010205d402292930ae600842be85850096018c1ab81771351018e0018bed17d626641ec80630c5601bc03a84230ace05240388fdc804301b402c8081008a15cc001802300423a740418beb13322f8430f80bb17de3a84526408389a2000c1ab8095134d012e001804b06ae2f92040c06d0106005c0018af90116312c06b92930006311c3508c45255230b45d680810109022e0418af900da005c00185730116309c29f84d118a602569598e00811701b404192930ae62be400192a9011630bc60d853f0786134495984e28117000c29c84d302ee313c61185b91c01020e02c8011002e000c009811100822cec9498b3725522cbc0bb806c80b3004400b800300020024009812500822cec2a6855325262cbc5968b370bc2) (q (ReplayFast.packedGroup 5 0xbba00dd0290876451c15f92d2802f004c0038329064a08fc1248005069e00440018017205210ec8a390a3057e05fc48b83210082061c00440178026001c19482430492000c00b82930f6603f486340178026001c194832504520d3c1a58011002e006c0208b571bd21d2492a8b5d169e04942a9801da0822d3200dc0170026001c19482430492000c00d802d16b21ecc0bf90c68037004c003832504860924001805f010e47040bf8073063a061c34786c0802f000400980070652091c1218249002e431c0478f64802f000c00b80fd0f65005e00b8013069e004402080030d7a37a49f4868f0eb20dba00bc013000e0c94124800300be03f4043400780260d3c0088003000e01a412e88af0f66006c02f824b20d6005c1428299207a035401d8025221d005e0038069115e087400080168037005c0038069073a1eca00bc00700d21ecc0018e87000e01a445787b3000a0bac03d825d00260d3c008805f010e006c020800700d2021c009825d00be1ecc002803d05d601ec457834f069600446f4874900362d3c2c4812516ba15d48d8400780260d3c1a58011000e005c00e80411bd21d245ae8b4f024a15d42c291b0804b3b7c6f48758803b001c7ce800301fa005c0038f9d0026000c02f83911d22043a00bc001000e3e74009834f002200740204007802e0014009834b0022001c012800704a6004c001802724ce40a41c880eb0f9a00e41904027800e0014009834b276637a43a480b5268e17fc7278cef1a2a340c2ba807c802f004c45787b3002e021c1938f53000e024c0028013069e0d2c00882eb003600965ad85ff1691006e1498003042e086400580e11bd2409c43540178f66001400180a5000f00140089291016a00042fd85ff17790016018800100260d3c002816d0696272494989cb045200c400184391afe0df400380170afa27041e1861f139a006c84680530016051200dc031000a004c1a5834f13924a4c4e589d102da08a46bf800308720df400b857d13820f0c00386bf0a96271c29880e10085005e4e589c30f7a1f143c486cb0c562a944df85671381001e009834b069e4a4c00289cb0452001c0188d7f000610e41be816d0d1e1abc35c831d1386015c74b85390e0e271a003c013069e0d2c00289c92526272c2fc822900622744001800700b61b0c35e868b0d5e270c2ba80df02de27348468679003d001601880250d1e0014361802b252600943578005038a00c457c80350006005c21c87b2802f00c4009834b000624a421d8017005a006c043802706e900b61c88e91008d009e00189290062004c00d808705da0d9c01982a6800b00d401286af0062) (ReplayFast.packedGroup 4 0xc0c0028009059a408c846801e8013005c00a800714de000c1c89267253e0144090889b25460bfc36383030d5a356c0488604800f0084009834b0022001c0028054800f003409780210026002400380050696000c370809d003a00f403080ef04aa002c96c802502521c2c73f921f0d16029c292801b24661b2c0c4859b00da02e4430842b0ab2334c1b18ba2801b0084002893f003a00340098009013a0d2c1a68f030a9a161443080650c4a00fa012c021000a000c0ba8013069e0d2c0bd401d8012004c0b98329064e0072010c0110002004c1a78020802f001c002860280130024001801702bd00767c7825722c9006e002801306962004683401780124aa40018166802b0014008806b002500260a38013069e0d2c008810b0202005418f804102b2006c00b800916ba2cfc5a78e7f0a8e0dec00e81248013040400a810b063e004c1a780110082061400440178026004400380050696005a00dc10906190056080810b002a00a43eb40178d3e1ae4356800916b62d5c5ae8b3f0452136417d837b0de5001e0028013000e0924121823f064a005c00d8025010e023c8e04025800a001c124823f00260c9400b801b0652090c00180250f66431c0bf802718ae06ea013c025000e092412180130652431c001815f1bd2059a012c005002e))) (q (ReplayFast.packedGroup 2 0x4840178e250032384c1d7803702ce0032005c0030012001c21c86ad0d2a39fc161800b001e0a7c0ef81f0801f0014009834b07e1003600783270159002e00480070006039a004c0230029001e009834f00220024020804d000d00260008007800a004c1a7834b0006001c0bd8174800f005400380030722) (q (ReplayFast.packedGroup 1 0x1c00484390586004c1a7834b059600144e4861f209e2732002c0070006002421c822d019e030c06386ad01c600140098e7f016a1324005831d0636) (ReplayFast.packedGroup 0 0x9000200140048007000624c482440058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39015 : (runProg 6 (evenMask 217) (s39015,get4 s39015 0) p39015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h54 h64 h79 h80 h94 h100 h109 h114 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s39015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,Z6888,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4865,Z7813,(R u65 Z845 65)⟩,⟨Z1823,(R Z5449 u100 100),Z1823,Z1823⟩,⟨(R u124 Z2697 124),(R (R Z5859 u114 114) u127 127),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4298,Z7156,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,Z5014,Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R (R Z5531 u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6264,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4552 u127 127),Z7320,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5262 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5634,Z2189,Z2189⟩,⟨Z3386,Z6644,Z3386,Z3386⟩⟩,⟨⟨Z576,(R Z4787 u100 100),Z7603,Z576⟩,⟨Z1574,(R Z5374 u109 109),Z1574,Z1574⟩,⟨Z2427,Z5744,Z2427,Z2427⟩,⟨Z3690,Z6801,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4020 u109 109),Z6912,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z4886,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1842,(R Z5467 u114 114),Z1842,Z1842⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6012,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z292,(R Z4346 u114 114),Z7209,Z292⟩,⟨(R (R Z1127 u94 94) u118 118),Z5047,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2030,(R Z5563 u109 109),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z6400,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z469,(R Z4624 u109 109),Z7386,Z469⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5300 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2226,(R Z5659 u100 100),Z2226,Z2226⟩,⟨Z3447,Z6708,Z3447,Z3447⟩⟩,⟨⟨Z623,Z4804,Z7622,Z623⟩,⟨Z1659,(R Z5392 u109 109),Z1659,Z1659⟩,⟨(R u80 Z2489 80),Z5771,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3737,Z6818,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,Z6978,(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z4944 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1918 u109 109),(R Z5485 u109 109),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2848,Z6092,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z4404,Z7242,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5205,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,(R Z5591 u100 100),Z2072,Z2072⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6472,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z490,Z4696,Z7520,Z490⟩,⟨(R Z1392 u92 92),(R Z5328 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2255,(R (R Z5680 u100 100) u109 109),Z2255,Z2255⟩,⟨Z3550,Z6740,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z689 80),Z4828,Z7703,(R u80 Z689 80)⟩,⟨Z1724,Z5412,Z1724,Z1724⟩,⟨Z2570,Z5798,Z2570,Z2570⟩,⟨Z3783,Z6851,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4236,Z7089,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z4979 u100 100),Z1023,Z1023⟩,⟨Z1959,(R Z5507 u127 127),Z1959,Z1959⟩,⟨(R u54 Z2879 54),Z6184,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4472 u100 100),Z7270,(R u71 Z361 71)⟩,⟨Z1222,(R Z5234 u127 127),Z1222,Z1222⟩,⟨Z2136,Z5614,Z2136,Z2136⟩,⟨Z3326,Z6576,Z3326,Z3326⟩⟩,⟨⟨(R Z541 u79 79),Z4748,Z7572,(R Z541 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5353 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R (R Z5704 u100 100) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3612,Z6760,Z3612,Z3612⟩⟩,⟨⟨(R u80 Z800 80),(R Z4845 u100 100),Z7778,(R u80 Z800 80)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨Z2647,(R (R (R Z5827 u109 109) u114 114) u127 127),Z2647,Z2647⟩,⟨Z3840,Z6868,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3994,Z6893,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z4870 u114 114),Z7824,(R u65 Z853 65)⟩,⟨Z1827,Z5454,Z1827,Z1827⟩,⟨(R u54 Z2723 54),Z5956,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4313,Z7175,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5539,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6280,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,Z7326,(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5267 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5640 u114 114),Z2198,Z2198⟩,⟨Z3413,Z6660,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z583 80),(R Z4791 u109 109),Z7607,(R u80 Z583 80)⟩,⟨Z1580,Z5378,Z1580,Z1580⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5753 u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3708,Z6805,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4030,Z6920,(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R Z4891 u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1876,(R Z5472 u127 127),Z1876,Z1876⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6028,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z296,Z4353,Z7218,Z296⟩,⟨(R u7 Z1135 7),(R Z5055 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z5571 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z6420,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z478,(R Z4640 u109 109),Z7495,Z478⟩,⟨(R u28 Z1349 28),(R Z5315 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,(R Z5665 u100 100),Z2237,Z2237⟩,⟨Z3456,Z6718,Z3456,Z3456⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4808,Z7626,(R (R Z649 u79 79) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5397 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2498 80),(R Z5776 u114 114),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3754,Z6824,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,Z7026,(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4949,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1922 u109 109),Z5490,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2852,Z6116,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R Z4418 u127 127),Z7247,(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5210 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z5595 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3198 126),Z6488,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z496,Z4712,Z7539,Z496⟩,⟨(R u28 Z1397 28),(R Z5340 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u124 Z2271 124),(R (R Z5684 u100 100) u109 109),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3575,Z6744,Z3575,Z3575⟩⟩,⟨⟨(R Z703 u94 94),(R Z4832 u114 114),Z7713,(R Z703 u94 94)⟩,⟨Z1743,(R Z5419 u100 100),Z1743,Z1743⟩,⟨Z2620,(R (R Z5806 u114 114) u127 127),Z2620,Z2620⟩,⟨Z3791,Z6855,Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z141,Z4262,Z7104,Z141⟩,⟨Z1038,(R Z4985 u114 114),Z1038,Z1038⟩,⟨(R Z1971 u118 118),Z5512,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2888,Z6208,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4488 u100 100),Z7276,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1229 u84 84),Z5238,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5619 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,Z6592,Z3351,Z3351⟩⟩,⟨⟨Z546,Z4771,Z7581,Z546⟩,⟨(R Z1495 u94 94),(R (R Z5357 u100 100) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2393 126),(R Z5717 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,Z6766,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z804 80),Z4852,Z7783,(R u80 Z804 80)⟩,⟨Z1802,Z5436,Z1802,Z1802⟩,⟨Z2660,(R Z5832 u109 109),Z2660,Z2660⟩,⟨Z3866,Z6873,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u100 100),Z6897,(R u65 Z19 65)⟩,⟨(R u20 Z875 20),(R (R Z4877 u109 109) u114 114),Z7830,(R u20 Z875 20)⟩,⟨Z1831,(R Z5458 u114 114),Z1831,Z1831⟩,⟨Z2761,Z5976,Z2761,Z2761⟩⟩,⟨⟨Z262,(R Z4322 u100 100),Z7180,Z262⟩,⟨Z1088,(R Z5032 u109 109),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5551 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4594,Z7334,(R u65 Z431 65)⟩,⟨(R u28 Z1290 28),(R Z5284 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2214,Z5647,Z2214,Z2214⟩,⟨Z3425,Z6676,Z3425,Z3425⟩⟩,⟨⟨(R Z596 u92 92),Z4795,Z7613,(R Z596 u92 92)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5383,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5757,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,Z6810,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4038,Z6955,Z35⟩,⟨Z961,(R Z4900 u127 127),Z961,Z961⟩,⟨Z1893,Z5476,Z1893,Z1893⟩,⟨Z2825,Z6048,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4358,Z7223,(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5197,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R Z5580 u127 127),Z2048,Z2048⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6436,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z482,Z4654,Z7499,Z482⟩,⟨Z1379,(R Z5319 u109 109),Z1379,Z1379⟩,⟨Z2242,(R (R Z5671 u100 100) u127 127),Z2242,Z2242⟩,⟨Z3505,Z6724,Z3505,Z3505⟩⟩,⟨⟨Z657,Z4813,Z7630,Z657⟩,⟨(R u65 Z1698 65),(R Z5402 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z5787 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3760,Z6834,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4197,Z7047,(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4956,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u54 Z1927 54),(R Z5495 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2863,Z6136,Z2863,Z2863⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4434,Z7262,(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,(R Z5216 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5605,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6508,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4735,Z7548,Z515⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z5344 u109 109),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2281,(R Z5690 u100 100),Z2281,Z2281⟩,⟨Z3586,Z6750,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z722 7),(R Z4837 u127 127),Z7728,(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5423 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2635,(R Z5813 u127 127),Z2635,Z2635⟩,⟨Z3823,Z6859,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,Z4276,Z7127,Z163⟩,⟨Z1047,(R Z4992 u100 100),Z1047,Z1047⟩,⟨(R Z1975 u118 118),Z5517,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2911,Z6224,Z2911,Z2911⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4500 u100 100),Z7285,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1233 u84 84),Z5243,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2175,(R Z5624 u127 127),Z2175,Z2175⟩,⟨Z3372,Z6612,Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4776 u109 109),Z7585,Z555⟩,⟨Z1499,(R (R Z5362 u100 100) u127 127),Z1499,Z1499⟩,⟨Z2402,(R Z5729 u109 109),Z2402,Z2402⟩,⟨Z3649,Z6774,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4856,Z7798,(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1814 u100 100),Z5440,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2664,(R Z5840 u114 114),Z2664,Z2664⟩,⟨Z3881,Z6878,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,Z6901,(R u65 Z23 65)⟩,⟨Z907,(R (R Z4882 u109 109) u127 127),Z907,Z907⟩,⟨Z1835,(R Z5463 u127 127),Z1835,Z1835⟩,⟨(R Z2770 u118 118),Z5996,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z269,Z4332,Z7202,Z269⟩,⟨Z1114,(R Z5042 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5559 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6376,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,Z4608,Z7367,Z456⟩,⟨Z1322,Z5294,Z1322,Z1322⟩,⟨Z2222,(R Z5654 u100 100),Z2222,Z2222⟩,⟨Z3441,Z6692,Z3441,Z3441⟩⟩,⟨⟨Z609,Z4800,Z7618,Z609⟩,⟨Z1606,Z5387,Z1606,Z1606⟩,⟨Z2481,(R Z5765 u109 109),Z2481,Z2481⟩,⟨Z3721,Z6814,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,Z6967,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z4939,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,(R Z5481 u109 109),Z1898,Z1898⟩,⟨Z2834,Z6068,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u109 109),Z7227,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5201,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R Z5587 u100 100),Z2055,Z2055⟩,⟨(R u124 Z3105 124),Z6452,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z486,(R Z4672 u127 127),Z7515,Z486⟩,⟨(R Z1388 u92 92),Z5323,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2247,(R Z5675 u100 100),Z2247,Z2247⟩,⟨Z3521,Z6731,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z679 80),Z4823,Z7662,(R u80 Z679 80)⟩,⟨Z1706,(R (R Z5407 u114 114) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z5792 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,Z6838,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,Z7083,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4961,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1951,Z5500,Z1951,Z1951⟩,⟨(R Z2875 u127 127),Z6160,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4450,Z7266,(R u7 Z338 7)⟩,⟨Z1206,Z5222,Z1206,Z1206⟩,⟨(R u121 Z2119 121),Z5610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩,⟨⟨Z523,Z4744,Z7561,Z523⟩,⟨(R (R u28 Z1417 28) u60 60),Z5348,(R (R u28 Z1417 28) u60 60),(R (R u28 Z1417 28) u60 60)⟩,⟨Z2310,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2310,Z2310⟩,⟨Z3606,Z6756,Z3606,Z3606⟩⟩,⟨⟨(R u80 Z796 80),(R (R Z4841 u100 100) u109 109),Z7771,(R u80 Z796 80)⟩,⟨Z1773,Z5427,Z1773,Z1773⟩,⟨Z2642,(R Z5820 u109 109),Z2642,Z2642⟩,⟨Z3833,Z6864,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4290 u114 114),Z7147,(R (R Z191 u84 84) u100 100)⟩,⟨Z1067,(R Z4998 u100 100),Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R Z5525 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6244,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4524 u109 109),Z7308,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5252 u100 100) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u122 122),(R Z5629 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3380,Z6628,Z3380,Z3380⟩⟩,⟨⟨(R u28 Z562 28),Z4781,Z7598,(R u28 Z562 28)⟩,⟨Z1560,Z5369,Z1560,Z1560⟩,⟨Z2413,(R Z5738 u114 114),Z2413,Z2413⟩,⟨Z3665,Z6795,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z821 1),Z4861,Z7808,(R u1 Z821 1)⟩,⟨Z1819,(R Z5445 u100 100),Z1819,Z1819⟩,⟨(R u20 Z2670 20),(R Z5849 u127 127),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3885,Z6882,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3986,Z6889,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4867 u127 127),Z7814,(R u65 Z847 65)⟩,⟨Z1824,(R Z5450 u100 100),Z1824,Z1824⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z5861 u114 114) u127 127),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4300,Z7158,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R Z5015 u114 114),Z1075,Z1075⟩,⟨(R u7 Z1993 7),(R Z5534 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4560 u109 109),Z7323,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5263,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,Z5635,Z2193,Z2193⟩,⟨Z3388,Z6648,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z577 80),Z4788,Z7604,(R u80 Z577 80)⟩,⟨Z1577,Z5375,Z1577,Z1577⟩,⟨(R (R Z2449 u79 79) u109 109),Z5747,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3691,Z6802,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,Z6914,(R u65 Z28 65)⟩,⟨(R Z915 u114 114),(R Z4888 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6016,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z293,(R Z4348 u114 114),Z7213,Z293⟩,⟨(R (R Z1128 u94 94) u118 118),Z5048,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2031,(R (R Z5565 u109 109) u127 127),Z2031,Z2031⟩,⟨(R u57 Z3030 57),Z6404,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z470,(R Z4630 u109 109),Z7490,Z470⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨Z2232,(R Z5660 u100 100),Z2232,Z2232⟩,⟨Z3451,Z6712,Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4805 u109 109),Z7623,Z625⟩,⟨(R u1 Z1663 1),(R Z5393 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z5773 u127 127),Z2491,Z2491⟩,⟨Z3739,Z6820,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,Z6988,(R u65 Z62 65)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z4946 u114 114),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1919 u109 109),(R (R Z5487 u109 109) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2849,Z6100,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z321 71),Z4405,Z7244,(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5207 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R (R Z5592 u100 100) u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6476,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z491,(R Z4706 u127 127),Z7533,Z491⟩,⟨Z1393,Z5331,Z1393,Z1393⟩,⟨Z2257,(R (R (R Z5681 u100 100) u109 109) u114 114),Z2257,Z2257⟩,⟨Z3563,Z6741,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z691 80),Z4829,Z7705,(R u80 Z691 80)⟩,⟨Z1726,(R Z5414 u127 127),Z1726,Z1726⟩,⟨(R Z2584 u58 58),Z5799,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3784,Z6852,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4240,Z7090,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z4981,Z1025,Z1025⟩,⟨Z1961,(R Z5509 u100 100),Z1961,Z1961⟩,⟨(R u54 Z2881 54),Z6188,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4474 u100 100),Z7273,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1223,(R Z5235 u100 100),Z1223,Z1223⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5616 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,Z6580,Z3328,Z3328⟩⟩,⟨⟨Z543,(R Z4750 u127 127),Z7575,Z543⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5354 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R (R Z5706 u100 100) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z6761,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z801 80),(R Z4846 u100 100),Z7779,(R u80 Z801 80)⟩,⟨Z1789,Z5433,Z1789,Z1789⟩,⟨Z2648,(R Z5828 u109 109),Z2648,Z2648⟩,⟨Z3841,Z6869,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,Z6894,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4873,Z7825,(R u65 Z854 65)⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨(R u54 Z2729 54),Z5960,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4316,Z7176,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5020 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2007 71),(R Z5541 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4576,Z7328,(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5271 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R (R Z5642 u114 114) u127 127),Z2207,Z2207⟩,⟨Z3415,Z6664,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z585 80),Z4792,Z7608,(R u80 Z585 80)⟩,⟨Z1581,Z5379,Z1581,Z1581⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5754,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3710,Z6806,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4034,Z6926,(R u65 Z32 65)⟩,⟨Z943,(R (R Z4893 u114 114) u127 127),Z943,Z943⟩,⟨Z1879,(R Z5473 u109 109),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6032,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z297,Z4354,Z7219,Z297⟩,⟨(R u7 Z1137 7),Z5193,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2043,(R (R Z5576 u114 114) u127 127),Z2043,Z2043⟩,⟨(R u57 Z3034 57),Z6424,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z479,(R (R Z4646 u109 109) u127 127),Z7496,Z479⟩,⟨Z1358,Z5316,Z1358,Z1358⟩,⟨Z2239,(R (R Z5666 u100 100) u114 114),Z2239,Z2239⟩,⟨Z3458,Z6719,Z3458,Z3458⟩⟩,⟨⟨(R Z650 u109 109),Z4809,Z7627,(R Z650 u109 109)⟩,⟨(R u65 Z1692 65),Z5398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u128 128),(R (R Z5778 u114 114) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3756,Z6831,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,Z7037,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z4951 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1923 u109 109),Z5491,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2854,Z6120,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R Z4420 u127 127),Z7258,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5212,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u100 100),(R (R Z5597 u100 100) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6492,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z499,(R Z4718 u127 127),Z7541,Z499⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5341,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u124 Z2274 124),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3579,Z6745,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),Z4833,Z7714,(R u7 Z716 7)⟩,⟨Z1756,Z5420,Z1756,Z1756⟩,⟨Z2623,Z5807,Z2623,Z2623⟩,⟨Z3792,Z6856,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4266 u100 100),Z7105,(R u20 Z158 20)⟩,⟨Z1041,Z4986,Z1041,Z1041⟩,⟨Z1972,(R Z5513 u109 109),Z1972,Z1972⟩,⟨(R u54 Z2890 54),Z6212,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4490 u100 100) u114 114),Z7278,(R u71 Z366 71)⟩,⟨(R Z1230 u84 84),Z5240,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2163,Z5620,Z2163,Z2163⟩,⟨Z3352,Z6596,Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z4772 u100 100),Z7582,Z548⟩,⟨(R Z1496 u94 94),(R Z5358 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2394 126),Z5718,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,Z6768,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4853 u114 114),Z7787,(R u80 (R Z805 u79 79) 80)⟩,⟨Z1805,(R Z5437 u114 114),Z1805,Z1805⟩,⟨Z2661,(R (R Z5834 u109 109) u127 127),Z2661,Z2661⟩,⟨Z3868,Z6874,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,Z6898,(R u65 Z20 65)⟩,⟨(R u20 Z877 20),(R Z4878 u109 109),Z7844,(R u20 Z877 20)⟩,⟨Z1832,Z5459,Z1832,Z1832⟩,⟨(R Z2766 u118 118),Z5980,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z265,Z4326,Z7182,Z265⟩,⟨Z1103,(R Z5036 u114 114),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5553 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,Z4596,Z7346,Z440⟩,⟨(R u28 Z1291 28),(R Z5287 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2217,(R Z5649 u127 127),Z2217,Z2217⟩,⟨Z3427,Z6680,Z3427,Z3427⟩⟩,⟨⟨Z599,Z4796,Z7614,Z599⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5384 u114 114),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5758,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3716,Z6811,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u127 127),Z6962,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4921,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,Z5477,Z1894,Z1894⟩,⟨Z2826,Z6052,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),Z4360,Z7224,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5198,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5581,Z2052,Z2052⟩,⟨(R u121 Z3058 121),Z6440,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z483,Z4660,Z7506,Z483⟩,⟨Z1381,Z5320,Z1381,Z1381⟩,⟨Z2243,(R (R Z5672 u100 100) u109 109),Z2243,Z2243⟩,⟨Z3514,Z6725,Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4818 u109 109),Z7631,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5403 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2530,(R Z5789 u109 109),Z2530,Z2530⟩,⟨Z3762,Z6835,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,Z7048,(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4957,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1928,(R Z5496 u114 114),Z1928,Z1928⟩,⟨Z2864,Z6144,Z2864,Z2864⟩⟩,⟨⟨Z334,Z4442,Z7263,Z334⟩,⟨(R u20 Z1183 20),Z5217,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2095 57),(R Z5607 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6512,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4736,Z7549,Z517⟩,⟨(R u28 Z1406 28),Z5345,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u124 Z2284 124),(R (R Z5692 u100 100) u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3591,Z6751,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4838 u100 100),Z7730,(R u7 Z723 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5424,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2637,(R Z5815 u127 127),Z2637,Z2637⟩,⟨Z3824,Z6860,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4278,Z7139,(R Z188 u84 84)⟩,⟨Z1049,(R (R Z4994 u100 100) u109 109),Z1049,Z1049⟩,⟨(R Z1976 u118 118),(R Z5521 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2914,Z6228,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),(R Z4502 u100 100),Z7287,(R u71 Z370 71)⟩,⟨(R Z1234 u84 84),Z5244,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2177,(R Z5625 u109 109),Z2177,Z2177⟩,⟨Z3373,Z6616,Z3373,Z3373⟩⟩,⟨⟨(R u28 Z556 28),(R Z4778 u114 114),Z7586,(R u28 Z556 28)⟩,⟨Z1553,Z5366,Z1553,Z1553⟩,⟨Z2404,(R (R Z5731 u109 109) u127 127),Z2404,Z2404⟩,⟨Z3651,Z6775,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4858 u127 127),Z7799,(R u80 (R Z809 u79 79) 80)⟩,⟨(R Z1815 u100 100),(R Z5442 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R (R Z5842 u114 114) u127 127),Z2665,Z2665⟩,⟨Z3882,Z6879,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4014,Z6904,(R u65 Z24 65)⟩,⟨(R Z911 u84 84),(R Z4883 u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1836,Z5464,Z1836,Z1836⟩,⟨Z2771,Z6000,Z2771,Z2771⟩⟩,⟨⟨Z270,Z4334,Z7204,Z270⟩,⟨(R Z1123 u94 94),(R Z5043 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z5560 u109 109) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6380,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,Z4610,Z7377,Z459⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5297 u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2223,(R (R Z5655 u100 100) u109 109),Z2223,Z2223⟩,⟨Z3443,Z6696,Z3443,Z3443⟩⟩,⟨⟨Z615,(R Z4801 u100 100),Z7619,Z615⟩,⟨(R u28 Z1611 28),(R Z5389 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u80 Z2484 80),(R (R Z5767 u109 109) u127 127),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3722,Z6815,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4060,Z6968,(R u1 Z40 1)⟩,⟨Z969,(R Z4940 u100 100),Z969,Z969⟩,⟨Z1900,(R (R Z5482 u109 109) u114 114),Z1900,Z1900⟩,⟨Z2836,Z6076,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u109 109),Z7229,(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5202 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,(R Z5588 u100 100),Z2059,Z2059⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6460,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z487,(R Z4674 u114 114),Z7516,Z487⟩,⟨(R Z1389 u92 92),Z5324,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2249,(R Z5676 u100 100),Z2249,Z2249⟩,⟨Z3522,Z6734,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z680 80),(R Z4825 u127 127),Z7668,(R u80 Z680 80)⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R Z5793 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3776,Z6848,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4220,Z7084,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z989 20),Z4962,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1952,(R Z5502 u127 127),Z1952,Z1952⟩,⟨(R Z2876 u127 127),Z6168,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4453,Z7267,(R u7 Z340 7)⟩,⟨Z1210,Z5224,Z1210,Z1210⟩,⟨(R u121 Z2123 121),(R Z5611 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6528,Z3322,Z3322⟩⟩,⟨⟨Z529,(R Z4745 u114 114),Z7564,Z529⟩,⟨Z1447,Z5349,Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5698 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3608,Z6757,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z797 80),(R Z4842 u100 100),Z7772,(R u80 Z797 80)⟩,⟨Z1777,Z5428,Z1777,Z1777⟩,⟨Z2643,(R (R Z5822 u109 109) u127 127),Z2643,Z2643⟩,⟨Z3835,Z6865,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4292 u114 114),Z7148,(R (R Z192 u84 84) u100 100)⟩,⟨Z1070,(R Z4999 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z5527 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6248,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4528,Z7309,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5254 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),(R (R Z5631 u109 109) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3382,Z6632,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z566 28),Z4784,Z7599,(R u28 Z566 28)⟩,⟨Z1566,Z5370,Z1566,Z1566⟩,⟨Z2417,(R Z5739 u114 114),Z2417,Z2417⟩,⟨Z3668,Z6798,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z823 1),(R Z4862 u114 114),Z7809,(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5446 u100 100) u109 109),Z1820,Z1820⟩,⟨(R u20 Z2676 20),(R Z5851 u127 127),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3886,Z6884,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3988,Z6890,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4868 u109 109),Z7822,(R u65 Z849 65)⟩,⟨Z1825,(R Z5451 u100 100),Z1825,Z1825⟩,⟨Z2719,(R Z5865 u127 127),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4302,Z7164,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5537,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6272,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,Z7324,(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z5264,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R Z5638 u114 114),Z2194,Z2194⟩,⟨Z3390,Z6652,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z579 80),Z4789,Z7605,(R u80 Z579 80)⟩,⟨Z1578,(R Z5376 u114 114),Z1578,Z1578⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5749 u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3696,Z6803,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4026 u114 114),Z6918,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z4889 u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1873,Z5469,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6020,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z294,Z4350,Z7215,Z294⟩,⟨Z1129,(R Z5050 u127 127),Z1129,Z1129⟩,⟨Z2035,(R Z5566 u114 114),Z2035,Z2035⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z472,(R Z4632 u109 109),Z7492,Z472⟩,⟨(R u28 Z1346 28),Z5313,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,(R (R Z5662 u100 100) u127 127),Z2233,Z2233⟩,⟨Z3452,Z6713,Z3452,Z3452⟩⟩,⟨⟨Z631,Z4806,Z7624,Z631⟩,⟨(R u1 Z1666 1),(R Z5394 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2493 80),(R Z5774 u114 114),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3741,Z6821,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,Z7003,(R u65 Z63 65)⟩,⟨(R u20 Z976 20),Z4947,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1920,(R Z5488 u114 114),Z1920,Z1920⟩,⟨Z2850,Z6104,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z322 71),Z4406,Z7245,(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5208,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R Z5593 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6480,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z492,(R Z4707 u127 127),Z7535,Z492⟩,⟨(R u28 Z1395 28),Z5336,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2260,(R (R Z5682 u100 100) u109 109),Z2260,Z2260⟩,⟨Z3569,Z6742,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z693 80),(R Z4830 u109 109),Z7707,(R u80 Z693 80)⟩,⟨Z1729,(R Z5416 u127 127),Z1729,Z1729⟩,⟨Z2613,(R Z5802 u114 114),Z2613,Z2613⟩,⟨Z3786,Z6853,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4252 u127 127),Z7091,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z4982,Z1027,Z1027⟩,⟨Z1965,Z5510,Z1965,Z1965⟩,⟨(R u54 Z2882 54),Z6192,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u100 100),Z7274,(R u71 Z363 71)⟩,⟨Z1224,Z5236,Z1224,Z1224⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5617 u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,Z6584,Z3339,Z3339⟩⟩,⟨⟨(R Z544 u79 79),Z4768,Z7579,(R Z544 u79 79)⟩,⟨Z1484,(R (R Z5355 u100 100) u109 109),Z1484,Z1484⟩,⟨(R u126 Z2390 126),(R Z5711 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z6762,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4848 u100 100) u127 127),Z7780,(R u80 Z802 80)⟩,⟨Z1790,Z5434,Z1790,Z1790⟩,⟨Z2649,(R Z5829 u109 109),Z2649,Z2649⟩,⟨Z3854,Z6870,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3998,Z6895,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4875 u127 127),Z7827,(R u65 Z856 65)⟩,⟨Z1829,(R Z5456 u109 109),Z1829,Z1829⟩,⟨Z2735,Z5964,Z2735,Z2735⟩⟩,⟨⟨Z247,Z4318,Z7177,Z247⟩,⟨Z1082,Z5022,Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z5548,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6288,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4590 u109 109),Z7329,(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5273,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5643,Z2210,Z2210⟩,⟨Z3422,Z6668,Z3422,Z3422⟩⟩,⟨⟨Z587,(R Z4793 u114 114),Z7609,Z587⟩,⟨Z1584,(R Z5381 u127 127),Z1584,Z1584⟩,⟨Z2454,(R Z5755 u114 114),Z2454,Z2454⟩,⟨Z3712,Z6807,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4035,Z6927,(R u65 Z33 65)⟩,⟨Z956,(R Z4897 u127 127),Z956,Z956⟩,⟨Z1885,Z5474,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6036,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z298,Z4355,Z7220,Z298⟩,⟨(R u7 Z1139 7),Z5195,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5577,Z2044,Z2044⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6428,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z480,(R (R Z4648 u109 109) u127 127),Z7497,Z480⟩,⟨Z1367,Z5317,Z1367,Z1367⟩,⟨Z2240,(R Z5668 u100 100),Z2240,Z2240⟩,⟨Z3501,Z6720,Z3501,Z3501⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4810,Z7628,(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1694 65),Z5399,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5782 u127 127),Z2507,Z2507⟩,⟨Z3758,Z6832,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4120 u127 127),Z7045,(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4953,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1924,(R Z5493 u127 127),Z1924,Z1924⟩,⟨Z2855,Z6124,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),Z7259,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5213,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨Z3231,Z6500,Z3231,Z3231⟩⟩,⟨⟨Z503,(R Z4720 u127 127),Z7543,Z503⟩,⟨(R u28 Z1400 28),Z5342,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u124 Z2278 124),(R (R Z5687 u100 100) u114 114),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3581,Z6746,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z719 7),Z4834,Z7715,(R u7 Z719 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5421,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,(R Z5810 u127 127),Z2632,Z2632⟩,⟨Z3818,Z6857,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4268 u100 100),Z7107,(R u20 Z160 20)⟩,⟨Z1044,Z4988,Z1044,Z1044⟩,⟨(R Z1973 u118 118),(R Z5515 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2894 54),Z6216,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4492 u100 100) u114 114),Z7283,(R u71 Z367 71)⟩,⟨(R Z1231 u84 84),(R Z5241 u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2166,Z5621,Z2166,Z2166⟩,⟨Z3353,Z6600,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z549 28),Z4773,Z7583,(R u28 Z549 28)⟩,⟨(R Z1497 u94 94),(R Z5359 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2396 u109 109),Z5722,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3645,Z6771,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4854,Z7790,(R u80 (R Z806 u79 79) 80)⟩,⟨Z1808,Z5438,Z1808,Z1808⟩,⟨Z2662,(R (R Z5836 u109 109) u127 127),Z2662,Z2662⟩,⟨Z3875,Z6875,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,Z6899,(R u65 Z21 65)⟩,⟨(R u20 Z879 20),(R Z4879 u109 109),Z7847,(R u20 Z879 20)⟩,⟨Z1833,Z5460,Z1833,Z1833⟩,⟨(R Z2767 u118 118),Z5984,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z267,Z4328,Z7183,Z267⟩,⟨Z1105,Z5039,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5556,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6360,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z452,Z4602,Z7350,Z452⟩,⟨(R u28 Z1302 28),(R (R Z5291 u109 109) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,(R Z5651 u127 127),Z2219,Z2219⟩,⟨Z3428,Z6684,Z3428,Z3428⟩⟩,⟨⟨Z602,(R Z4798 u127 127),Z7615,Z602⟩,⟨(R (R Z1604 u79 79) u127 127),Z5385,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5760 u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3718,Z6812,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4048 u127 127),Z6963,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4927,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,Z5478,Z1895,Z1895⟩,⟨Z2827,Z6056,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z309 7),(R Z4366 u127 127),Z7225,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5199,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z5583 u127 127),Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z6444,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,Z4662,Z7508,Z484⟩,⟨Z1384,(R Z5321 u114 114),Z1384,Z1384⟩,⟨Z2244,(R Z5673 u100 100),Z2244,Z2244⟩,⟨Z3517,Z6726,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4819,Z7639,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5404 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R (R Z5790 u109 109) u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3763,Z6836,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4208 u100 100),Z7049,(R u65 Z71 65)⟩,⟨(R u20 Z986 20),Z4959,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,(R (R Z5498 u114 114) u127 127),Z1931,Z1931⟩,⟨(R Z2872 u127 127),Z6148,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4446 u114 114),Z7264,(R u7 Z335 7)⟩,⟨(R u20 Z1195 20),Z5219,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2112 121),Z5608,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6516,Z3318,Z3318⟩⟩,⟨⟨Z518,(R Z4739 u100 100),Z7552,Z518⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5346 u114 114),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u124 Z2287 124),(R (R Z5694 u100 100) u114 114),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3595,Z6753,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R Z4839 u100 100),Z7732,(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5425 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2638,(R (R Z5817 u109 109) u114 114),Z2638,Z2638⟩,⟨Z3825,Z6861,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4280,Z7145,(R Z189 u100 100)⟩,⟨Z1056,(R Z4995 u100 100),Z1056,Z1056⟩,⟨Z1977,(R Z5522 u100 100),Z1977,Z1977⟩,⟨Z2923,Z6232,Z2923,Z2923⟩⟩,⟨⟨Z387,(R (R Z4510 u100 100) u127 127),Z7290,Z387⟩,⟨Z1235,(R Z5246 u127 127),Z1235,Z1235⟩,⟨Z2180,(R (R Z5626 u109 109) u114 114),Z2180,Z2180⟩,⟨Z3375,Z6620,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z560 28),Z4779,Z7587,(R u28 Z560 28)⟩,⟨Z1554,(R Z5367 u114 114),Z1554,Z1554⟩,⟨Z2407,(R Z5732 u114 114),Z2407,Z2407⟩,⟨Z3656,Z6793,Z3656,Z3656⟩⟩,⟨⟨Z811,Z4859,Z7800,Z811⟩,⟨(R Z1816 u100 100),(R Z5443 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2666,Z5843,Z2666,Z2666⟩,⟨Z3883,Z6880,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,Z6909,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u114 114),Z4884,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1837,(R Z5465 u109 109),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6004,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z271,(R Z4340 u109 109),Z7206,Z271⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5044 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R Z5561 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6384,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z461,(R Z4618 u127 127),Z7383,Z461⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5298 u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2224,(R (R Z5657 u100 100) u114 114),Z2224,Z2224⟩,⟨Z3445,Z6700,Z3445,Z3445⟩⟩,⟨⟨Z620,Z4802,Z7620,Z620⟩,⟨(R u80 Z1640 80),(R Z5390 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2485,(R Z5768 u114 114),Z2485,Z2485⟩,⟨Z3733,Z6816,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4074 u100 100),Z6969,(R u1 Z41 1)⟩,⟨(R u20 Z971 20),Z4941,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1903,(R Z5483 u109 109),Z1903,Z1903⟩,⟨Z2839,Z6080,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),(R Z4400 u114 114),Z7235,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5203,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z5589 u100 100),Z2070,Z2070⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6464,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z488,(R Z4680 u114 114),Z7518,Z488⟩,⟨(R Z1390 u92 92),(R Z5326 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2251,(R Z5677 u100 100),Z2251,Z2251⟩,⟨Z3524,Z6735,Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z4826 u100 100),Z7673,Z683⟩,⟨Z1714,Z5409,Z1714,Z1714⟩,⟨(R u121 Z2551 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3780,Z6849,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4224 u109 109),Z7087,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4963,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1954,Z5503,Z1954,Z1954⟩,⟨(R Z2877 u127 127),Z6172,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4458,Z7268,(R u7 Z341 7)⟩,⟨Z1212,(R Z5227 u109 109),Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z5612,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6532,Z3323,Z3323⟩⟩,⟨⟨Z535,Z4746,Z7567,Z535⟩,⟨Z1461,(R Z5351 u127 127),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5701 u100 100) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,Z6758,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4843 u100 100) u114 114),Z7775,(R u80 Z798 80)⟩,⟨Z1779,(R Z5430 u127 127),Z1779,Z1779⟩,⟨Z2645,(R (R Z5823 u109 109) u114 114),Z2645,Z2645⟩,⟨Z3837,Z6866,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4294,Z7153,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R (R Z5001 u100 100) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R Z5528 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6252,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4532 u114 114),Z7312,(R u1 Z404 1)⟩,⟨(R u121 Z1265 121),Z5258,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u122 122),(R Z5632 u114 114),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3384,Z6636,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z573 80),Z4785,Z7601,(R u80 Z573 80)⟩,⟨Z1568,(R Z5372 u127 127),Z1568,Z1568⟩,⟨Z2423,(R Z5740 u114 114),Z2423,Z2423⟩,⟨Z3670,Z6799,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),Z4863,Z7810,(R u65 Z840 65)⟩,⟨Z1821,(R Z5447 u100 100),Z1821,Z1821⟩,⟨(R u20 Z2682 20),(R Z5854 u114 114),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3974,Z6885,Z3974,Z3974⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3990,Z6892,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4869,Z7823,(R u65 Z851 65)⟩,⟨Z1826,(R (R Z5453 u100 100) u127 127),Z1826,Z1826⟩,⟨(R u54 Z2722 54),(R Z5870 u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4312 u127 127),Z7171,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5538,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6276,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4564,Z7325,(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5265,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z5639 u114 114),Z2196,Z2196⟩,⟨Z3412,Z6656,Z3412,Z3412⟩⟩,⟨⟨Z581,Z4790,Z7606,Z581⟩,⟨Z1579,Z5377,Z1579,Z1579⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5751 u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3707,Z6804,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4028 u114 114),Z6919,(R u65 Z30 65)⟩,⟨Z917,(R Z4890 u114 114),Z917,Z917⟩,⟨Z1874,Z5470,Z1874,Z1874⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6024,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z295,Z4352,Z7216,Z295⟩,⟨(R u7 Z1132 7),(R Z5053 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z5569,Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R Z4636 u109 109),Z7494,Z476⟩,⟨(R u28 Z1347 28),Z5314,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,(R Z5663 u100 100),Z2236,Z2236⟩,⟨Z3454,Z6717,Z3454,Z3454⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4807 u114 114),Z7625,(R (R Z647 u79 79) u109 109)⟩,⟨(R u1 Z1672 1),(R (R Z5396 u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2495 80),(R Z5775 u114 114),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3752,Z6823,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4100 u114 114),Z7024,(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4948,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1921 u109 109),Z5489,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2851,Z6108,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),Z4408,Z7246,(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),(R Z5594 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6484,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4708 u127 127),Z7537,Z493⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5337,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2269,(R (R Z5683 u100 100) u109 109),Z2269,Z2269⟩,⟨Z3570,Z6743,Z3570,Z3570⟩⟩,⟨⟨Z696,Z4831,Z7708,Z696⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨Z2619,(R Z5804 u114 114),Z2619,Z2619⟩,⟨Z3789,Z6854,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4254,Z7101,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4984,Z1032,Z1032⟩,⟨Z1968,Z5511,Z1968,Z1968⟩,⟨Z2884,Z6200,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z364 71),(R Z4486 u100 100),Z7275,(R u71 Z364 71)⟩,⟨Z1228,Z5237,Z1228,Z1228⟩,⟨(R (R Z2161 u46 46) u58 58),Z5618,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,Z6588,Z3341,Z3341⟩⟩,⟨⟨(R Z545 u79 79),Z4769,Z7580,(R Z545 u79 79)⟩,⟨Z1485,(R Z5356 u100 100),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z5714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,Z6763,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z803 80),Z4849,Z7782,(R u80 Z803 80)⟩,⟨Z1791,(R Z5435 u109 109),Z1791,Z1791⟩,⟨Z2658,(R (R Z5831 u109 109) u127 127),Z2658,Z2658⟩,⟨Z3861,Z6871,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u100 100),Z6896,(R u1 Z18 1)⟩,⟨Z864,(R Z4876 u109 109),Z7828,Z864⟩,⟨Z1830,Z5457,Z1830,Z1830⟩,⟨Z2738,Z5968,Z2738,Z2738⟩⟩,⟨⟨Z259,Z4320,Z7179,Z259⟩,⟨(R u54 Z1086 54),Z5026,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2012 71),(R Z5550 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6292,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4592 u109 109),Z7330,(R u65 Z430 65)⟩,⟨Z1288,(R Z5277 u109 109),Z1288,Z1288⟩,⟨Z2212,(R Z5646 u127 127),Z2212,Z2212⟩,⟨Z3424,Z6672,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z590 80),Z4794,Z7612,(R u80 Z590 80)⟩,⟨(R Z1600 u79 79),(R Z5382 u109 109),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2459,Z5756,Z2459,Z2459⟩,⟨Z3713,Z6809,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4036,Z6953,(R u65 Z34 65)⟩,⟨Z958,Z4898,Z958,Z958⟩,⟨Z1888,(R Z5475 u114 114),Z1888,Z1888⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6040,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4356,Z7221,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5196 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5578,Z2047,Z2047⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6432,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z481,(R Z4650 u114 114),Z7498,Z481⟩,⟨Z1378,Z5318,Z1378,Z1378⟩,⟨Z2241,(R Z5669 u100 100),Z2241,Z2241⟩,⟨Z3503,Z6723,Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4812 u127 127),Z7629,Z652⟩,⟨(R u65 Z1695 65),Z5400,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z5783,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z6833,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,Z7046,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R Z4954 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1925,(R Z5494 u114 114),Z1925,Z1925⟩,⟨Z2857,Z6128,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z332 71),Z4430,Z7261,(R u71 Z332 71)⟩,⟨Z1177,Z5215,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z5602 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6504,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4734,Z7547,Z514⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5343,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u124 Z2280 124),(R Z5689 u100 100),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3583,Z6748,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z720 7),Z4835,Z7725,(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z5422,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2634,Z5811,Z2634,Z2634⟩,⟨Z3821,Z6858,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4274,Z7122,(R u20 Z161 20)⟩,⟨Z1046,(R Z4990 u127 127),Z1046,Z1046⟩,⟨(R Z1974 u118 118),Z5516,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2910,Z6220,Z2910,Z2910⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4494 u100 100),Z7284,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1232,Z5242,Z1232,Z1232⟩,⟨Z2173,Z5622,Z2173,Z2173⟩,⟨Z3359,Z6604,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z554 28),Z4774,Z7584,(R u28 Z554 28)⟩,⟨(R Z1498 u94 94),(R Z5360 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2401,(R Z5725 u109 109),Z2401,Z2401⟩,⟨Z3647,Z6773,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4855,Z7791,(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1813 u100 100),Z5439,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2663,(R Z5839 u114 114),Z2663,Z2663⟩,⟨Z3880,Z6876,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,Z6900,(R u65 Z22 65)⟩,⟨Z895,(R Z4880 u109 109),Z895,Z895⟩,⟨Z1834,Z5461,Z1834,Z1834⟩,⟨(R Z2769 u118 118),Z5988,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z268,Z4330,Z7185,Z268⟩,⟨Z1108,(R Z5041 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5558 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6368,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,Z4603,Z7364,Z453⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5292 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,(R Z5653 u100 100),Z2220,Z2220⟩,⟨Z3430,Z6688,Z3430,Z3430⟩⟩,⟨⟨Z606,Z4799,Z7616,Z606⟩,⟨(R (R Z1605 u79 79) u127 127),Z5386,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5761 u109 109),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3719,Z6813,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,Z6965,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4937,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5480 u127 127),Z1897,Z1897⟩,⟨Z2830,Z6060,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),Z4380,Z7226,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5200 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R Z5585 u127 127),Z2054,Z2054⟩,⟨(R u121 Z3060 121),Z6448,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z485,(R Z4670 u127 127),Z7514,Z485⟩,⟨Z1386,Z5322,Z1386,Z1386⟩,⟨Z2246,(R (R Z5674 u100 100) u114 114),Z2246,Z2246⟩,⟨Z3519,Z6727,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4822,Z7659,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5405 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z5791 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3773,Z6837,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z87,Z4212,Z7062,Z87⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4960 u114 114),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1937,Z5499,Z1937,Z1937⟩,⟨(R Z2873 u127 127),Z6152,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4448 u114 114),Z7265,(R u7 Z337 7)⟩,⟨Z1197,(R Z5221 u127 127),Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R Z5609 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6520,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4743 u109 109),Z7557,Z519⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5347,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R Z2290 u100 100),(R (R Z5695 u100 100) u114 114),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3596,Z6755,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z795 80),(R Z4840 u100 100),Z7769,(R u80 Z795 80)⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨Z2640,(R Z5819 u109 109),Z2640,Z2640⟩,⟨Z3830,Z6862,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4286,Z7146,(R (R Z190 u84 84) u100 100)⟩,⟨Z1058,(R (R Z4996 u100 100) u114 114),Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R (R Z5524 u100 100) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6240,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,Z7291,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5247 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u122 122),(R Z5627 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3378,Z6624,Z3378,Z3378⟩⟩,⟨⟨Z561,Z4780,Z7597,Z561⟩,⟨Z1557,Z5368,Z1557,Z1557⟩,⟨Z2412,Z5735,Z2412,Z2412⟩,⟨Z3663,Z6794,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R Z4860 u109 109),Z7801,(R u1 Z817 1)⟩,⟨Z1817,(R Z5444 u100 100),Z1817,Z1817⟩,⟨Z2669,Z5847,Z2669,Z2669⟩,⟨Z3884,Z6881,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u109 109),Z6911,(R u65 Z26 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4885,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1838,Z5466,Z1838,Z1838⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6008,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z289,Z4342,Z7207,Z289⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5046 u114 114) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2024,(R Z5562 u109 109),Z2024,Z2024⟩,⟨Z3018,Z6392,Z3018,Z3018⟩⟩,⟨⟨Z462,(R Z4620 u127 127),Z7384,Z462⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5299 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2225,(R Z5658 u100 100),Z2225,Z2225⟩,⟨Z3446,Z6704,Z3446,Z3446⟩⟩,⟨⟨Z621,Z4803,Z7621,Z621⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5391 u109 109) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u80 Z2487 80),Z5770,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3735,Z6817,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4076 u100 100),Z6976,(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4942,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1909,(R Z5484 u109 109),Z1909,Z1909⟩,⟨Z2842,Z6084,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),Z4402,Z7241,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5204,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R (R Z5590 u100 100) u109 109),Z2071,Z2071⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6468,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z489,(R Z4684 u114 114),Z7519,Z489⟩,⟨(R Z1391 u92 92),Z5327,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2253,(R (R Z5679 u100 100) u127 127),Z2253,Z2253⟩,⟨Z3525,Z6737,Z3525,Z3525⟩⟩,⟨⟨Z685,Z4827,Z7701,Z685⟩,⟨Z1723,(R Z5411 u127 127),Z1723,Z1723⟩,⟨(R Z2556 u114 114),(R Z5796 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3782,Z6850,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,Z7088,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z993 20),(R Z4965 u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1957,(R Z5505 u127 127),Z1957,Z1957⟩,⟨Z2878,Z6180,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4466 u127 127),Z7269,(R u7 Z344 7)⟩,⟨Z1217,Z5231,Z1217,Z1217⟩,⟨(R Z2131 u109 109),Z5613,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3324,Z6572,Z3324,Z3324⟩⟩,⟨⟨(R Z540 u79 79),Z4747,Z7569,(R Z540 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5352 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5702 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,Z6759,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z799 80),(R Z4844 u100 100),Z7777,(R u80 Z799 80)⟩,⟨Z1787,(R Z5431 u100 100),Z1787,Z1787⟩,⟨Z2646,(R (R Z5824 u109 109) u114 114),Z2646,Z2646⟩,⟨Z3839,Z6867,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4296,Z7154,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R Z5013 u109 109),Z1073,Z1073⟩,⟨(R u7 Z1990 7),(R Z5529 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6260,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4540,Z7314,(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),Z5261,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u122 122),Z5633,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3385,Z6640,Z3385,Z3385⟩⟩,⟨⟨Z574,Z4786,Z7602,Z574⟩,⟨Z1569,Z5373,Z1569,Z1569⟩,⟨Z2425,(R (R Z5742 u114 114) u127 127),Z2425,Z2425⟩,⟨Z3689,Z6800,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),Z4864,Z7812,(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5448 u100 100) u114 114),Z1822,Z1822⟩,⟨(R u20 Z2685 20),(R Z5857 u114 114),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3976,Z6887,Z3976,Z3976⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39015 ok39015)
