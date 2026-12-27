import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s43402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712130743) (lf 8560262115688654241824) (lf 90117)) (node (lf 6862900449933387776138) (lf 981870490002604060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 6863008536317934354460) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288921) (lf 9150639026026098540640) (lf 6510288921) (lf 6510288921))) (node (node (lf 1269899) (lf 3326231) (lf 7969885249331675054128) (lf 1269899)) (node (lf 1008894837821505688) (lf 918834384642424843) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 47834057990211) (lf 7896161321232462676012) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709890961617) (lf 909801896485879816) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10805715081) (lf 3293511) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695816810634) (lf 1008923973335646294) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323595) (lf 9150620987438333214772) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032807) (lf 7453232280287582666764) (lf 8121032807) (lf 8121032807))) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 6715425574329711493144) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 8486511182484352008250) (lf 14295916739) (lf 14295916739)) (node (lf 16175194287) (lf 7305676347593705472022) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1138823) (lf 1007707) (lf 909835981346619428) (lf 1138823)) (node (lf 86322065875085) (lf 918828891312324652) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 8634031075386093895708) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117012018962530456) (lf 936825696159399948) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 112711552966797) (lf 3277089) (lf 8560262132181328658494) (lf 112711552966797)) (node (lf 1315079681447600162) (lf 1116992772206690358) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 7047159879) (lf 9150638997438796218412) (lf 7047159879) (lf 7047159879)) (node (lf 1859747) (lf 7453367386077380771848) (lf 1859747) (lf 1859747))) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 1053962168901124186) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7896161326730020814902) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261609034) (lf 7969885229540465754124) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482930) (lf 8264961083723387158552) (lf 1482930) (lf 1482930)) (node (lf 117112149942421) (lf 8855419052257054507084) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488242360368) (lf 8560199059796312801302) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 7453367402570055188518) (lf 2483134469)) (node (lf 2080595991) (lf 1116987274916986924) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 6715425585324827770924) (lf 4765294659) (lf 4765294659)) (node (lf 120410617757850) (lf 792727000757698602) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 647215) (lf 3309867) (lf 8560262138778398425162) (lf 647215)) (node (lf 8486322024707295297670) (lf 954875280517398604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 8855274923874838855732) (lf 58829174317131) (lf 58829174317131)) (node (lf 61029942616103) (lf 666609713080860684) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 83418980840614172431630340) (lf 3539291) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243495) (lf 1117015862219309152) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 8855419040162426601526) (lf 16040714439) (lf 16040714439)) (node (lf 1071985919098699946) (lf 7231844334202947633172) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 119307817394327) (lf 774702708119928856) (lf 119307817394327) (lf 119307817394327)) (node (lf 135801968320663) (lf 8634031073187070640152) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 8634058127770183745620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 8781442897289941483546) (lf 958563) (lf 958563)))) (node (node (node (lf 1237127) (lf 3162383) (lf 7453340383171314171946) (lf 1237127)) (node (lf 53328528777241) (lf 981883684142137396) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 8264961094718503436332) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690001951) (lf 7453115184498247565320) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7600842271574581133446) (lf 3506491) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831894059) (lf 981901273039798283) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478226456714) (lf 8043744285419708792884) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407143526599) (lf 5903651734897633214476) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136283269) (lf 3359083) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288702993) (lf 1117024658043895920) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579089) (lf 8855355991966666555450) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941677) (lf 8560181044298291658772) (lf 1941677) (lf 1941677))) (node (node (lf 32437673615379) (lf 1053925882802143243) (lf 32437673615379) (lf 32437673615379)) (node (lf 991257) (lf 8855491081263790243864) (lf 991257) (lf 991257)) (node (lf 5973401685) (lf 9150621006130030886998) (lf 5973401685) (lf 5973401685)) (node (lf 1859763) (lf 7969759139746015428640) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 155659) (lf 16577781975) (lf 909820588183601188) (lf 155659)) (node (lf 8043618172539877081226) (lf 1053928081825431563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124077) (lf 8486322014807327686684) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043093) (lf 9150666050922397696102) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 42334217707533) (lf 3277083) (lf 909823888060923952) (lf 42334217707533)) (node (lf 1335331) (lf 963870384875814966) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8855401020266358947884) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709823844560) (lf 7969741112153366380552) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 14027071633) (lf 3457353) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 1080981567373705302) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 7822257256844736544822) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016103) (lf 7453250294686092181516) (lf 16712016103) (lf 16712016103))) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 7896017195049270280216) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 8855491099955487916090) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 8781442895090918227990) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1335435) (lf 1711434936395595836) (lf 111056983244836) (lf 1335435)) (node (lf 121506840682637) (lf 981879282806915083) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 8486484144393913319452) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 936830094608564244) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 7527046286980976582794) (lf 3227941) (lf 7674755370644922777670) (lf 7527046286980976582794)) (node (lf 1368103) (lf 954865384912748602) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 7822239241346715402292) (lf 5436383241) (lf 5436383241)) (node (lf 15772442819) (lf 7969885227341442498568) (lf 15772442819) (lf 15772442819))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129754184655018) (lf 1080983766665396314) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449747535) (lf 8634031089679745056822) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176132714901618730) (lf 8560199054298754662412) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5972893719) (lf 3391869) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 9150404799263056248856) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 9150593979034708475980) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 7010483408616565243930) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7674755353052736733222) (lf 10000343173)) (node (lf 6375596055) (lf 837768495797583924) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 7896017206044386557996) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853149) (lf 936845487771353136) (lf 14832853149) (lf 14832853149))) (node (node (lf 1302673) (lf 3506477) (lf 1302673) (lf 1302673)) (node (lf 15637815433) (lf 1008918476045942860) (lf 15637815433) (lf 15637815433)) (node (lf 99740291179273090748661770) (lf 8043699249423435006004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118798886) (lf 7010429357724455305228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 1080990361923141643) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 8855446061760190873654) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742765) (lf 720657310548230164) (lf 7315742765) (lf 7315742765))) (node (node (lf 119307280490633) (lf 819738704393715736) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107986125593821334) (lf 8486466127796380549144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804250415303) (lf 8855473099850629562452) (lf 135804250415303) (lf 135804250415303)) (node (lf 974947) (lf 7453376403172240179226) (lf 974947) (lf 974947)))) (node (node (node (lf 1677860873) (lf 3293455) (lf 7969885246033140170794) (lf 1677860873)) (node (lf 6509830169) (lf 1035926879670681652) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 7527109346167288709164) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913153249393756454942) (lf 5903633718300100444168) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 3288473613) (lf 3277119) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267570048622602) (lf 1035944469373550603) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 8855401024664405458996) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 7453178237092054122508) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822230218758660702340) (lf 3506539) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 6641530511643681980440) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118928) (lf 8634031091878768312378) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856897103) (lf 8781559987581718446100) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 85232590831888008332066826) (lf 1116976279532273688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 6715389547731715719196) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 8486511200076538052698) (lf 66526963769431) (lf 66526963769431)) (node (lf 958549) (lf 7674701306558673305632) (lf 958549) (lf 958549))))) (node (node (node (node (lf 548883) (lf 8121147497) (lf 909823886718533668) (lf 548883)) (node (lf 15944730714125) (lf 1116978478555529244) (lf 15944730714125) (lf 15944730714125)) (node (lf 499741) (lf 7822257242551085383708) (lf 499741) (lf 499741)) (node (lf 136903762043033) (lf 972852294557827080) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 81000834017446539126980612) (lf 3391773) (lf 7453376422963449479230) (lf 81000834017446539126980612)) (node (lf 6644129827) (lf 1008906378532012043) (lf 6644129827) (lf 6644129827)) (node (lf 1035945575865442438) (lf 9150566939844758159404) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013430876934635680) (lf 7453250292487068925960) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 1117010364661170262) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 8855274924974350483510) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712081641) (lf 7453277316283856453644) (lf 16712081641) (lf 16712081641))) (node (node (lf 6715326495144419672198) (lf 3539315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 8633886957998994522136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 8043735291414593568844) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 8560145016600784257046) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597603) (lf 2015470) (lf 7010528451209908797478) (lf 1597603)) (node (lf 990879889489084556) (lf 1035922479140667403) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516145) (lf 8486511165991677591580) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 891797396467007514) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 385041) (lf 3227943) (lf 7969930297422576746566) (lf 385041)) (node (lf 10847144912193109417990) (lf 1035930175722176523) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7047159889) (lf 8486322028001467220020) (lf 7047159889) (lf 7047159889)) (node (lf 15906709701) (lf 909801897828368392) (lf 15906709701) (lf 15906709701))) (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 1035951066443415563) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 8265105215404137693238) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 6272586620770541846548) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972893717) (lf 3506557) (lf 5972893717) (lf 5972893717)) (node (lf 7986405415) (lf 9150422813661565763608) (lf 7986405415) (lf 7986405415)) (node (lf 990909030104334484) (lf 9150639015030982262860) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856689) (lf 909811792090529818) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 8781559997477323096102) (lf 13221666949)) (node (lf 12819112095) (lf 918833289358835764) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8633886968994110799916) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 936856482887630916) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433739) (lf 3244337) (lf 1433739) (lf 1433739)) (node (lf 15570616456) (lf 1053954472319729740) (lf 15570616456) (lf 15570616456)) (node (lf 129206509478091) (lf 8855355988668131672116) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407277777123) (lf 7674512144379207122956) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 1117019160754192486) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 9150620988537844842550) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 7305676346494193844244) (lf 16175177963) (lf 16175177963))) (node (node (lf 972865490711134356) (lf 954846692946640920) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691421721) (lf 8634058094784834912280) (lf 3691421721) (lf 3691421721)) (node (lf 1108004270019068102) (lf 9150666041026793046100) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1007699) (lf 909811793433018394) (lf 1007699) (lf 1007699)))) (node (node (node (lf 10268844169) (lf 3227925) (lf 909820589526040618) (lf 10268844169)) (node (lf 123705863954589) (lf 1053941278180196404) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 9150422824656682041388) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 7674521149379438624776) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957257) (lf 3440961) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 1080980467862077524) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710733) (lf 8855419039062914973748) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266394278) (lf 7231844329804901122060) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 30238650343447) (lf 3260783) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 9150287705672744402968) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 13503521126143666798638) (lf 7674566193072293806102) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120407194837147) (lf 774704907143184412) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550600218) (lf 6715425576528734748700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 8634112174264247173210) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 7969885240535582031904) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1138821) (lf 16712122584) (lf 909831583300042788) (lf 1138821)) (node (lf 10478020865789331144716) (lf 819749699509993516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 9150422815860589019164) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 720652914447876108) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 112711552868493) (lf 3522845) (lf 909831584642318398) (lf 112711552868493)) (node (lf 15235113123) (lf 1053942377691824182) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 8634112148975479734316) (lf 4765294601) (lf 4765294601)) (node (lf 6913024035) (lf 7453277314084833198088) (lf 6913024035) (lf 6913024035))) (node (node (lf 10403094675) (lf 3391821) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416805) (lf 1035947767908483083) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 8486421108292781178934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 7453340366678639755276) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551422750854) (lf 3424633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074917) (lf 7527091320773662916632) (lf 4094074917) (lf 4094074917)) (node (lf 12544308434414017740820) (lf 8855401037858544992332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129454063665) (lf 8560181045397803286550) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1409359877) (lf 16510730430) (lf 7305766428382346068006) (lf 1409359877)) (node (lf 2214846491) (lf 1080958476085461003) (lf 2214846491) (lf 2214846491)) (node (lf 4094042145) (lf 9150620974244193681436) (lf 4094042145) (lf 4094042145)) (node (lf 120960977617098) (lf 792721503602212896) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 647179) (lf 3162411) (lf 1044943972181196870) (lf 647179)) (node (lf 12282355879) (lf 1080966174479351866) (lf 12282355879) (lf 12282355879)) (node (lf 12101532535098593296452) (lf 7822257255745224917044) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15839543492) (lf 8560262102494514708488) (lf 15839543492) (lf 15839543492))) (node (node (lf 46732801187861) (lf 3391835) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 1080987063388209163) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 9150548930943806783542) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 7674539170375017906196) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 88520954929301) (lf 126452897726475) (lf 88520954929301) (lf 88520954929301)) (node (lf 100617327796375) (lf 9150503878454858579992) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 8486466160781729382484) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587504) (lf 7453250302382673575962) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 188423) (lf 3178765) (lf 7453277332776530870314) (lf 188423)) (node (lf 1318945) (lf 963869285364187188) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 7527091331768779194412) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 972891876976427088) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 32438747504683) (lf 1117004865827602443) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509461699) (lf 8486457135990288580660) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407277777095) (lf 8781316788803793485836) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 1117021359509012586) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 7822338323837052616762) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974509) (lf 7453340371076686266388) (lf 1974509) (lf 1974509))) (node (node (lf 1269787) (lf 981868287690473483) (lf 1269787) (lf 1269787)) (node (lf 8120623129) (lf 8855446045267516456984) (lf 8120623129) (lf 8120623129)) (node (lf 1108004270018969750) (lf 9150566962934502342742) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023651) (lf 909815090625413152) (lf 2023651) (lf 2023651)))) (node (node (node (lf 221195) (lf 3211543) (lf 8560262121186212380714) (lf 221195)) (node (lf 123705863938193) (lf 1116991672695062580) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8486421102795223040044) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315872) (lf 7453178234893030866952) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9731940489) (lf 3162439) (lf 9731940489) (lf 9731940489)) (node (lf 129204361715875) (lf 1117009265149542484) (lf 129204361715875) (lf 129204361715875)) (node (lf 12249124497688531386380) (lf 8855446060660679245876) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9076870067985174806694) (lf 855760899175383052) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517438318590189256710) (lf 3375473) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 7895981166252251250712) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8486484160886587736122) (lf 6107619411) (lf 6107619411)) (node (lf 16175194347) (lf 7453232285785140805654) (lf 16175194347) (lf 16175194347))) (node (node (lf 102815008776339) (lf 837755301926486044) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 8486313007608072929308) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 9150639022727563657306) (lf 8120901717) (lf 8120901717)) (node (lf 7986667575) (lf 909815091967901728) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 155653) (lf 2023655) (lf 909818389160312868) (lf 155653)) (node (lf 8043492070650799079562) (lf 1008892087766876188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 7822239228152575868956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769369) (lf 9150666047623862812768) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1400971) (lf 3162395) (lf 8781541988576371720240) (lf 1400971)) (node (lf 1008894837821505680) (lf 918834388870463542) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151012419) (lf 8265096202707324796972) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709890961569) (lf 972852292208590856) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11879456905) (lf 3342663) (lf 11879456905) (lf 11879456905)) (node (lf 8633913990596238000266) (lf 1008923973604081750) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 8855491096656953032756) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121098345) (lf 6494019602851450667020) (lf 8121098345) (lf 8121098345))) (node (node (lf 100615582834835) (lf 3506545) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 6862999526919656341528) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 9150593969139103825978) (lf 14295916691) (lf 14295916691)) (node (lf 16040943847) (lf 7453250300183650320406) (lf 16040943847) (lf 16040943847)))) (node (node (node (lf 1204359) (lf 1007675) (lf 972886377069330468) (lf 1204359)) (node (lf 121506572230797) (lf 954857684640038923) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 9150539909450900865052) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454570648) (lf 936825696562053132) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 6346382602072256233604) (lf 3326241) (lf 7674737355146901635140) (lf 6346382602072256233604)) (node (lf 1315075282931302404) (lf 1116992771199516683) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5973270537) (lf 9150666019036560490540) (lf 5973270537) (lf 5973270537)) (node (lf 15772475619) (lf 7674728314962298044424) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 130303739125901) (lf 1080983764853276679) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 8043735279319965663286) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609002) (lf 7674755338759085572108) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214797335) (lf 3187075) (lf 2214797335) (lf 2214797335)) (node (lf 12148162708) (lf 8486322012608304431128) (lf 12148162708) (lf 12148162708)) (node (lf 121510599237829) (lf 9150566957436944203852) (lf 121510599237829) (lf 121510599237829)) (node (lf 13577312604388730732592) (lf 8781559988681230073878) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 7969876236634862157862) (lf 4630618117)) (node (lf 4228112411) (lf 819754097288069172) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 6862999537914772619308) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 909820591069544490) (lf 15101305051) (lf 15101305051))) (node (node (lf 81605370723245044590002182) (lf 3375405) (lf 8781695125257353756746) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 981896874993221643) (lf 11879637129) (lf 11879637129)) (node (lf 58829040083011) (lf 9150422829054728552500) (lf 58829040083011) (lf 58829040083011)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 86321931657363) (lf 3162463) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 1053968763756265483) (lf 7449468967) (lf 7449468967)) (node (lf 1071971074416656582) (lf 9150566945342316298294) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1941613) (lf 7453205263087864905748) (lf 1941613) (lf 1941613))) (node (node (lf 119307280507017) (lf 810731504870522904) (lf 119307280507017) (lf 119307280507017)) (node (lf 855784546461073558) (lf 9150539907251877609496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511405016791359471638) (lf 8855419056655101018196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958547) (lf 7453340374375221149722) (lf 958547) (lf 958547)))) (node (node (node (lf 1368199) (lf 3211535) (lf 8560145027595900534826) (lf 1368199)) (node (lf 53328528777233) (lf 1008905281637974068) (lf 53328528777233) (lf 53328528777233)) (node (lf 5704884293) (lf 8633895976193365557292) (lf 5704884293) (lf 5704884293)) (node (lf 52232909938767) (lf 7674476113383164837896) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 981901276328181844) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058123378647646346) (lf 8265105214304626065460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407143526567) (lf 6272586616372495335436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6641530511650192507012) (lf 3391851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703085) (lf 1117024657037197323) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353681) (lf 9150503897146556252218) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906480301) (lf 7674755343157132083220) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738740763) (lf 1053925885017407512) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405189058061565976) (lf 9150638986443679940632) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 66526426882133) (lf 8855491115348650704982) (lf 66526426882133) (lf 66526426882133)) (node (lf 1728691) (lf 7453277327278972731424) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 286731) (lf 16577781943) (lf 972870983906312228) (lf 286731)) (node (lf 1286173) (lf 1053928084040663068) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 8633895967397272535068) (lf 4094124061) (lf 4094124061)) (node (lf 119311441764505) (lf 9150666053121420951658) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42334217805837) (lf 3293467) (lf 8781560002974881234992) (lf 42334217805837)) (node (lf 2617548835) (lf 981884783385329718) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 9150548925446248644652) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709823844512) (lf 6494019600652427411464) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 14027202705) (lf 3490121) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131661) (lf 1080981567642140758) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 8043618185729653817398) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908967) (lf 7969759128750899150860) (lf 1908967) (lf 1908967))) (node (node (lf 118209782161559) (lf 3424627) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 8043591147639215128600) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 9150639005135377612858) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 7305766419586253045782) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597579) (lf 1941725) (lf 1044946171204288548) (lf 1597579)) (node (lf 121506572181645) (lf 981879286095626284) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 8634058096983858167836) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844703002698) (lf 972858891627593748) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 7527046286980775231620) (lf 3309861) (lf 7969903275824812474438) (lf 7527046286980775231620)) (node (lf 10846928735012479320070) (lf 981886982408585274) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047159877) (lf 7896026217641687826484) (lf 7047159877) (lf 7047159877)) (node (lf 15772442787) (lf 8560181037701221892104) (lf 15772442787) (lf 15772442787))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 1062946280693907596) (lf 1117012563415990362) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8855392018564662329398) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245323) (lf 7969930265536739541004) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214797333) (lf 3416479) (lf 2214797333) (lf 2214797333)) (node (lf 4228309031) (lf 8043618169236979400728) (lf 4228309031) (lf 4228309031)) (node (lf 990910679573217476) (lf 8855473095452583051340) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192074417) (lf 7231844337501482516506) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 7969903258232626429990) (lf 13221568645)) (node (lf 6375858207) (lf 837768496066019380) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8043591158634331406380) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 909831586185822270) (lf 15101305045) (lf 15101305045))) (node (node (lf 1433745) (lf 3522861) (lf 1433745) (lf 1433745)) (node (lf 11812520072) (lf 1035940071326973963) (lf 11812520072) (lf 11812520072)) (node (lf 99740291233317385855918090) (lf 8265060178308352278580) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 108203214755541699262988326) (lf 7231790286609372577804) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 1080990363735162982) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194637) (lf 909808493555646484) (lf 7584194637) (lf 7584194637))) (node (node (lf 119307817394313) (lf 837753102903230488) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220062870) (lf 8855401009271242670104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 9150621005030519259220) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 8560181047596826542106) (lf 974931) (lf 974931)))) (node (node (node (lf 9739988966106397196292) (lf 3326223) (lf 8560181056392919564330) (lf 9739988966106397196292)) (node (lf 6509830161) (lf 1053941275965161479) (lf 6509830161) (lf 6509830161)) (node (lf 13758931139) (lf 7822257251347178405932) (lf 13758931139) (lf 13758931139)) (node (lf 12913153249393488019486) (lf 6272568599774962565128) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 5435957261) (lf 3309887) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532266470469812234) (lf 1035944471856726100) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388921869) (lf 9150548929844295155764) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 7969687071156861091852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957683957892) (lf 3539307) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 6715317487938654404632) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 8855392020763685584954) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856897071) (lf 7969930269934786052116) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85232590957989897477251082) (lf 1116976278524854283) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 6862963500321660567580) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348761) (lf 8634085152666482901082) (lf 53332287348761) (lf 53332287348761)) (node (lf 958517) (lf 7453367399271520305184) (lf 958517) (lf 958517))))) (node (node (node (node (lf 548899) (lf 8121032793) (lf 972874282441244708) (lf 548899)) (node (lf 18143888187405) (lf 1116978477548142603) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 8043618171436002656284) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930389) (lf 666609718516678668) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 112709673787525) (lf 3440925) (lf 7969885257028256448574) (lf 112709673787525)) (node (lf 11476983971) (lf 1035927978913873974) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8634085127377715462188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 7674611221371986198536) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (node (lf 59926403964965) (lf 1008926169741606923) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 9150422830154240180278) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974505) (lf 7969786150348663422988) (lf 1974505) (lf 1974505))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 8855247886883911794712) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 7453367393773962166294) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 7158066364012550996100) (lf 16510730430) (lf 7453250308979743342630) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 1035922481624170540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516129) (lf 8855446047466539712540) (lf 516129) (lf 516129)) (node (lf 121510733439131) (lf 909811794976522266) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 647185) (lf 3260711) (lf 8560226107782356140102) (lf 647185)) (node (lf 88859811120685952352403462) (lf 1053944574500093963) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352457) (lf 8633895980591412068404) (lf 5973352457) (lf 5973352457)) (node (lf 129757943185604) (lf 8781559980984648679432) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 46731190542357) (lf 3424599) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 1035951068926492768) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8486466144289054965814) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 7010456383720266088468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214797321) (lf 3539325) (lf 2214797321) (lf 2214797321)) (node (lf 34638307581975) (lf 7896125281440327368728) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573102740) (lf 9150666036628746534988) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507057660081) (lf 7453232287984164061210) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 882786900221427845) (lf 3227913) (lf 7969930279830390702118) (lf 882786900221427845)) (node (lf 10671579287) (lf 954862086109429812) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8855247897879028072492) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 936857581996605510) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695883) (lf 3424565) (lf 1695883) (lf 1695883)) (node (lf 127555161342088) (lf 1080976069815566412) (lf 127555161342088) (lf 127555161342088)) (node (lf 120410282221763) (lf 9150503893848021368884) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643271) (lf 7969660049559096819724) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 1080992562489983082) (lf 16040452267) (lf 16040452267)) (node (lf 7584096337) (lf 8855491097756464660534) (lf 7584096337) (lf 7584096337)) (node (lf 1941739) (lf 7453250299084138692628) (lf 1941739) (lf 1941739))) (node (node (lf 972861642219094152) (lf 954846689523597323) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120623157) (lf 8855419023669752184856) (lf 8120623157) (lf 8120623157)) (node (lf 972895731106496662) (lf 8486484176279750525014) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 811091) (lf 8560199061995336056858) (lf 811091) (lf 811091)))) (node (node (node (lf 684626317392527492) (lf 3277077) (lf 8560199070791429079082) (lf 684626317392527492)) (node (lf 123705863954585) (lf 1080962875676033076) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931077) (lf 7822338316140471222316) (lf 13758931077) (lf 13758931077)) (node (lf 53332690018337) (lf 7969669054559328321544) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288604689) (lf 3522881) (lf 3288604689) (lf 3288604689)) (node (lf 129204227498147) (lf 1080980468130512980) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162629) (lf 9150566944242804670516) (lf 59928820162629) (lf 59928820162629)) (node (lf 8781695141208057757862) (lf 7453205258689818394636) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686353) (lf 6641602569237720039448) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 8855401027962940342330) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143398363182) (lf 7969714098252183502870) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 102814874558611) (lf 810733703893778460) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178115550791936065562) (lf 6862999529118679597084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288981) (lf 8855473103149164445786) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 8560181050895361425440) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204357) (lf 136905708339416) (lf 972881979022753828) (lf 1204357)) (node (lf 10478020867438799912972) (lf 837764092583575563) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228341815) (lf 8855355975473992138780) (lf 4228341815) (lf 4228341815)) (node (lf 1117015867454570708) (lf 792710508083281932) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 95118293049477) (lf 3178785) (lf 8560199081786545356862) (lf 95118293049477)) (node (lf 1017911383730471075) (lf 1080963975187660854) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 5973352519) (lf 8855473077860397006892) (lf 5973352519) (lf 5973352519)) (node (lf 1892579) (lf 7969786148149640167432) (lf 1892579) (lf 1892579))) (node (node (lf 12013707411) (lf 3440973) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307651620) (lf 1035947770391609434) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 8633995060882726027318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030211084363) (lf 8560145011103226118156) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 4094074901) (lf 7822239225953552613400) (lf 4094074901) (lf 4094074901)) (node (lf 12544308436063486509076) (lf 9150548943038434689100) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13577312605488510992464) (lf 7674755344256643710998) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 7453340380972290916390) (lf 2483101701)) (node (lf 2214846487) (lf 1080958477897957420) (lf 2214846487) (lf 2214846487)) (node (lf 401441) (lf 8855491083462813499420) (lf 401441) (lf 401441)) (node (lf 120960977617050) (lf 972865488294707232) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 385031) (lf 3195179) (lf 8781695123058330501190) (lf 385031)) (node (lf 15503581351) (lf 1116994971229945914) (lf 15503581351) (lf 15503581351)) (node (lf 12101532535098593296392) (lf 8264979113515059462196) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15839592644) (lf 5534689831825006821388) (lf 15839592644) (lf 15839592644))) (node (node (lf 46732801122309) (lf 3440987) (lf 46732801122309) (lf 46732801122309)) (node (lf 3154468903) (lf 1080987065200279648) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8265123229802647207990) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458690218) (lf 7969687075554907602964) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 84122774184073) (lf 136348770959367) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 7896161310237346398232) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 8634040113371674230868) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085498367919390896) (lf 7674611231267590848538) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 319495) (lf 3195149) (lf 7969786166841337839658) (lf 319495)) (node (lf 6509830175) (lf 963869282075574283) (lf 6509830175) (lf 6509830175)) (node (lf 15235375299) (lf 7822239236948668891180) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034767) (lf 1044953869060997208) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 58827026571307) (lf 1117004867103031372) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314768067) (lf 8634031088580233429044) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777063) (lf 7231799293808627335180) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516339626117) (lf 3424615) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 1117021358502264843) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 7896125300132025040954) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 7453367392674450538516) (lf 16175177933) (lf 16175177933))) (node (node (lf 32437673631771) (lf 981868290979348504) (lf 32437673631771) (lf 32437673631771)) (node (lf 434201) (lf 9150593950447406153752) (lf 434201) (lf 434201)) (node (lf 1108003719927611542) (lf 8855446079352376918102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 7453232291282698944544) (lf 2023635) (lf 2023635)))) (node (node (node (lf 352267) (lf 3227927) (lf 7453340386469849055280) (lf 352267)) (node (lf 123705863905425) (lf 1116991671687872523) (lf 123705863905425) (lf 123705863905425)) (node (lf 6912794691) (lf 8633995055385167888428) (lf 6912794691) (lf 6912794691)) (node (lf 1585320401457250336) (lf 7453205256490795139080) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10805715085) (lf 3211591) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 981902375571374166) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124496039062568972) (lf 9150593965840568942644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1908841) (lf 909804095509135372) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3408241) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 8633850929201975492632) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 8634058113476532584506) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 7969741119849947774998) (lf 16175194343) (lf 16175194343))) (node (node (lf 120407194820755) (lf 918820095219302428) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155454634) (lf 8633886960198017777692) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973385241) (lf 9150666044325327929434) (lf 5973385241) (lf 5973385241)) (node (lf 2040055) (lf 8781559994178788212768) (lf 2040055) (lf 2040055)))))) (node (node (node (node (node (lf 286725) (lf 2023639) (lf 855777391849848868) (lf 286725)) (node (lf 8043618172539944263818) (lf 1035913683047514123) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499771) (lf 8043600157037493141532) (lf 499771) (lf 499771)) (node (lf 8120901657) (lf 8855491124144743727206) (lf 8120901657) (lf 8120901657))) (node (node (lf 1663115) (lf 3195163) (lf 7674755358550294872112) (lf 1663115)) (node (lf 1008894837821472912) (lf 954863185621057590) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687948871) (lf 8855392013067104190508) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 7010510420318724866056) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14026940553) (lf 3408201) (lf 14026940553) (lf 14026940553)) (node (lf 8633913991695749628042) (lf 1035945568885194763) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849541) (lf 9150639001836842729524) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098150) (lf 7010528436916257636364) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 118207768879251) (lf 3539313) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 7527082313574408159256) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 8855473085556978401338) (lf 14698602707) (lf 14698602707)) (node (lf 16040943823) (lf 7453277321781414592534) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1335431) (lf 1007725) (lf 936859778536783908) (lf 1335431)) (node (lf 88521223348365) (lf 954857688331354156) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325111) (lf 8855401011470265925660) (lf 12819325111) (lf 12819325111)) (node (lf 1117015867454554264) (lf 972854493581082636) (lf 1117015867454554264) (lf 1117015867454554264))) (node (node (lf 7526974222789667537028) (lf 3178789) (lf 7674755369545411149892) (lf 7526974222789667537028)) (node (lf 1315079680977813508) (lf 1116992772475125814) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7047012361) (lf 6863008549512073887796) (lf 7047012361) (lf 7047012361)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 130304007577741) (lf 1080983766396960858) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 8265096208204882935862) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261412394) (lf 7969903243938975268876) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1677910025) (lf 3219847) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 8633895965198249279512) (lf 12148162708) (lf 12148162708)) (node (lf 121510599237781) (lf 8634085144969901506636) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107217) (lf 7969930271034297679894) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2483200005) (lf 3260675) (lf 7453376409769309945894) (lf 2483200005)) (node (lf 6375596059) (lf 819754091852234763) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 7527082324569524437036) (lf 6644342851) (lf 6644342851)) (node (lf 14832853205) (lf 909820591472197674) (lf 14832853205) (lf 14832853205))) (node (node (lf 1187979) (lf 3391789) (lf 8560262142076933308496) (lf 1187979)) (node (lf 15637815463) (lf 981896878281670732) (lf 15637815463) (lf 15637815463)) (node (lf 58829979623499) (lf 7822338320538517733428) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516071190675) (lf 3211615) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 1053968765970890854) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8486511180285328752694) (lf 1712209) (lf 1712209)) (node (lf 7584194667) (lf 7674566191972782178324) (lf 7584194667) (lf 7584194667))) (node (node (lf 88520954912905) (lf 810731505138958360) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 8043744270026546003992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748167) (lf 9150566961834990714964) (lf 119311441748167) (lf 119311441748167)) (node (lf 958515) (lf 7969849208440028119066) (lf 958515) (lf 958515)))) (node (node (node (lf 1630343) (lf 3244303) (lf 7453367404769078444074) (lf 1630343)) (node (lf 6509830173) (lf 1008905281906409524) (lf 6509830173) (lf 6509830173)) (node (lf 5704818693) (lf 8855256905078282829868) (lf 5704818693) (lf 5704818693)) (node (lf 52232909938719) (lf 7969624018563054534664) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1140957193) (lf 3211583) (lf 1140957193) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 1008922873824018516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 8486466143189543338036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7822122132367603810436) (lf 3441003) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126800) (lf 1117024658312331376) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670284) (lf 7896161328929044070458) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1957999) (lf 7969903248337021779988) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707987) (lf 1080947482513244184) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9150666008041444212760) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 9150639020528540401750) (lf 48934106603545) (lf 48934106603545)) (node (lf 135255098540210) (lf 8781442900588476366880) (lf 135255098540210) (lf 135255098540210))))) (node (node (node (node (lf 548875) (lf 16577650871) (lf 1044928579017981988) (lf 548875)) (node (lf 18143888236565) (lf 1080949681536499740) (lf 18143888236565) (lf 18143888236565)) (node (lf 499765) (lf 8855256896282189807644) (lf 499765) (lf 499765)) (node (lf 136904298930391) (lf 882780302010253320) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 80999653353768227677749252) (lf 3326235) (lf 7969930285327948841008) (lf 80999653353768227677749252)) (node (lf 2885984291) (lf 981884783653765174) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 8486484153190006341676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709823778976) (lf 7010528434717234380808) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 7674638256168252833928) (lf 3195211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59926672416811) (lf 1117010364392734806) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724033677) (lf 8264979114614571089974) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 8560054939110678544396) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782145171) (lf 3473779) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 8264952076524132401176) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 9150666026733141884986) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 7453340372176197894166) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1335443) (lf 1933532) (lf 972891874627551268) (lf 1335443)) (node (lf 720662262378037388) (lf 1008900880973791243) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292319) (lf 8855419025868775440412) (lf 12819292319) (lf 12819292319)) (node (lf 12765696389844703002650) (lf 909809595953266710) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 139275) (lf 3162407) (lf 8560199086184591867974) (lf 139275)) (node (lf 10847144907794593103878) (lf 981886982677020730) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973254153) (lf 8043600170231632674868) (lf 5973254153) (lf 5973254153)) (node (lf 15906709731) (lf 7674755336560062316552) (lf 15906709731) (lf 15906709731))) (node (node (lf 15944596496403) (lf 3539285) (lf 15944596496403) (lf 15944596496403)) (node (lf 129753983303820) (lf 1117012562409111563) (lf 129753983303820) (lf 129753983303820)) (node (lf 6375989323) (lf 9150539923744552026166) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245291) (lf 7453160227091591118868) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1677893641) (lf 3441021) (lf 1677893641) (lf 1677893641)) (node (lf 4228309015) (lf 8633913979596758794264) (lf 4228309015) (lf 4228309015)) (node (lf 990910679573217428) (lf 9150621000632472748108) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507191877809) (lf 7453205266386399789082) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 909818390502785062) (lf 10000375941)) (node (lf 10805829787) (lf 918833289090400308) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8264952087519248678956) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 909831586588475454) (lf 15101305037) (lf 15101305037))) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 15570698406) (lf 1035940073810214988) (lf 15570698406) (lf 15570698406)) (node (lf 99740291233317385788735498) (lf 8486421107193269551156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563847118569510) (lf 7305577262904345001996) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 1117019160485757030) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 8634112154473037873206) (lf 6510223437) (lf 6510223437)) (node (lf 7584194605) (lf 7453232284685629177876) (lf 7584194605) (lf 7584194605))) (node (node (lf 720660063086346376) (lf 918817891967762443) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653868811560468630) (lf 9150548914451132366872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 8855491114249139077204) (lf 135804250415255) (lf 135804250415255)) (node (lf 974899) (lf 7674755346455666966554) (lf 974899) (lf 974899)))) (node (node (node (lf 9731907717) (lf 3178773) (lf 7674755355251759988778) (lf 9731907717)) (node (lf 87046200935750735069642768) (lf 1053941277911760948) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295802051) (lf 8633913990591875072044) (lf 14295802051) (lf 14295802051)) (node (lf 12913148743045081579550) (lf 7010438362724686807048) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 2214731785) (lf 3350935) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 1053958868151468043) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 8265123228703135580212) (lf 59928551710789) (lf 59928551710789)) (node (lf 135805189808295) (lf 6272613637970259607564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7822230220957885309060) (lf 3162479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686289) (lf 8486204919017992585240) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670224) (lf 9150539925943575281722) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 61030076833839) (lf 7453178242589612261398) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590957989897410068490) (lf 1116976279800709144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665770) (lf 7822194192156302082076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901719) (lf 8855446081551400173658) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 7969876233336327274528) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543863466164312) (lf 1044931877552914468) (lf 77978150488493595035746308)) (node (lf 10478020867438799962132) (lf 1116978478823964700) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094074909) (lf 8633913981795782049820) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493337) (lf 666609718919331852) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 95118293082253) (lf 3473693) (lf 7674755366246876266558) (lf 95118293082253)) (node (lf 12013854883) (lf 1035927976698888203) (lf 12013854883) (lf 12013854883)) (node (lf 5436399685) (lf 8855446056262632734764) (lf 5436399685) (lf 5436399685)) (node (lf 7181492323) (lf 765686709752250376) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 59926403964941) (lf 1008926172627337306) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 8043699250522946633782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040041) (lf 8560081960708442816524) (lf 2040041) (lf 2040041))) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187621) (lf 9150395792063801491480) (lf 3557187621) (lf 3557187621)) (node (lf 12544308436063486623812) (lf 8855392030659290234956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 62129856913457) (lf 7674728322658879438870) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1089541) (lf 2015422) (lf 7453277330577507614758) (lf 1089541)) (node (lf 990879889489035404) (lf 1053936880133685292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228259873) (lf 9150593952646429409308) (lf 4228259873) (lf 4228259873)) (node (lf 121510733373595) (lf 909811795379175450) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 253963) (lf 3309863) (lf 972886377472131142) (lf 253963)) (node (lf 12282290339) (lf 1053944576715079738) (lf 12282290339) (lf 12282290339)) (node (lf 7047094281) (lf 8855256909476329340980) (lf 7047094281) (lf 7047094281)) (node (lf 15839592674) (lf 7969930263337716285448) (lf 15839592674) (lf 15839592674))) (node (node (lf 46732801155093) (lf 3490135) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 1053965465221333003) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8634040096878999814198) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 7231817312605183361044) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5972959257) (lf 3383707) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 8265060162915189489688) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 6494019610548032061466) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1105927) (lf 3260681) (lf 7010555475006696325162) (lf 1105927)) (node (lf 12819095707) (lf 954862082686615563) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 9150395803058917769260) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 972886379418288198) (lf 14832738461) (lf 14832738461))) (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 15570698376) (lf 1080976068271767563) (lf 15570698376) (lf 15570698376)) (node (lf 129206375243971) (lf 7896161325630509187124) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608643239) (lf 666609716973174796) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 99516071190661) (lf 3514795) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 1080992560946429963) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 9150639002936354357302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906726093) (lf 7453277320681902964756) (lf 15906726093) (lf 15906726093))) (node (node (lf 972865490711134344) (lf 963853892201398296) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 450585) (lf 9150566928849641881624) (lf 450585) (lf 450585)) (node (lf 1108004270019068054) (lf 8634058128869695373398) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 811059) (lf 8781559990880253329434) (lf 811059) (lf 811059)))) (node (node (node (lf 1138699) (lf 3293461) (lf 8781559999676346351658) (lf 1138699)) (node (lf 88521223381137) (lf 1080962874132037643) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295801989) (lf 7896125292435443646508) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 8559964864919107715080) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5436088337) (lf 3547567) (lf 5436088337) (lf 5436088337)) (node (lf 129205167038635) (lf 1117009264881107028) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 8486511179185817124916) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 7674566187574735667212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 6715389545532692463640) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 9150548933142830039098) (lf 6107603027) (lf 6107603027)) (node (lf 13503516619794991923246) (lf 8560009908611962896406) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120407060603027) (lf 810733704162213916) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 7822230220953321111580) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 9150621008329054142554) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 7674755349754201849888) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1335429) (lf 16712007896) (lf 1044939574134423588) (lf 1335429)) (node (lf 88521223397525) (lf 837764098019508268) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341807) (lf 9150503880653881835548) (lf 4228341807) (lf 4228341807)) (node (lf 1008925627905638552) (lf 792710508485935116) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112710479093893) (lf 3211553) (lf 8781560010671462629438) (lf 112710479093893)) (node (lf 29140078338053) (lf 1080963975456096310) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047094343) (lf 9150620983040286703660) (lf 7047094343) (lf 7047094343)) (node (lf 1925347) (lf 7453340364479616499720) (lf 1925347) (lf 1925347))) (node (node (lf 14161191059) (lf 3457357) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238059478307651596) (lf 1053962168632688730) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 8855355989767643299894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930564976683) (lf 7453367388276404027404) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 7896026202248525037592) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530437) (lf 8486484170782192386124) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488510992432) (lf 7969903249436533407766) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7969849215037097885734) (lf 4630585349)) (node (lf 4228128799) (lf 1116987274648551468) (lf 4228128799) (lf 4228128799)) (node (lf 1441185969645944864) (lf 9150638988642703196188) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 120960977551514) (lf 972865488697360416) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 385055) (lf 3244331) (lf 7969930299621600002122) (lf 385055)) (node (lf 15503646887) (lf 1116994970222805003) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098593280008) (lf 8486340042399976734772) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3473755) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 1117015861950873696) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 8486484158687564480566) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458493610) (lf 6272613642368306118676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280507029) (lf 702645114081869848) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 8265096191712208519192) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 8855401042256591503444) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085497268139327664) (lf 765696605356900378) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 581639) (lf 3244301) (lf 8560081977201117233194) (lf 581639)) (node (lf 18143888220177) (lf 963869285632622644) (lf 18143888220177) (lf 18143888220177)) (node (lf 8338874188302428700867) (lf 7896026213243641315372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034719) (lf 5460866824533992112136) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 58826892337187) (lf 963886874261880843) (lf 58826892337187) (lf 58826892337187)) (node (lf 8043708269824413548682) (lf 8855392017465150701620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288199) (lf 7453160222693544607756) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 117108525670533) (lf 3457383) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719405) (lf 1117021359777448042) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 8265060181606887161914) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 7453376399873705295892) (lf 16175177901) (lf 16175177901))) (node (node (lf 32437539397651) (lf 1008889888475185176) (lf 32437539397651) (lf 32437539397651)) (node (lf 991285) (lf 8855473066865280729112) (lf 991285) (lf 991285)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 6494019613846566944800) (lf 2023603) (lf 2023603)))) (node (node (node (lf 614411) (lf 3277079) (lf 7453367408067613327408) (lf 614411)) (node (lf 725166411895472272) (lf 1116991672963498036) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6912860231) (lf 8855355984270085161004) (lf 6912860231) (lf 6912860231)) (node (lf 12986944728738332016672) (lf 7674566185375712411656) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11879456909) (lf 3227975) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 981902372551442443) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531337228) (lf 8634112153373526245428) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66528037642343) (lf 972854491231846412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517546408279848181766) (lf 3441009) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 8855211858086892765208) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 8855419042361449857082) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 6494019608349008805910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073901723) (lf 954848892238331932) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454618) (lf 8855247889082935050268) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426865689) (lf 9150621011627589025888) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 7969930276531855818784) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 548869) (lf 2023607) (lf 891806189405683748) (lf 548869)) (node (lf 8043618171440365453450) (lf 1035913685531148316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124085) (lf 8264961085922410414108) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509781) (lf 9150639029324633423974) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1155085) (lf 3244315) (lf 7969903263730184568880) (lf 1155085)) (node (lf 1008894837687255184) (lf 954863185889493046) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821735768159698950) (lf 9150539918246993887276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709622460577) (lf 7453232278088559411208) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879587985) (lf 3424585) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 1053959967663112203) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9150666023434607001652) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 7305676342096147333132) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985504407) (lf 3359091) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 7822230218754297856024) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 9150620990736868098106) (lf 14430134467) (lf 14430134467)) (node (lf 16040943791) (lf 8560081966206000955414) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1204363) (lf 892989) (lf 972888576092618788) (lf 1204363)) (node (lf 121506840682645) (lf 963864887586111532) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325103) (lf 9150548916650155622428) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 1044912087619141644) (lf 1794139) (lf 1794139))) (node (node (lf 7527046280383705464964) (lf 3195173) (lf 7969930296323065118788) (lf 7527046280383705464964)) (node (lf 1315079681447600132) (lf 918836587893719098) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7047094341) (lf 7527091336166825705524) (lf 7047094341) (lf 7047094341)) (node (lf 15504007331) (lf 7674737322161552801800) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 96768634470540) (lf 1080983764853276683) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376005711) (lf 8486457137089800208438) (lf 6376005711) (lf 6376005711)) (node (lf 109412288167125515646877738) (lf 909804096851623948) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 48929945346057) (lf 3375485) (lf 48929945346057) (lf 48929945346057)) (node (lf 1482900) (lf 8855256894083166552088) (lf 1482900) (lf 1482900)) (node (lf 119311307415701) (lf 8855446073854818779212) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 6272613645666841002010) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 7969885243834116915238) (lf 9463472261)) (node (lf 4228112407) (lf 819754097556504628) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7822230229749414133804) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 936845487368699952) (lf 14832853197) (lf 14832853197))) (node (node (lf 1187975) (lf 3457325) (lf 1187975) (lf 1187975)) (node (lf 15637733513) (lf 1008918473160097803) (lf 15637733513) (lf 15637733513)) (node (lf 99739700883462732043010058) (lf 7896125296833490157620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108257235091) (lf 3277151) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 1080990363466727526) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 8634085132875273601078) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742797) (lf 7969714097152671875092) (lf 7315742797) (lf 7315742797))) (node (node (lf 119307817394325) (lf 819738704125280280) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161174) (lf 8265105198911463276568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441748119) (lf 9150593983432754987092) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007735) (lf 7453367395972985421850) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3260687) (lf 7453376411968333201450) (lf 1122313)) (node (lf 53328528744465) (lf 1035926879402246196) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412128261) (lf 9150404810258172526636) (lf 46734412128261) (lf 46734412128261)) (node (lf 105784551419033653416149022) (lf 7453151213295266594824) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 2214731789) (lf 3244351) (lf 2214731789) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 1008922874092453972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8634040095779488186420) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 7231817308207136849932) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7822230220957885309074) (lf 3457387) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 6346382606463792283672) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 8265096210403906191418) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129856929895) (lf 909808494898135060) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85231410240267290920763402) (lf 1080947482781679640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 6641602571436743295004) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288983) (lf 9150666042126304673878) (lf 6510288983) (lf 6510288983)) (node (lf 991349) (lf 7453340377673756033056) (lf 991349) (lf 991349))))) (node (node (node (node (lf 286739) (lf 2039929) (lf 855780690384781348) (lf 286739)) (node (lf 18143888236557) (lf 1080949681804935196) (lf 18143888236557) (lf 18143888236557)) (node (lf 499757) (lf 9150404801462079504412) (lf 499757) (lf 499757)) (node (lf 123709622509721) (lf 936823497136144392) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 81000833945388945089052676) (lf 3375389) (lf 7453367415764194721854) (lf 81000833945388945089052676)) (node (lf 2886000675) (lf 1008906381149601846) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 8855419034664868462636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709555343520) (lf 7305676339897124077576) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 33538124898341) (lf 1117010363385823243) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301325) (lf 8633913996089433210934) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 7010555458514021908492) (lf 16712016103) (lf 16712016103))) (node (node (lf 118209782210711) (lf 3506547) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 8486313005409049673752) (lf 12550824083) (lf 12550824083)) (node (lf 8043744303020015894674) (lf 7896161338824648720460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 7969849206241004863510) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597587) (lf 16577847487) (lf 1044953867785797668) (lf 1597587)) (node (lf 990879889489084564) (lf 1008900883859898412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 860289795624386718) (lf 9150566931048665137180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765696388194831515674) (lf 936831193717538838) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 253969) (lf 3211559) (lf 8781560015069509140550) (lf 253969)) (node (lf 10847144912192639614982) (lf 1008908580441292858) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7046995977) (lf 8264961099116549947444) (lf 7046995977) (lf 7046995977)) (node (lf 15638225093) (lf 7969903241739952013320) (lf 15638225093) (lf 15638225093))) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (node (lf 129754184654988) (lf 1117012563684425818) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731147) (lf 8043744286519220420662) (lf 7449731147) (lf 7449731147)) (node (lf 130307900137643) (lf 5903651739295679725588) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48929945329673) (lf 3473789) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691307031) (lf 8855274908481676066840) (lf 3691307031) (lf 3691307031)) (node (lf 972894631594852500) (lf 8855491109851092566092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507057856721) (lf 7969714100451206758426) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 8560199068592405823526) (lf 13221601413)) (node (lf 10805829783) (lf 918833285130780683) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 8486313016404165951532) (lf 14161584323) (lf 14161584323)) (node (lf 15101304989) (lf 891820486613844036) (lf 15101304989) (lf 15101304989))) (node (node (lf 1302667) (lf 3211569) (lf 1302667) (lf 1302667)) (node (lf 127555161342088) (lf 1053954470104891403) (lf 127555161342088) (lf 127555161342088)) (node (lf 120410416455883) (lf 8633995059783214399540) (lf 120410416455883) (lf 120410416455883)) (node (lf 108203214782563297027211302) (lf 7453151215494289850380) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 86321931657349) (lf 3408225) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 1117019159478976523) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 8855473083357955145782) (lf 7583965261) (lf 7583965261)) (node (lf 7315497005) (lf 8781397857995132813332) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969714099905612644488) (lf 918817896196046872) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 450613) (lf 8486484142194890063896) (lf 450613) (lf 450613)) (node (lf 135804116066455) (lf 9150639019429028773972) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007715) (lf 7969903251635556663322) (lf 1007715) (lf 1007715)))) (node (node (node (lf 10268778629) (lf 3195157) (lf 7969903260431649685546) (lf 10268778629)) (node (lf 88521357631641) (lf 1053941275965161483) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295867589) (lf 8855274919476792344620) (lf 14295867589) (lf 14295867589)) (node (lf 1843297) (lf 7453160220494521352200) (lf 1843297) (lf 1843297))) (node (node (lf 3288473609) (lf 3408193) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 1053958870366240852) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 8634058110177997701172) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 7010483400919983849484) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1237015) (lf 3244399) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8633778871607937433624) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 8043744288718243676218) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110620845065368920025317422) (lf 7453205264187376533526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 102815008792731) (lf 774704900767711243) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 9150359765465805717532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 9150593986731289870426) (lf 5973401625) (lf 5973401625)) (node (lf 8121147495) (lf 7453376406470775062560) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1106053) (lf 16712122600) (lf 1071953475719790628) (lf 1106053)) (node (lf 10478020867438799962124) (lf 810742500255236140) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094009373) (lf 8855274910680699322396) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026649) (lf 720652914045222924) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 112710479126669) (lf 3490077) (lf 7969903271426765963326) (lf 112710479126669)) (node (lf 12013887651) (lf 1053942377423388726) (lf 12013887651) (lf 12013887651)) (node (lf 7047012421) (lf 9150593961442522431532) (lf 7047012421) (lf 7047012421)) (node (lf 6913024067) (lf 8781415865796572561416) (lf 6913024067) (lf 6913024067))) (node (node (lf 10134659219) (lf 3375437) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 1035947770123173978) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 8265060179407863906358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712081641) (lf 8781442889593360089100) (lf 16712081641) (lf 16712081641))) (node (node (lf 7896026205551489900678) (lf 3408249) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187605) (lf 6863008534118911098904) (lf 3557187605) (lf 3557187605)) (node (lf 12544308436063486623764) (lf 9150539935839179931724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856716849) (lf 7453376400973216923670) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 872488965) (lf 1949886) (lf 8781442903887011250214) (lf 872488965)) (node (lf 1302559) (lf 1080958477629521964) (lf 1302559) (lf 1302559)) (node (lf 499761) (lf 8855473069064303984668) (lf 499761) (lf 499761)) (node (lf 120410684874907) (lf 792721503199559712) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 385035) (lf 3326247) (lf 8560262136579375169606) (lf 385035)) (node (lf 15503515811) (lf 1080966174210916410) (lf 15503515811) (lf 15503515811)) (node (lf 7047159817) (lf 9150404814656219037748) (lf 7047159817) (lf 7047159817)) (node (lf 15571108036) (lf 8560226073697495678984) (lf 15571108036) (lf 15571108036))) (node (node (lf 46731190509573) (lf 3359067) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228259887) (lf 1053965467436007520) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8855401025763917086774) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 7453178241490100633620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5972893705) (lf 98965106622475) (lf 5972893705) (lf 5972893705)) (node (lf 105015642841239) (lf 8855355973274968883224) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 8265105231896812109908) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587536) (lf 7305676349792728727578) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 73735) (lf 3293449) (lf 7305703380186586021930) (lf 73735)) (node (lf 12819095703) (lf 954862086377865268) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 6863008545114027376684) (lf 15235342531) (lf 15235342531)) (node (lf 8265136760400524181660) (lf 972891876573773904) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1433735) (lf 3277113) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 1080976070084001868) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 8265096207105371308084) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726957799) (lf 8559955859918876213260) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 117108257235077) (lf 3359079) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 1080992562758418538) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 9150666024534118629430) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906726061) (lf 7674638249566820237332) (lf 15906726061) (lf 15906726061))) (node (node (lf 972865490711117960) (lf 981868290710913048) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 991287) (lf 8634085116382599184408) (lf 991287) (lf 991287)) (node (lf 9076770979996205891734) (lf 8855419057754612645974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 8560262112390119358490) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 106507) (lf 3162391) (lf 7969930282029413957674) (lf 106507)) (node (lf 123705863938201) (lf 1080962875944468532) (lf 123705863938201) (lf 123705863938201)) (node (lf 954875284410613892) (lf 8265060173910305767468) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401457315920) (lf 6272586614173472079880) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5436219409) (lf 3457347) (lf 5436219409) (lf 5436219409)) (node (lf 102816082649251) (lf 1117009263874179083) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386436) (lf 8634085131775761973300) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9076870068535266164902) (lf 7969714092754625363980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84022336846697872777953286) (lf 3342703) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 7822194189957278826520) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 8265123232001670463546) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090855) (lf 909809593067274262) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120409073885339) (lf 819740903416971292) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 8264952078723155656732) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 8855491117547673960538) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798647) (lf 7969903254934091546656) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1597573) (lf 1007723) (lf 909834881834975268) (lf 1597573)) (node (lf 88521223397517) (lf 918828887084204043) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228309023) (lf 8486457122796149047324) (lf 4228309023) (lf 4228309023)) (node (lf 9150593986187843240088) (lf 909804098395127820) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 112711552835717) (lf 3244321) (lf 7969930293024530235454) (lf 112711552835717)) (node (lf 10773132750418740527108) (lf 1116992771199516679) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436399625) (lf 8855491092258906521644) (lf 5436399625) (lf 5436399625)) (node (lf 1859779) (lf 7969849198544423469064) (lf 1859779) (lf 1859779))) (node (node (lf 10403111059) (lf 3490125) (lf 10403111059) (lf 10403111059)) (node (lf 90673421238059478307602444) (lf 1053962166686400523) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 9150503894947532996662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677910037) (lf 3506553) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 8043600154838469885976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530389) (lf 8634058123372137234508) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312605488510795824) (lf 909809594409762838) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 8560145025396877279270) (lf 1409392645)) (node (lf 6375612447) (lf 1116987273641295883) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150666010240467468316) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 118755510911012) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647199) (lf 3260715) (lf 8560226109981379395658) (lf 647199)) (node (lf 127005875298467) (lf 1116994971498381370) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8633913994989921583156) (lf 1663051) (lf 1663051)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 1117015860944044043) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8634058111277509328950) (lf 16040714443) (lf 16040714443)) (node (lf 1062978719843958954) (lf 7010483405318030360596) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 88520954929289) (lf 774702701744422923) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 8486457120597125791768) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 7453277323980437848090) (lf 974965) (lf 974965)))) (node (node (node (lf 1122439) (lf 3293453) (lf 8781442906086034505770) (lf 1122439)) (node (lf 2214830105) (lf 981883683873701940) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 8043600165833586163756) (lf 1613893) (lf 1613893)) (node (lf 53332690001999) (lf 7231754255613330292744) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1695919) (lf 3473723) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 963886877818667092) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 9150539922645040398388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608413863) (lf 7674521151578461880332) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136348821) (lf 3342697) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703087) (lf 1117024657037197319) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556881) (lf 8633995063081749282874) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941709) (lf 7969885233938512265236) (lf 1941709) (lf 1941709))) (node (node (lf 50031738724379) (lf 1008889888743620632) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120606745) (lf 9150620972045170425880) (lf 8120606745) (lf 8120606745)) (node (lf 53332287348821) (lf 8855473100950141190230) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 7453250305681208459296) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1155211) (lf 3293463) (lf 7453376415266868084784) (lf 1155211)) (node (lf 8264866511433774596240) (lf 837769595577647158) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6912925767) (lf 9150503889449974857772) (lf 6912925767) (lf 6912925767)) (node (lf 1585320401054597152) (lf 7969714090555602108424) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 14026940557) (lf 3260743) (lf 14026940557) (lf 14026940557)) (node (lf 8633859947400709554314) (lf 981902375839809622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 8855473082258443518004) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161895) (lf 1044912086343516172) (lf 7584161895) (lf 7584161895))) (node (node (lf 84023517546408279781031942) (lf 3457393) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 9150359763266782461976) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 9150566947541339553850) (lf 14698586323) (lf 14698586323)) (node (lf 16175194319) (lf 7010528442413815775254) (lf 16175194319) (lf 16175194319))) (node (node (lf 120409073868947) (lf 963856091493089308) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 9150395794262824747036) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967257) (lf 8855491120846208843872) (lf 8120967257) (lf 8120967257)) (node (lf 16712130775) (lf 936836689732173856) (lf 16712130775) (lf 16712130775)))))))
set_option maxRecDepth 524288 in
private def p43402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb47bc491591da2452923c9a3110549161bd840721e5490e62583dd1921490612780e0a47f060c09451e7a3ce0bb2877c08321dd48f60259102a453016c914523b820246b291cc05f2471219e43380c2a473183c039520b80b6482a91bc10b246b14e4070519780c2465a919c0e1003201ca439c97310e548c602b918a91f746a447d5219888e48628ddd1bb018548be19d918ea45b042c915490d934a2432915c083068e0382270c08509c148a61d582b2a44f0dc407051bd818646f40bc44e5810a1392912c06306920382911c3ab231d48861d9919ea43f0bb400781e6a43b477445e5195a32a030a435c86b0185486e02b81a102f1486638f84cca42f11343595215861a43ca430c8610185464e8c982aca42706948cf520da41a030a4c4c9ab13121f5a908c057007601aa907c1a101da0cd48cfc057238e252445a82ab001e00148cf51c780ae215c43f91c6a37746ec158520d90ce23a64b988e8a4170454120807b07d20ecc0f39201237e221a8d2c0150186469441f520992922302481c8ed1205222e4a4888aa40f218c0615205869a1eda901d1dd10b9480608a8176a3ff15e432c862c85cb01ec17248db9356236a44fd1bf113d47f64b988bea3f7177434551f985ce30860468bc19182252442f48f1933223c25b7cb6f1722336c0998bfa96df2dbc098813518412dbe5e0813916dd47de4148997135626a2426c84d125524e64d589389333266c4cc51f590d2030a492c9ab124947ce15c83c4a3e30af41e251c9808e03e402f91c8a3df03ec8db49a7934e20a28f6c53b01c147ae1ce829ea39f03e48e751898192033c8c451e985ce479e06191a5117547964d188b8a3c70a3c36282b2a3c3030c8dd918ea3bf264c45851dd9326214a8ebc05b23ad476e02c80c3237a05fa46cc9b511b1476608486870509233e45d88cf06c9475e01c806a90b7269442d518da31a0d92879c7d7105243cc4c349ad935a20a28eac07b00b60a3c8e582e7115e474e4d288baa37746ec45851d180b6472a8e7c07f008e028a432c865018523f64c988fca39b22d44a48900a3970a3c15651c9833601ca89ac4470b7a121a43dc1a52315210e0249134907b016407781a501862184432883d1086213c43d91c780d6000c0bb48cf934a233a8e2c085238714dc07051c1a37a030a8dcd1b9018546fe4c9887aa37b21ec8ddc99310c946e643386dd02ed46de03f8225231121de4d18876a36b016401d80ed0342462e03580c32316213a8d9c973111146c622f86b8a337466c45651af848205da8d6c05f00e546ae4d188aca353269444248f9934623e28d3c0c3110a46964d28862a32b46544344205810208128d1c1170321468643e89731165467e0bb806b233b21dc8cdc9a3109d21be4d2886ea323020c8c85199808e465e0df8072a32b0aac424c8491169258e4d58962a32722d4061884910d146461a88300a31f0a3c155518d818623348c5c9a310c1462602680a2a30f1c5440b497f8f3a212e425897e8413020410451858bfe154c381856ea30719442d551818c122062426c84d133d45fe0c583c8a2fb1fbc3808814a2f7077c10a51798e8620b28bbc15122e145d63fa917388fe16fa8b8c37f0745458e414867b22c626a28b7c801103145b63ff8611103145ae0af85aca2d30e041d151678cee459649291639356253a8b0c27502a608ba8afc57d0c16457632981530b59456e1c0815907454566323882c9317262c3eb51579126249e4cd8926a2ab1fec41947fd8ffa205a8a9c93f12aa23828a8c923126f26d449b514f8b7e248c497c9b5125d45361fe83ff071a0bfa469c99b11a5452e32a809704f208c28a4c29906a60bfa2e0c7f90bd605d42e0514786a20bf28a2c34f05fd450e3aa864709ae14522b7c8150cee26644cd89508acb1594066856ea2831fa42f085730b2944fe00d802f08ed176622985d89d53021429e845309c93a9e7538eb5093a3aa2753d1391d6e1284753513d86ca22b44d188cca277033406e827ea27312c424d8eaaa26f01942468809091544d602f8101038a01ca899c8ff0dbb25cc43e46d3891a1b4c36e87e4a2630e041d0512f81a60364019512d80ca14f4245511980be042488c512b8202093c0df827ca25304742c751278c9a146a892c7d922471f7c2ea51218ffa206a88fc8051bb915562918554a23b040412781bf04fd446e080805f2233072c03949439346250a88bc64d0a3d0a1e06380d505050a0614380c9050144563b1882ca2271fec40c511181b60a0a887c10706e91766042853d09b9174e2ec87db0ba54436342882ca20302142269100a21714e4884c06508961232883c5390ad9441602f85390919440e02f810500e5440627f853709b943fe29c848aa1fb1d8c87dc655105943e641084c50e8e43de31590f5905224dc879c9b5134d43c639690ef86a60c02876c29305f943ae4108747098a1c9218dc31b21d320a44638981135d439e3b190e58c9a20b2871c7e30fb60af41e450e19042131431750df8dd6434a86ec11d024e08ba86dc1270405305e2028411182d43662c085830065435e3a683630f454356411837d083610141f650d385260d3c16050d1904219642bc862aa19f179c2a690c6a19b1d2c27b4d318bda17fc69850cb86c61d3418d48158fce2052864c54f0aa636a2863c47f0971) (q (ReplayFast.packedGroup 6 0x24fe4aa893e926b255449a492b92aa24aa48fc955123d242e4aa890a912f255444b4449930211224b3c98112cd25764c0895c923b260448e490993022422423c9b5108d25864da896092af26d44ab48ed91da25da4afc8ed12bd252e476894a924323b44904949929225d2455c9491155251e4b9894691af25cc46b48a192e6228241fc9a5107d229e4d288a6905326cc4144991936220a24c7c9a9105126364d788288faf26443eb4987931e1f5a47bc98d0fad211e4c387d6889323dc2244015908e0052422c845002921064208014907f20fc00a483b907600528b0c05b245d452608a8059235d451e3299160a28b08e4933512d904247fa883c7ff230143fe0419148a1e3020c8a250ed8106451a86fc06521fd436e082910689bb021426e40ab80fe02aa053c07f014d434e03190de89bf021426f44e3810a138a160c06305810c16041830485fb020c17e42ff81060bfa180c0830601393604190ec8607020c18148c1810643c2246c065091906460308190832f01840cb419980c20662052c07f0149028e03f80a2815301fc054419580c206520c9c061032522ee04090da84070204101420181020802103c081040d123e032848e89230194248448b80ca122a45cc453225922d6025911a9163018c86948ad808e08940e2927291071444416487d8b724132240c04701f246b2061c35923d901ce2408073207641ec061886890c7195411740c3a0c20a3c7e1807920f60cd48d18f5901863c64074830b007e08448fc40c39f86468c7ac9061051e01e483d8335083e3a7407780c30336475c42789a311720b9c429c3092031030e8d18f591f86107c74e907b049e41840308191032e006c939820b018606be1229098818700e40778113051e01e419a805b10a606bc84b85cb2122030c84c4853807203bc089828f00f20cd402d8e4d1c96475c42789a31076220c45688b9002a079c0f491cb231e0b9c34b857b07d60f9c3fb921488f71d7c416441f81f604b6030919880e7120403988b524fa04b4931841f24ca497a20fc079066e40cc7438fdb1e020fa4077820f006e0c2c43e412d825a4932061c5310186464c43189a5107e11ec00a412da346093c19b806100f6495c79b8fb31cf23ba401c805b051e03bc18582e7117a23044c9894910a622c442f9279231e02340cd812d083e064401788baa4af01ec8d1833704860fa493f828f24ae0bb2940ce670422398293fc07b1e023d34185811304220ba444481e6a347093c03081b9234522d645a927d9f7e40d493ad059243f01e41f48341051e487a933c079022608340f348b5916a4932911c6a9006523363aa882c918f260446348b5919a499c45a521f85da22f44c9927c919b01ec19b8073090249d414788cd033606e490f8993117a0bb41f48e791e6e49e48cd9222a4fb22c4911c05b244549e607791d6919b0a3c12780fb00f60cdc03f80610322006c017810f022e233473c8f3701de00e493c88bb05ce0c1c1d581ad014e2e943aa927b8d3a1cfa93cc24b1fa149de288910c91770a3c02d807b117a22ec4c989a5108222c443180152396030c23d86bd0a4212347e448cd81f601fc472820b119949d619b807309023a1c7d9805701de0fa493a819b03723d3401c806b109e268c45c920ca4eb0fa4121824f01f601840c88197021e045c7a6803901de015c127807b04fa0a1410581e7110e264c429806b035e412c2e58687208a127c824527381f601fc466c0a50146439c13f4073890201cc7df88cd206949be030824f037e0642466d05906820a3c9258061049e06fc89581910416043c472407389022334937807324bd49c63b18328a4df01cc933526d821e045c472926ba4d6083c1068ecea4d73bcc1088f42a4d3010414f5267a4c64996147807b00b60cdc1f482ed117a264c4589222a4af22f44c9921f9162016c19b922298430c2c1848efa91cb01ec12183e924ae079a466c073116b10d47ed489d8cea4132442c07b114222744b989a5117e221490f407380c2093c0df8191003601ca43ecc2105d101ce03081bf020201ca240c481207641ec7e190611f1a1524434c43b1fcd15261478115048201e419a805b0a923c6418582e7117a264c45883af231d1526147833500b60ebc8c788b312e622c443e899302ee22f40cf82e71eb20c1c8f7448188623efc81a90591f0a01e412183e906820a3c1d982ed117626944728420812303a402d805f05160c5c02082ab116a22b44a489a310d2211c42f887f119a030c00a809102fe0d9421f84810a9216d483390ff20d949864218f4ca4bf10d47ef51b7866e497c7b683b324c20a3c03d805b01f2463c4588993117a0b9c18381a3033e46dc7d652618766091c19b926124c710d47d65261851e01ec02d80f9231e22d44588949132621fc45e817705ce044418391b7a36e3cda92fc28f00f60cdc1f482ed117a264c458805b066e49248c752018486016c1d99200a4bb008c017848ca4b301e492c520d80f60bb414690028cc7198c0bf887f11d61082331c663241a108292dc6870ad9124e0328492a4b307b492bc88905d947f63bc8836911347f44445255821215a2929c431206923ae4a488eaa42703bc909488b911622d2928c241249f0ebc8cf524d88624162473c34104860fa48c784211162264c473524b886210cc7f152498756) (ReplayFast.packedGroup 6 0x569448014a557089413e52a98a824422944c0670595308607783330612487242fc64f105900568ea801525120a3c1998c2110bd4a2600a819b2512120473d52a786b220c2944c07304a200540cd92a310a64a22952c2451d614a8e07d92678336499242fc2e7117a477c1ea82aa802b475400a80e910be3bcc074828f0666308477d82e7117a477c15583a9253a472c8d18ece90bf00548ea807310be39ec7ec828f06660c2417388bd23be0aac1d4927723963dbc7a1825703764a3a42fd1d510be499a946c7711d65499e14783331d020c2417388bd23be0aac1d492671cce468c946485f9086217c8ea52938a22029a931c50f24ee49fa467d2771f35217e42f81bf24ee3ddc8e58f2c90bf011c07191ac802b4754147833300e6498c00a8ef31cf60c2c17388bd2412477c42f82ab0752233c94992771ede4a8612b928f822e0642467cef324d64a3c7a14015851e016c199807b119e3984185898105ce1af445e9209237e477c42f82ab07524a848d18e6f048204540bc91f50b6a12142908ea5092610fc225801500863a82950ce6125024a3c733529f91e620a2467c843119d4a7693b8edca52b0d64934c54101c1233e080828f1842233c94a929b037e49a294dc25125330a1494bc64f04654a561478c21119e44ac934c28f06660d8c17388bd1152477c1559277079e3ddc9348edca51f00fc0465263a3aa01cc931804d251e39ec07c91ad252706ec945528f84a203ec112827d038a06e4946d2771cdd498e8ea828f00e6498c73d80f9008e4a3491b88cf8666233c173528d808e03e4431828f01f2017c03f805b066601ec183898105ce4824946928f23ea4a461228ff8a51f14843b480e106b23fea946c257251749dc7b75263a4c64a267339267a3963a02931d1d524c60c2493381bf250f49dc7bb5285a20a3e5a941c53123e949fe4418f9aa4fb3cb493bc3af24eb45848d09148a4cf011c07d91aca4c703ec8ea828f06660b9c45e91df05560ebc93191cb24ca06fc7bb5265808e46b2931c04701f6465c796525f926a261a92bc3e5085d494e07f924b8a1a029a90ec28d00760b9c90e806aa3ab4754925524d80820a345e0c08d17820b9a925c43b1fb548de1838863a39e218c0535219860e082c8e751d5a3aa3c0490c9002a45f3de41e79148a437149c826521981d20c2c1998041051a0b9c45e920923ba46fc454885f053e023410583db079e45240358f7922563a1a90ac451089e1f92907c19b0752094402f81bf1ef2016412091490dba219c290842b01c147fe122852710c947e6035919d229147568ea8e8700e6094480180ef066600ec184828d23960b9c7a688bd10a647740cd806aa3c710bc1ac91d7900a20c28eac07304a222b47a691cb200521f643e8178a3970ccc18490cd808a1522753c50f10591526146839d05ce0a7c45488bc80e701cc1d48ea70a9243328ddc211226946de4c889530ced15262a4924d20c146d60848566a35f247c4c851998aea464e2318594a31f4024074833500820a2c18b82ab115e216c046907b841644aa2a4cea7066a152403983a9051e41ec774830b07970f2c173507b851e0cd41e5907aa303477c8b0507b85da0b9c1f4830b1e311526753854920f649d47df50cb834245222a4c549219544e62b692770ad1214e026885290d303bc93c806b1ea600d4429c22524e5152675383350a9201cc1d4828f10d244e48b088af23a6214c1735139851e0cd41d49161115e474c17683e924c521a61478335075244e474e9161115e21248e9885705ce0c1c8f788691eb144e61d4828f066a4584457884923a6215c17682e707d20c1c73c91ef1e6e21a60d692788a931524434924b20f521a62a48ea700e60ea44348fdf086a4182434c86924c63f0a89ac11311c921a6147833522c222bc8e982ed07d221a22a4cea700e60ea42a490cda0f63efc82c833d07d20a3c17683cb917a477c15543c387861f741e545498a92432e21890608a93011c07c91971d4e46dc7c685491f853a9e929903a8cc7092c33149b580b6464a4d9c05b23751b4e03286d2936301248d649af847646d2472c33d11c9239e02d88e6935701f490c49a98a6a19b24d2c05d23c5268e296913493371bec753499380ca48da4c7c23b2435262e11d920e93030cec8ea4977896644e2035c05700d51ca640f87288e4b207c3924727903e1c9a391c81f0e451c8640f87208c57208431541e780f2079a155c05b05550bae03d82ea85cf01ec17341e980f207a20f6c07903d9023603b808c899301f4264448780ba121a0f5c07903d50abe02d82ae8567016c15942ad80b60ab2158c05b056105fe02c817e82f301640bc417b80b205ea0bec05902f905de02c8176898f01f426344cb80fa132a047c077011d25d62a890cc873f1fac1cf459b8fd2166a2ccc7e90b31165e3f4859685db01ec17644cd80fa13321f6c82307d918be410862e8c5b208431643f390460fca1f8c82307e10fbe41183ee8b2b1fa42ca42e980f60ba24b9c40f219525b64cd898a92b7266c4ad4933933624ca483c99b120d25564d5898e923326ac48c48c593562312448c9ab112121064c988409153264c4544871932621c2430c9a310c120ee4d1883a91eb268c4b648f391ea23ca471c8f511c5235647a88d4919723d4465489991ea22624a9c95512a5))) (q (ReplayFast.packedGroup 6 0x422c42792f510c14bde076823904ae01e419d805b25a24b1c7aa91f5022e21248b083a9096606642e59086a023045c0cc489ba0b249dc7c2833b1136038c05980f101ca4214788807f0186422c808907f25871b148e888b711da1dd283ec84b11ed404603f80c32116416419d853920221af48e888b711da1dbc3c79138a02314e4885849120fa172c256908691370a3c19d889b1e2200dc035884f23ca0b9c18890109137095c030828f0676016c84480fb00fe01e4122889b0a4214d4961489ba40e21848e9884f05ce01ac183803923de3d52061c25700c2030a20fc015083e3f8c81a9059051e3efc03c833b00b601cc93b8f851136038c07380f51e22421402391ad03763d54089820d25ee41fc80880450a9221a4183886d014e20ec286844120f94bde7df8fe31eaa0834089905900f214e480892ef851e0cec02d804510d221b48d5883b23a210fc8eac6bd0919226e81a8fbf24ee3e147f1823900f20cec97781bb03863d54843820d11364754788489b80be0cec02d807f01f24bdc430889b04da19cc84452f784ae1484070835921164bd629a9088a5e3148429992c2a5df40d47df8fe30676120478892b9841e47569269010883f005482c903506763efc93b8f85037e475420f80439e2203ac842923d20fa010c4218f5520224a8e1888548a3ab005482c90351f7e49dc7c281bf02020cec20f8f11235a463e0248f5520220844926441f802a416481a8fbf24ee107c7c24869808a02461ce813c802b01cc8ea805b066a00547dc80790122066c8c78e9101de06cc0db81a5035a3f7c8378f831ea609448d181170752064c2e5907120ce0914434518f83363ee403c833500b6463c7ef80f3047206ac0da81a31ea641bc7c1811704ae064c0c885cb075241c483388698a6221a48fa518fa5463c2495c8f83231e04040cd83a924de4af600d91aca573067c83dc8431ea5024600a809108763f7a610c50d257903a696583ec8123475400a8fb9066a024407180e901de3c24748804720f630848a4887f10d3212495c409180e6475400a8fb9012221a478492ef25e14bce225848aa5e33a4401b806b10a221bc42d884f248e0cd49288f8300f2016c20c886125e207040dc906f1ea6044c10881e903ce04f409f808f011a15d420383970b261d3c1f688df11c2247449f84f70a4e18aa978c05b066a01e4748803700d6213c4308521235649447c1825125e20ac435e92f3032600bc24990670a6241c2979c6bd1d2241c4293853120da419c88585cb20ca12b483752f19d2200dc035885110de0ea40c891a3021e3d4c108813d073a4022434c01523aa3ee40488e9100e649cc43492ef848a41c2976c3bf25d70edc3f252cf866a1b043ca876ea4f30e741524449889223da939c035009a01ac7a9900910a20a2c8cbc39d114e0a92434c0fb00fe0cd49288f8300c2094403c805b10d206e47a99279109e218429080e106b241d4456c53520e121a607d807f066a49447c1806104a201e402d841910d2214c939884f10a23d4c105924710c221bc089803903d2079c290813d027e15d420380e1072e0d641f6907511c214d49674091802a3ee408088ad1e124bac8cb8090a5d700d40248f532012044c108831725d30e74046813d10e22172048c015115a3c248ea8fb9247606fc0e28f8301223d4a973c3af22924b6e8d082b0a583204c4f64091822601e419a83af01224022456c10100e6475400a8fb9066a011c83d88ad232f090461048ad84a222b47a98113008e465c95cc2ab051640228cbc10111661b740bb8c20a0f7011c08083af1843465c7c14015a3aa0cd4147801506160b9c45e91df18420f548b04c21a3aa0a3c19a801506160b9c45e91df23ba03a404392c122c210ec1d483af1f5a3db48d18f37257200fc73c907b25b5005603992c11dd230840cd92e7002a06cc2408e78a5cf066c12880fb10a63cdc0d692651cf1308621d8c20a5c306ec8d651cb917a0ebc8c04c21a5823ba47d691d500e6472c73c8c211f61472e8e580fb008e4b84972c2491fa14b8e3cb8770a397094419a91cb115a214c73c81b901de493c7b651cb9e6e472c7d852e1a32e3db2958c257022e06440c983a90b963ac48b092b11d494b7e1d79148a49b0c449264bc1806e03945e052b586f60fb2242c1a1051e016c035884f10ee46ac430883b131e4744290843f0b6a121495a52dd8ca216b296dc30b17814b663af9126a3ab3ecc8ea9032a5af03fc19d828f00b600d401e907d0a1a029c18382e71302474c35e9207221611f483f52d1807208e403c92d0a5a74b4c89c52d58a72159a89cc0fb22714b4e3d7882ca5a303c419d805b00d6213c9638860a59f24fc31552cd81fe08ac28780a4a59723644d34015802a3eb2964c75f0a29227e33985b904da227c0bc513d866a1b043ca913d05594b1e2939088a58b16f40bf52c381c20d6484547d791c61f5a960c43b00294afe2938eb0a54f0ea42174873a54e10ba422c87310894af618380a6a3ff477c8ff52bb909e4abe14792aea57303bc93c806b006e3b3a95bc4b7096a3c943438f22a56b1af42498f1ea52f0944142929704f94ace03d81ad1e86066c02d81b7034a3fdc7b78257022e06440c983a90b963fe48b08fef048a4ac64249282a55f46ac8f292ad85560bb4944c3a924ad22260f3888905d9) (q (ReplayFast.packedGroup 6 0x48dc78c84331de548de039804725564b8490f804706760a3c7ac8113258e48dc17352c7a58e22f2955d21f24ee3e32048d04d00e60a3c0488e9d1cc2239490581131cde399c127920d83724aaa048d04d00e60cec14780911e320fa4472920b05da043c76e88bd24de477c0d7c3a922c1024602f904d00e60cec03d805b00fe02449068225243e3d6496892771f1a093c0708521035e2192968c113258f21c495cc869203148be147921987d248bc176504d80e6486482692a39d3a10cc73d504d86760a3c826820b06760a3c8e78047060e0b9c45e91bf25463f9c1068f5925c24222951c20b2507473c1839261851e0cec920c2e7245f22f48ef921b8756458290cc091041601cc19d828f00f6016c9068e9d1cc20fa4121807f05da22f48e991bf240e48042908e6f241f0184920520d80e60cec147807b00b6017c9068f1907d2090c17688bd23a646fc90392010a423b7412781bf01c20ffc4e5520d86760a3c8e7830705ce22f48df91df225642248e4d24922c1422696f8f8ca09b3c6493583e900920bb445e91bf24024b8476e487d848608e47f342e98416473c0518e7b009a08347334091802a0d3441b4073802a3ecc81980731d0e024478082e910fa039401b806b10a2216c046831120051ece3d9882c90fb039401b820b041e08447ed8f4d020e094443e827c85d301cc74380911e0203948198fb3207642247d9903300e63a1c0488f0101ca00dc00a82e900d5227631381ec85d3083c7ed81072076090c1f4833d01ca015c03c884f23ca21841748307209a0dd490d90490f5a2272826c34d113b414429a904c85b31ed42b64091802a03f403f80731d0e3ecc81980911fb603b416c908920760d2c44e803b2005465e115882c913b03b411c805700f201ac427885523ba21dc92388a104da22747bc8115131e07a432c904c913b018412b80e10a42219419f905101862274824518f8ca220b2844d087109e01ac001800511c9421e1f4833d248e47948c7800f05d90b6607680fd041608347a69003009a0a3401d80a300d60c1c42888a70545024600a80fd00fe01cc74390331f66422416c903b06960944801803b012202c407890491326411484382251e9a152418383750f6a0b42843c2830d0e421a842c89b06e90246035885110de42141128f4d022602428c7c3e90486079a844c01501fa01fc0398e8720663ecc105900305b240ec1a5825105064214078904913261a1c82290878946412a842c25104fa00ec146806b210a3d3443ec1c70372412c43e8f78a10b465c428487d822a0904035884f10ee21f216cce87200600ec19e83e9241a22f48ee806b01e2412416c8f4d23de013496682eb864a20b216cd20d117a22a401d828d24f101ce7d9903300e63f6c1758f01002a421480180e7041e0a340208311249a023416c885d1e9a46fc45481bb245e0a7a842cfdb1e02039c7d9820f0206400c92682d913623d32175c0151f6640cc0398fdb0472040c023841f20060a3417580b101ea41248269085037607249668f79209604542dc817910f2474c17383071106029a842d003008e040c7a6907f808a48dc2a442eb85d6400a16cc28d022601141ce886910da21d492388ab228a0b6414f50358eb643ea175c2eb047240d47a681bb03923de48258115113e413281ac28d022601141ce8f8590d23d5643a88ab05490bae11c820b041a473c7a68307200606ec0e4828d1ef2412c08a8f550182413408a82390b7219cc0bc88791102474c4a582eb03be199a7aac2e7117a46fc43e4e99851a3a62788c16502da046c1d049438d461cfa429c103235901ce00a90331f6601cc4298f01128606fc0e28f791e9a3c440589003007f00fc9514f1184220454801803f06224ba24a1c2510696040c13e82852006082c337828d00820c444a180b11d330b9c45e88a90545250e1888041051a493404680bd0182217442c91bf115247944a1829f05d60e741f28f4d085e0ea48a4904d1ef219ac08b85b50325214e1a58103083e07147a688530162400c5cbc0470696040c0228549060e473c05383750452226e3ad882c90a7072c825805f04a201fc0708853067e414429d85412092126c82248539f6606fc7bc824100b2017c128807f01c2148403c920f23ea10bc90483e52419107e081926480e740cc7d9903b00e63c04801828d23764982039cfb3207640cc03981c51e9a010c8014073a0663ecc81d83e92006010c7a6822522560ffc1e19249172d010e146833d0226011447292190a9100560398015206a3efc82c805b067601e420f819b00863a640d981b7034a06b47f190871f0a3d5412888532346045c78883a9032603948b090890b962124122928320fd010e0cd90351136038c0218fe3035626c47aa40438336416419d91c90085226e81a905906764724788889b25723f8a44dd0350676463c0cd923a883f00547df807920b240d419d805b00e6107c74c92771f0a095c44d8fe3047203b49638f11006e083c035884f10a22154430885b11424abc290808f04da032c273866f0a8e159c84252c781da08e412b80790676016c96b80ff210a4b442598f55210e045c0de819107524b1c8f052d780fe03b411c825700c201e419d805b25ea41fc9788861109e01ac96b849f21094bd603f80ed047201e419d805b25ee421496b80c300d6) (ReplayFast.packedGroup 6 0x90c0d78f19006e01ac42791e505ce0c4480c41af848621f419d828f035e47bc7ac8113007201ac427885123ca21bc17681db25710b66114882c827f005403980911d4e0cec147807b00b60b6423082ed10460fa41f58e4b1e3200dc035884f10a221548d5886110b621bc450916123a214841d487f7027e3d648d18fe7041e023c13684e70cde151c84a856b0f5a1ed484e86c1213504fe923813e88c30cec03d805b117a474c8ee91df240e01ac8e88521007a00dc23e86bd1e3a442478f4449869a421216cc01500e602442248ea7067606bc2308fe7203e3d6402680a3041601ec02d90192422213c42a91ab10c222848b0826d07520f5c3378521009a028c115811700ce0b4432d81bd212e12cc16c90948cb7064406d8375213218f438b865b17a9407e0898039041a01ac4278851235621bc8b083cf0279120e3aa873e88c301fc030833b00f6016c12791ef1eb200e4035884f10c21484070834d213a14d484c444986760a3c03d805b07d20bb445e91d323ba477c903921100d64744290803d08fa1af480f9109204104fe0898211107607a4047813f0d2e120c2bd8461089148763aa90fa9d4f0cec1478ea71f1a0fa417688bd23ba48447bb4ea7867649420d7c307243a4062048c073002a02440d78e791d4e3db4920810306960cec9528fad047e3f42952cfb104ae017c0df912b04164934774807f044a038479b83a7219a0e745c883bf25231e1441852418206095c02f834b06760a3c84392af0a4222940708019004e01fc7748fb1007e0c44020924d1e6e0a7c10581bb0726058a8e5c5350a4e3f543d68fcca0570ebc0bb4ea7a5ca0cec03d805b1d4e40ac7d683af22c222cc42486dd114247d40be826d0cbe3f42815c10300be0d2c19d8251210e1484070807f24813a9e1058ea71dd20ebc9554ea786760a3c8e7830723960b9a0d7c34b035e03240818107021639ec7568239257e421a0d7c1af252239ec19d92771cde095c030834b1d4e3984107902a9d4f08e47535291867606bc93b8e6f04ae164c0308f9724fb3984815d24d1d013e5e1a5807f01c21484952908690271e3c3b7459384ae0d2c19d820b04fa06e40e08e6725023abc0898e81008a0e74957854910da0c1c0a080a30b26013c75041af867606bc0438f9724fa4b049268fd90472095c02f834b23d24a440dd81c3045a409c164902b102612c425584a1142a409480f90212242442a960c257010e0d2c19d828f0416083c9358049022e06ec0b18fd90726010418892af114a0a7a93ecf97067649f49269286a55b1a74359527d841e4a2a7cbc33b04a23e5c0df912b0416493402f834b24fa03842909087048a40a293ec0192359482696f8f2c9f2f094419d81e1249a22147bb41e18416084413e81c524f906be0d781e1035e3e5c779823904ae017c1a5807b241247a406992910376070c7678f2502260b2477d8f2925de128478f5291804e095c1a5833b051e06444f183a922c222bc8e982e7060e0dd43a8927f8ef21cf2904d26b1f4701249704f979f2e08e49484f9780be095c1a58ea780fe47a20f0d29d00fe078402f834b06760a3c03d805b1d4e49dc7b791e91f3e3e5c8fa88672412252445082e704da0c1c33a8375119e1e3c3d687711f453e5e7cf80dd0a6a14c42938fa31f2e233c3d690db0ad2193493f51e981c214848434ea7808e078419d828f00f6016c10582e9014a0c1c19282e723a6481c93b8f9f0a4e3a9c46741e1847209047b741af80be0d2c12881af037e0a140f091e901c2148484382451e4d47a600c802703260b2491c8f29103a4b0479241e184a244ac105805f06960cec147807f044a038429092af10da421c12290cd0752458445791d305da3d9c0f0886920514336128842f24de0484200508786760a3c03d805b10ca47d48ef9209255906be128834b067606bc10588851dba08947968f77022621a4957886c910b09441a5833b051e090408a888907ca10bc1d49274835f09441a5833b04fa07140d78edd1e5a473c7bb8307219906be19d828f00b609040d7929c90b30c1c17341af80be01ec03f91cf01c20c1c29091e8812301cc19d828f00f6016c00a8091020603f4083810b1cf23a7473d8e6110fa3ab41f4820f110a2224176908704da000c8e98859240e151c047409180e600540488fc3035e39e2955cfb106760a3c18883ca835f06bc936c4331f5906be19d81af041648dc920cee9249a3ec291bc20b008e089479b83ab246e3db412781bf05923ec48b08fd3073a22bc459886f11ae21a41f1810f1026064c14292391f9d48de1d582251e6e091c905c11102ee21fc4249160835f0cec14792831dd23ec41889240812301cc04881af24160cec9269019067649342198fd8a417021c19d828f0416083c9358e7b1fce01241f482ed117a46fc45492011ede49b40dd81631fb20e4c0208311053d06be19d828f209a06bc74e83e9048646ec90582ed1cce39bc45f91a311d20ea421041af8676493480c833b051e0fa447282ed021e22f48ef91c9035e49ba826c08706760a3c10581eb1d3a4a041f482ed117a46fc9008e6f049e06e413e41eb83d649dc8958f8c83d70cec14783e905da22f48ef912b23910246039833b051e01ec02d904d012221f491b8e9d1cf60fa444282ed04da22fc8e991b3240e07ac32d8eb0a46f)))) (q (q (ReplayFast.packedGroup 6 0x15ec3fb869721e52216779803f1fb1151e94e80e725150786071825103c206fc94c912a83c3094405880e3253a07844428f2d007e3dda175c34b016602c4071807f05d6399c2a38e7b01ea3ab493b8e6f04ae030c4c98eb325863a922c9c0b30162038c45e896f05ce0c1c1ba878f0f5a4a322a3c34b04a23a04957927710da39bc2c9822a85d7038c05882eb00fe0d2c147854704ae22b407a8e4b0186264c431830705ce260445e88bf23be46cc8b083a9085e0f948a288f490c7011c4314e4b808e02c40718f6320fe409247acf690d8a3d72456c0471e8641fc7ec4547851e02b4058805b251603d446792870a8e0b2493b8f2d1f4208ac089804510da46ac41d91d1087e1af436192848a8f49dc2a342eb85d2082c44282510696017c03f80e1051e4abc43682eb10b343341d483bf22c220c4457877f23a621641ba42eba50e08ac79642e984a2011c14191cf014a193417541eb812201cc0f582e911ea22b2174c1eb05d201cc04892a3009a038c47a927725c23e3247ac28f016248620f5c2e900e6024405881eb016223d478c9019008301041888e9891eb0a3c1f482ed117a477c8e48461a2c20ea48d141eb844a07ac44d42e980e60a3c04880ad0162038c174831508c223d47258f591fce044c07a90952032011c147805b008a1524434830710da029c8d5883b0a1a474421f908f0d7a441422090909c970a3c472811308663d0a47ac8a102262394456cf1901ce3f9a450cf4301ce3b3a230c073051e024407180b105d20c54230889fa45e3d6478c803f203111861478047243e3d6496888bd05ce0c1c8e780a7045249dc7c681bf20320e9c1ce88cd17210c5674e91351ccd0ba6174828f24321182174c89b04164134174912b0629226e14792191d39215e147830705ce22f48ef91610756152480c4315a50e0c5494e8045239e1c5e18385488a8f3dbc1068f2c88c33d641068fe6862b3a7473783b324e90ba60f58e66825b1dfc418409181220054039812d05d20c547a98fb90a8e3c2401b806b109e21dc96f8f8308c2214442d808d060e2154450806710fa3f7c11c826d10ae042c38b4857909e23d41a5885706ea00ac069878f05a21c343d587b5091a41d48369067068614a4362876e90fb0d2c08391a306ea0efc16887ab1061151e23083151ea60d2c7dc807f01fa151c1128fdf10ae48448044857847201e402d884f10aa477443b88a125be09b47c1865b0a4221941a1907501861c5e836867520e1118618a8f531f72082c2a38f09006e083c0358fdf109e041c128827d10ee06e42304547862a3d4c7dc80fd24e6028c0529009060e0c94145803b2422213c4288877114e4b7c14f8f830726045c8c7816a862b3ee401c806b10a221bc18a822b20110c5601c806b10a2229c10582111e1203f493980a320120c1c14591ea85d304b4048807320c20d041d59009051648448cd82aa825b02440398015062a3a447dc812d05d23c22230d2df1f050ba6081900905d23e0c230804105160e741088f5504550ba6804804105160b24839807900b604541d792df10f221fc41f8849087e0aac15783430d7a1b0c83a9067027f1504246412d9d22040c7dc813f047209047ef812d1f0504fe7489009008e01fc1a5810305d2095c32d8547027e1484145834b00f2016c0898045073a21a4436887510c222ac1a1829f20ea0c1c3bf83748a8f011c105912b1fbe08347a981bb022e058c0c8848586fe0e82174ce91059241cc804828b008e01fc1a5810300be3e0c08a83af25be21e443f886f10920aac15783430d7a1b0c83a90670a82038412890711fbe0ba4434889f1ea641bc0e491ac85d301fc1a58e910206017c2a080e104a23f7c10682e91ea60dbc192841f0f1a0724417873f2246124223ec65508f50c560489061002a3a447dc8073062a40241d582430682040c02f807900b60a2c15588b310921b748fa92010a423e0c2198fdf037e093c91944619f463d4a18ac09120c201cc00a83ab1f720d3483a900904860d0403c805b05160aac42488ad23e908ae0898868827f4b847a9409180e60054048813f0456118477480371c6a38cc20c833b051e01ac42791ab23ca458417682e708120df41f7831525951186115846108fa08dc1a5833b255d118607e807f0696118423ec84f24223ec2230c33b00f6016c8d5886122c214841d7865b1ed908ae1158245205208dc1a5833b25764842115c22b0a8e0a3c19d846105ce0d2c23e884f090a095c9574485890a4a1a2a3c22b06960cec12892af109e11f2242c33b00f600ec1888edd1de60454242447da42201ac01b8efa845711f41a5807f01fa0cec02d807b0a8e213c43085210cb60a3c8f282e7060e0bb41f291ab10ee45841d487170456407c904422b869603f41ba822b085d1c5e9288f6e8cb7018412b80e0845701348c4822b1136029a2a3d21101fa01fc1a5928700c2095c8f4447d86960cec12892bb04a203f403f834b2422421c29080e100c24a1a09fc091027e01cc23e8fc31dd200dc035884f2356486a23ecfc324da3f0c19d828f07564584457884923a6215c173806b060e00e48f78f36835f201441a413f812201cc19d807b00b6005409f80fd020e042c43e81af1e32425401b806b109e21842939098835f21f419d828f07d21184176413f812201cc19d828f027e) (q (ReplayFast.packedGroup 6 0x44c47281b1212d0786083827d04a249941154141802a041c039833b051e016c020819b03c2210c73c8ead02820f9e13e820b044a49f21f1c33b1135078600a810700e60a3c02d80410336010c0f08e791cce05040cf8e6f00c20f8c10583151f2e4a621f1c141020e09f20f0c015008201cc083833b03c23cdc7d881b1008a3f3c2a4803f116a0c1c7748047239e08a4175d2c9014d078600a8041033601cc08382eb03c24a6c11541e1802a078402043b1802a0104023810700e60cec14782e90226239480c80450362215c84b80a7116a4b22175c19b020e0784115829f84a209f2115c33b113d07860839266828308dc1288e9d02823ac2021c10706763ab47e68f63204a01140d88549007e42f41838f23116a473c02380430452029c84a851506961d6c1ba4073808201cc74381e103663f6a0f3c45708aa1f920f0c015020e01cc7438041033606b47a681b7034a412c7bc8117049e064c2e59045093e126425290492082413c34387b504fe159411381b98a1620b20a0c527012101ce00a80410336040c4d88072812301ec19e83e923cd01ce0208f4d00e606ac7ed4073802a01040cd90031e9a3ecc146810300e63c048dd9297207501ce0cd841e80830054039809101c602c4057804103723a4407680f101ca3f7c8368f0907ce3ee48048f5300fe05041a582511326419c25290730f6a0dd419281e7221a082c141414185163d4c01c811320c207847c1824f073a0eac15588af116621bc46b822b02820f8c10585f904fa070483741e1876648048d082aa8373010404880ad015e02c4039801503723f7c0f080f520da039c78480e3008e0baa0f0cfdf1f72390c722805b1ea6044c106900905160114115839d10da21d492391ab107622ac8a281e90af60a2c15582ad0d2e0a7c1be840907560ec43eb83ec8373210c0398091008206e47848fb9015e02c400a8f53042207841a582512012079e089828b045621b492391ab03ce4a2415541e180823ee40dc8f091ea60244058807320c208441d583ea8373210c00a8073012201047dc80b11ea607841a59009051601141ce81b9041608ac436887723564b7c1558f83075243320dcc28b2256473c7c1830703724b7a0f0d06107563d4c0f0820b07d74024145822b055646ac43641e1a256473c7c19009060e48041458045073a06e614f88ab10fd010604880b3015e02c40718073002a010407680f101ca06e47d68fcd1dd2078479b83e7809a0baa0f0c07f03c20d2c12889931f92129424c84a31fa63f1c7e787b50a1a1a1c2b241e19f860a3c0f08f6d0756458445788b723a623b4173830707ce08a41f587b306e90fae06f834d22724b4c7ea878f1fa61b043b743e7849e09f405181c1009e3f3c2568fc683c30ecc90541b98122010407280f101da02cc05780b101c601cc00a81e11de63c8c1f383eb1e32094494e8117234606e40c983a9050a16d48b0866f11663c9c224c9470cd50fae14783e905da22f48df91df2402118476e43e79d9e044c9178f1904a20d2c957886d253a0f9c10588691df50f9e128834b04fa0a0c0e092b71e4a3ca425684a30f6a3c7478f837522160c1c35e898083c3024402080f101da038c039801503c201341f383eb05d63fd21f5c04d044a0fac0529263119d0f9e0f08091008203b4039828f01620f9c90c8fe687cf0a3c8f7830705ce22f48df91df22c20ea48d1924921110786048804100e600540f0834b00fe03c4076828f015a02c4071805b07ce3d0c7fa811300724a2c12b80c313263fec7f786c523a226044578307107e11047f5804f24950f9e1a5807f01e20a3c05780b101c6094495788a507ce044c01c84491326143c2a3820b11124a1c1f280c3085e0efc418454784fa408494381c10946409a287c34b04a202c49578039022621b4033850f041621a2287c251069601fc05880e304fa0a0c34381d30cb6155c38b80a8889349e481243e784a20d2c03f8f63132649dc7ae8f2d01863da424c86c51eb626040278c208627485423b41e18122010407880b101c601cc0f082e9022648bc01c828f20320e742a48307062602a428788828627082c7c242e9851e48647ac41eb8a7212320f0c28f24324252020c091016201cc00a80411cf2078477480e71f5a07ac4218f3683c307847e180e3008e0c4c1748fad01ea0bac7e6431383c23f0c05880e31e6e0c4c7d88f37008a02c40718549060e218a189cfb1008a011c03f834b00be09440708549060e473c053837504521124164875b0ab21eda0f0c1e11dd23ec4188926083d700fc7d841e181c649b491b928280830244039801503d607841f380411cc2039c73d80eb1d5a0d2c14792771cde0c4c8d140418092038c02092e10a8d22fe0b4865304610106024834b01c609440e2827d050a089c0208117219a064c1db923907421a240b4923d115b15f42d5404181624a74020928687cf07841f3804d01c649dc73783eb1cf603d41758eac87d7095c90643e7809a038c97080e305d2013494580f5119e0bae966882d064a4a4a174c22505d107861a5828f015e02c417581e11cce4a04730811301d6039c4448ead1cf60f94128842f06270ea48c0859283c30a3c05680af0162016c0f0926b1142044c444882307d60f9c44280e71c3e3bec022822b0a9221b41899247235620ec0f4916123a2) (ReplayFast.packedGroup 6 0x21be03e80770c8e2b2c436c54d09f121a61bd83f2907720ec3ac8b4890771d0c41d88690fae1d7c56547d780fa01dc3eb48698e8601f403d891d0ec21d4c5188b43103e1c9c3e0840f1319218e3ab885d881e28c241dc74300fa01dc4b4891f0ebe20ea42cc15f074d215e4cc896490772b2c3ebc55109f11ec603c80770e2d1e9e3fd8b4f100e0f5c54a471788221b9e13282168b73266449388150b2a1bec22f86b28b271d5c41645498aea18ba230c91d1129107e02d890111fa2124432800b05590f9e03e852f10c10f8e03f80fb01c10f2e323863e8763257447b42eb809e0292174c3e908410a7e27084e5089a445a133c0590b7a268c899817e84571a8c39c42298c9e08d2112c047014907861a687ad037314ec3c641b18b0a18e20d6c253023e08020cfc7630a3905061d68176822704941c0820080e71a7c01940458b0a190c31c40438232093410e820080831d4c93d403f840208140938638802b0054020803f2066010c748804503663f7a022c0431d22066c0db81a5035a41bc7c18f53049e045c0c985cb20ce041c24f84a5093241b483990650f6a1a1c2b2827f0caa06e2021c19b0206010c7ef81ab13623d4a021c19b008641b402280eb083e3c22021c8430336040c7a981b1033e41bc0218f82808b40241458fb920da011483d406980f2016c1a08243232901160cd9009036201141ce906f116a419420f8f09042213d4047885d11520a9201fc041028201a401f40438d0e093c142403f8282038c020819b007e010c73c8fad01ce49947744043807e050405980af00e601040cd8043022639ec1f18267034639bc08b82570322064c75883a90b6a458422488b2822705040718041033626c2021c33b07ce038c0cd91ad008e22840f080e7110900fe01f8043108639e2021c03f0282038c039828f0082066c00a85b906960944142804310861a1c75785930352477c2308e6e80870504071804100e600fc2dc8251033609f411288431cc203ac756403f8282038c039833b0082010c73c8f3703623ec47e78045116a152401f83071dd2473c114804722320baa021c14101c601cc020819b002a010c174822b049e044c13e82850c9e08cc1e5829f1ccd044e17483e304560cec147912b0416044a174c19b0d0e0ba4128828485d30cec1f19119008e227a021c14101c601cc020819b002a0ba4021824f01d60ec41a5827d050a193c3738e61105a0c941ba87b105a11b9e127819b01c609f4142864f04660f2e1a5833b051e01fc42c865a876301cc19d889f00e60f8c174912b041608a41d842e98282010417480f503463e6a174c14101c601040cd82e9079626c473d43cb85d2050405780e300e60cec1478041033600542dc834b04a209f41058225044e1b9c1d7811511120f942178807106220b43d383ca85d31c5c02082e91ede067c7a142e9828202bc071807306760a3c0208015008603ac174834b107609443eb483b9cde3cb476e8b971eed1f5e0cd827d0416045444483e5085e201c1e488310fc61f841c4838b033e399c767805f116a01fc02380e10066150422e42e985d2487c7c642e98676067c1744717828201cc020822b0e2e3dbc0d48ff68e2f038c0cd85b904a209f411286e7035242f40758f248dcf3e6c0758edc8b73210c1f145478b7205fa115c22b1eca067c7ce422b836206a4796414180820504115854703663eb22a3c22b028201cc0208547008201cc0a0822b0366487c7f3457b8d56488a2a3c33b03664aca287c6e10dce1f9222bc74b0f3908ae0a080730082066c00a81070456143c7e68457050a1a1c0db8fce88af041c06e8251049e3f0c7b68fd1034e115c7e791cb24b5143e0d68f37020e0cec147819b0a1e3f0c1a5825104fa082c11282271dd206945e0882d1eda0c1c8d18375077e15ea287c33b00b601ec1d5916110923f44293824b23e9115e19d805b00f6091c1d991e084570054083814100e60cec14780410336115c1158547069609441428687034a143c8d183a9077e20c43d683cb86ea0c1c1e54547802a0104039814104561c5c127921f0a8d1c5e083819b050a1a1c90f81b7212d143e0db8f9c8457005402080730282115c08380670336143c1a5825104fa08940d2822b10fa198e3b0832c845709441158f9f048a421a2bdc7a71061151e0d28f8c8a1f0cec02d807b243e42540d28f8d23460ea484c91ff22c1115e083819b08ae094413e82850c9e08cc287834b00fe196c2908547048a06b47b345478696421a287c1a5035a3cb222bc33b245e06b47ac422b9f36149c7cf414180e60cec02d807b0082066c0a0822b1cf239ec11c83e707c606d40d18eaf256239ba22ac65310590f9e73d81ab1ccd08ae00a810300e601040cd89b104563eb40d58f368457040c19d926724d607849268f4b03563f620f0cecf03563bca0a0c073067601040cd8015020e05040f088431cf208ac1f3431586960dd2115c33b051e016c03d823704a2093c74e8e6f1d620fa408a83b30cc649620f0c107051e066c0f08e791cce08ac105831504a20a14343829f83623aba115c10703360a7c1f141e18676078479b8fb10456082c9268ee9008e44640d88fce8457067c0d88f6d1f9e1a1c88e41e18336041c0f0820b04560944142868524ca08ca1f5c807106108ae19d828f0456011c88c811385d2))) (q (ReplayFast.packedGroup 6 0x1fc2ae851aa3cf0b7c7984f3d810a020431e4f3181063cc48f3820f04223cf28f3cf3100fe020c762820d1dd9478637d86b4a22f02140418749222d472e2628720a393131431551c18bee46f62ba8596a37702140408645237522fe03f80270032020445f822ca37715fc31f47118e22206a368c6d10fc946562a29189931a212c3cd51818e920b7c1f9872322d7259c46f514592fe2632798c07f010602047718fa704263cc289cc41b150544d634d87e4a26720ec391512b904610240745123931a212c3cf511d810a020c3a2874b222f010456850cd810a0204777509d942e1d24538509b968a1d245195099810a020c93f5065a0ca2d5c3a68a34a0cb1d143a48a3a9e7f208c0744eef8b0a1902772c07f01023b948328f3f04223bba7d4c0cf004e0664068842f035d3b967728fa8a12f1d2c4c850958df60b42842c08501061d2484250918ada146a847c3d71519422604280810b0a18fa843c0cf01a210ba842c041153141fe57185f5162941ee03f80810c9e09dc1184a4787ba291a83acaa520e70f3c53e5071909a165a518ca31135941be75385949e6720844aa4ee59e66084c7725065841a083c764504d84223bda825c04f014d41263e487d30b7d41060c5857d0ba903a63a482df01d140ee46c83ec852f0a5c14c87e4a06701ec19991f48ad7042c2b550298a5e111c3628486a04f04547c2502589be13943238f4aa0430d0412588648ce305541d3466b8ce219aa80fc25507f2080280cc1072013094407050038a8212427fdc7b50a7215a27f7c2511f653f460308fd09fcf16145654fdb8c9e181c2be916a9fb33e7c070808108013f5627584e91d953f4e425899c834f3b4c0d38eba9fa301942e94fcf8a8220c27e4c10901f63b427a7c33506723d3a7e3c6eb05813ece1a5842e9f47480c0464fa192a626427cfc08306a203827cec7550e753e5e32482328223044408a8ebc9f1b04941044f8580b246f2173c333051a0c241734f8384a6047c0cc4f1f8a7a3c7a7bdc23b238205f27bcc25507f20d442174f7787f243b27b7c46104313db619280fd014d3da632a80a104693d9e2b4868c9ecb193c78e4c11882230427aec3ad1ef53d6e2b985df0b2d3d66325882c9eab192c2d54f4d900222827a5c5850c7505b608c820082cf05b400d81669e5b22444a74f298afe16aa793c649119d3c9607f856a9e3f114c2464f1d8ec220b278cc7590f793c0628185649df7263442587a29d6703fc0534eb1809e141c2268476903b1c4440e4eaf8fc21ae2753c92b13213a963ff88189d3b19142bf85ac9d330e042004e87924a1652740c57f0b6139ee23785b09cf3062c737c80d0bb5399e40683c69c9715f42d74e45931a259c3934e438fbe1ad270fc57d0b59308623786b8978320340c583c6972f0bd42004b4f924e23725a4c69d0e712d0e3238b3189ae18e258cc64915952c1644b899095d3253c33b4acb83ee18ea558c6a1006528c6493859693731544431c74b09f101ce3508072907725844d347a78bea165c2ca812b08be08d428f82590a8a19fa2dcc57f0c710fc64dc8863107624f4463807700f61d0c3ac8b4907e22d0c3ab88a514610fc641d893d12ce1d643a183f1166216e458c864300fa01ec39287650f4e281641889818fb618e2431c3f1166216e458c8643107624f44b389b90eb22d243d386390fb620c4431876513022d0a4dcc3f1166216e458c885d8c8620b22dcca05105a16e43b0885c8b7328142dc8b4915622d0c3a2882d0ec226e45184a058b722d24410883b127e0fc4598864f0c9a192c5028acb15d21d2c3f4841113212ac65588acb0b722d243a5882d13721d5c5184ab187e22cc454ac64d119926e641d893d118e01dc03d88a4930301f403d87450e4925be32688ce92d30da491345b9907624f44b3875912760fc459888cf0c9a192c5658ae90aea25a441887d90fda20143fd8b05169e178c2dc496980f61d943bc90eb168523d612c91fa91cb1e043bf80e104f2235e2b1868c90df1e04070427984f209c4070483b87e22cc441d886f119f1d6441648a586c60c7244fc3590f1921be5a483f1166220ec03e807700f621bc58c847b15961d2c3d3863d0c721f6c41a88310eca229444f8b42914b09541ac83f1166226e403a807d00ee01ec3c280e1105a1cb478480ff07c61a323d3c47b159622943d38875106122f609c8218914b2d243a5807d00ee01ec5a188a50eca227e3928969123e227a452c7a71061227e2a784f890fb1e3443ac72b105921be1f88b31107601e403e85490c5e2ba42b88579160a201430385d10d12442c2d5483b80f201f4321864b113d0fc643e83f111c224fc41d8a05112e1ec241dc07900fa194c324889e87e321f4437882710761e9c03c807b07e2281432a8acb0e961d1c3a78b49168628c434e877910661cec20c82f510e90fc643e886f00f201f43d8888f126e0fc45a4874b1596191c328889f9632152457443f190de209c3d3807900f6227c20c83f11562109454a83d7169e22863888816913f1e9c41a489b91b2223a444c2f50e7522164d3837b11b20fca441d1f7102921be437887d907620b243ac3f1156121be03c807d00ee21bc50286530c9219545748b191596152449e891d10d921be03c807d08221ec444a888f1132247449b886f1632208431787c31051) (q (ReplayFast.packedGroup 6 0x10a46a78a9d15361e2407081db081e10442068c65181a32d404a8279046a054407441db853e1f9c3f987ef035e475c00b8137084a0d6454e84291536353c3c480e103b634742af868d04f603a20edd1d725721d943e387c90e8e4acc4d38961256104de3b2864d0c9e190c09b84252572303468e8d4108224aca09bc7651b0a35846be8c170f064acc6c44017880a0f9414f81af23ae0d643f787f30e52005c95c842d03b62d2c5a38e050f0a077409b8c3683bb0a7c0d791d706b21fbc0ed8b4b0fe6005c95c842d168e38143c280e10e5237cc20c87cd0fda1f2c3e387e703be0fbc46e88e111c6249c44b893f105218bc3a184bf05c62c246e481dd05c236aa171c7ef0f96192c3268dc907c636aa0edc29f035e1fcc3f791d7002e4ae4216872907ca10643e687cb0f8e1f9c3c487831bee076c61d81df07de237447088e3124e225c49f88290c5e0b8c325864d1b9a36bc1f1c4ed0bf21652171c4bf0e8606bc8eb835916a62d5c07087ed0f962c246e681dd1b5e0b862af868d07c6449a0eec4f109da085c47a859483b706bc8eb83590f121e0c5a98b57026f193c13c8c1b0d19005e39483e5053e06bc8eb83590eca1fcc3f380171a824acc68e864d085e0944345860f01d30f845d340178e520a7c0d791d706b21d9420c87ef0f9a1f2c3e387c90fce10b400b864b0c9a193c5e98ad313ca28dc592878901d22c8c5948b271b4203843a380e31052269c4c888e312c224ac1f683ef0e420b8c17081db03ba130c26088651082119c09b859881d3193432789e515a61f343e380e917c220ac95981df15ae0fbc07088e1112e283434780ff02160cba506c64d0c9e27943258bd304b209ec10a813314192c966f992b31b55005e14f81af085a1f343f387c7083203a439491d70eca1fbc00b80cd0a761e2429f868d0d12326c6f9860f256609f46d580a10ec6449a00bc29f035e1f343f387c7083203a439491d70eca005c51d8b292566445456b40178fda0a7c0d791d706b21ca438c842d0f1a2df458487cd0fce1f1c20c80e9002e2c9451b8688964b0a7c0d791d706b21f9c3b28ad301c2042451b868a95a72b4c9598b249837038413c80ff15e12f8664792b318f92f4e6e192b31b292bc611882290232082251bc7e7053e475c3b2860f07c228365e992b3176d279661692b31835005e1f28be10abe038400b802315e228dc5928fd1041243f4307868702ca28344f281df04be48ba5f0c7cb0f8e1a3434485dd0c1e2f8489385170e861d8c22f8991243232125f0c3e301f628dc87e827c96fb139475486a50b0e4bac2ed472987ca0a7c0d791d706b21d9420c87cd0fda1f1c3e487e70c8642242c28f4b008a076412a84bf0a7e0fbc6ef88df11c6236c3078967105223bc5f080e90e521d1c16b842f1e7a1a3412c8043087a0f841ee835b17262df45db927302260e925f0c29f0fda190c84485851e96475c022853f1bbe183c3f783e117c14ae66a787831aa52f865ee878317c13cf614f87ed1e7a16147a591d7008a14fc0d7825506b24ae42ed928b00ca114c3c180e10abe137a95cc29f23ae14fc0d783590fda0edc32d855f23031f946f1c53f0e62116c26f4ddf835e475c1ac868b0baa3f4413c81ac9613475c0d78607203a1a2c911868923460edc2be85d10b56442c37087e4853f1fbc3f887f30fda34dc5848b0b1bbe0a7c6eb883510621064215842d084a1d943c487831ae603846f184050c861fc43e687c7101e1f9c0748c8923021d0c3a38d990abe026434686890a3e09ec2378620a3031f343e387c91052269c471896107de1c840ec84bf0c790a7e3f787f11bbe1fcc69b87e723021064215842d084a35cc2028b0b16121fb441887650f121e0c14f80e0a56f09e4946429f9bc61f343e387c901d232249598d990ec60a7a959c7c70f9213143a3898d12ce1c828c0c7ed1069452e1ee8ce8984b259c49e429f8abe378c3138c252302322404c829f224d30960ec81df22963092958d1d70eca353c6a08783008a354c957c4bf0e414aae0308193004e0382952c77b2547200c418529d8fde205294dc74f09ed4a662be9297901a1f92949c18b101a4a2a946c64f0d194a2e2c286391e3e176a944c2511f3d4a0620b9280a50f20ac942c231045e0134053528389ae1472940c74f011649fe4c6891d09f949f640685d0a4f70e140a683a4a4f346bc4ba52778ece1a5439052738ec60284195526d8c2a3a72933c04f0155250e0428083128549961ad879ca4c701fc0418662a4c3185c40c5259903e426455a5031810a01fc96c4f7fa0620ebc7bf52518ca211ea926c7f70d2a43ca925c649046122863fd88a09f2b153c3cd4edf810a0204324863c9db73e5476f84e91db53e5627584ef1f2949262a891b6a48f118c83752419d4e3d6a91bc61d103148ce75391c0a45f04cc79752278c1a3a928f4c64d23d12c567ac8b14a44715f490fc8050ba92cde0428083166d42663a89098966f010459b4987930e48664958594a41b165c4958986a417195428d51178e9e445a904c6511199480e0ac83a6a40302140418040a3ff1d9420c8832a3f71f841d051f782560e9a8f7c6431e7947a63ad91e8a3d702140418747008228d280ec64b0c0e387a807c52f0ee625248fa4f1b9e360c4480e4f0f86220c247874ef99df20c2c80751e9810a) (ReplayFast.packedGroup 6 0x484a7fdc40b22f53f9e3ab92e893a317744e84421848a10827e3c6472505151e12485469e4b042c7fd4e4d869640620a0c24702811f5e3a587d6935714ac4d549a9849626a24d2c33f1349268e02e89a293df19244f74ad58c8a2b52263c523098d377e32a8dde961320145844b558e8a49da5a4c3571f8d2c7e3248fe68e5b101c3964b078ea62d22576c74f23d52b2e411925895671ccc87f4a4f869e3932230c75308c128e627084df006211645658302943f070489d4a1b905620c441b87db07f218ea504c7d30c5d27be0fb863c93c320ac48dc1f70c761f8c200472d80f201ec434446188c21cb43ac8b548e5b293c23087eb143e1cb440f8743131a01f403b807b123a259c27d872708be1a4c34a86b70e160fc2396c4130ec21d6451c47258aa219da230ca4f08c21cb43928a1f10561d0c03e807712361f5c27c931d0a8a2784344491b923a286a230c7530e4a27bc50f87431412246c98e87d708c21ec248dca1f10561d0c03c807d00ee246c344868b0a8a096427c8461042d246e3928a1f0e864c8448d8aec8e5b287c273882b0e5a07dc31d863d0fb61f8c2c584010e5e137c48bc53f10611cb63a987250e5a4c7450f87eb10561d0c03c807d00ee2c7c410840d131a264448e893f09f215242a28aed26421a22396c7250f1e287c27387430cde15443eb8917123a24dc7928ab310621cb45834f258fd62c7c410840d13192c1e03e807700f61cac3c2906d1e4a3c22559c8050ea601f458390d1163d286e3a1932514361d5c55953258fd6208c203898c94374c94203841314354c963f58743131a208c3a98ab2a6471f741fd49ef882a104c504875713dd27863928a1f0e864c8499187531237177403e80770a9e118c27c891b124e166c8a08135160e183c4f053238ea62bb2990c7250c2618543a99320a63f4c7c40a532196b60f7c4f0531f9332246a98ec75316691c96206872495ab07dc97f47258e8601f403d87250e86207c3f5883a943f1fac3a1807700f61d4c3b087590ebe2b3c56a8a1f103e104c98dc36321d343a418e4a75870e0f12527ca750ebe293a53ac07d00ee1d0c3ac8a750a9e13e448b89610ea629bc3ac8a750e8601f403d87258e4a49dc3b292a307e14c663b292a2a62f247c4c153158df6205a989c3f126231c246a0530f8832119a986c3dd13854c2e34e87530d69466e158919b00d54c263f183c8a60f0e041fe5011832e40440eb51d181fe02a2859c53f06a61cd43c6504d85160aaa0eec28f03b93ebe40285850ba130462028c1097070f841ee8b829dd7105420b8c549d733bac8268fae9d6f192c2d6499ba166266a4bbd0b31d6e25dc75c50b3a3a242ca7d1c0371f454c168d0817ca6070a2c1a082aa844b03e411253018c864bfe2bf863aa5fb1f9490a92fb8d4e00ca97cc44b21bd131e22184e9098d4bde36c813ea1e30a4c87852f586820eac4d94fa381ca3e8c03552f1836603b403552ef87d610ba975c7550d52135439c52e985ea0ca2152c28b05560a9445388aea5cb013c05152e180f2045412091a48bcb17942f585f11b8d4b6602591aca5af10341bc90f291eb1b1447a52d38caa08d2968c6510b614b362ba8594a59724944a7867ea593265c2ba8e86a58f0a2c5694fa19f4219fa961c68110594b061d48f788b1f163c3f24eeb8426083477552bf84924aee2de8178a5733a7423b52b38c8e146a958c6531c3d497e359924f8fbe16c2923c6250c4619442be85b093170ecc4c5522f9296220290cc2df21a921364268814800703bc19a88611f0a213c001806aa3a3128c24f84a52189461e14789b4a3030cec8e85041901a4102893c011090d398e75684ef1cc528de0fb8a3697c3201c5f05049a0921b1a88ac0d9018e1ebc2808568a16742cc25984b5216d42ce85884b72165409e492859a9ee3211c4ca4f3d8d361ad273ec7df0fb2175a37bc26514211bce37b87d90de539ee00684869ce321dc0bb4e698afa194473d4df789ae1ce26efc7630142147a6e6c241204d323e4028c8e9b871d6c3a884de9b0b15cc8ba4d7d8eb6463a6a0c7fb102d34462b9859495cb07540e989d582a20a1a4e8c9d113aa323c57249d193ba275464785f313a127564ea85ef0c022c024eac9dd0bce2752647c06500c215f42eb4ae58bf6180457241a9835239a261dc2b3234205fa616c801102d306e32481f7045d305e324882c97c3018c0308425070e0f325e9c761175f3abc1d04b7d80c601841bf83c896a71fec8c34b4780c2017c5a38e71034639f25a3c1b3034a3dc2593c06500c62c9634d86f496471fd492f917495e315cc8ba8677125e2532569c33513692ade0d2924e95370c1451bc38707f92836324823493cb0a2c47ac34305592386897848c8e831a8c3a0472996e20f745b444f181ba03340e0828489db141c261c44d09b9119e4038832884318a40f643e384960d1421042e3848204540bf42e180b209248fa429f88b61f920eec33b0565076e123817e826f11d435c40178fde1fcc3f687e7053e06bc8eb8359002e04dc58481db1b0a2ae455b8d111ad61e243c1842d01c236242fc81dd05c235842af868d04f60f845d742e18f961f1c3a3924683bb2ae455b80e1081e305c2068c6f04f2330404a868d06fe2bc42af8585230201120edc29f0fce1fcc3f781af23ae005c09b8359084a))))) (q (q (q (ReplayFast.packedGroup 6 0x43848968d9aa8d70d8c65054699042207c6fc50f99a8634e468f8d550cb243e2a33c55328bf131457453999042207c69f5121a73214725ebc53709c91ab632986ad0afe07dc2d8944d02a60f3c1ed8ba08d5b0f743298bd70b62052c0a9815d28d61ab4974945e8d5b233ca3585ab084e4f043fd93d70c123504416945d0e121ab43c690030a7e11748974bd7a7ee11f432988cf18f61f6c20694690ae20f743f5842708524f049eb91211032167c6a087090f1a0334142822f03b22f5c1e79466a8db0d4c41950f188ba00ca1e6c387084a201c87883cca8d70e1c9c08425100e0fec55987e4a8d310949fb5467903e34ec68b9465934e24dc87054639b5e1fac7058db11942154420991b6a8c3113426f545f97b60f446a5545d871a1a843f2529b8fd6380c6d48c97098a104c2a791af2535448632991208ffb1bec3fe4ae98cb22ba48684c7b98f61d1c3a4874518f94fae30093ea9b5f36bc3a487451945516ea2d87470e9231faa2dcca10e9e36c2a2cc7490e8a3192a2bc80b057a1a6c38586f0a8ab15f430485aaa8a70f749e054518dea1bc4a27c541091551060ec862ea243185ca20470f8e1e4482a26c387084a0ff2a25c387084a0fea9ffc82127fd4f6e1c38425100e4f6aa24c551011613e26d7ce0b0e9a328264fc80325f931ee63d8daf0e9e327a63dc74b0e9a31eaa23c5bf126624eaa22c53f27ad510e3f78882a883054c2d94b7b87be2dea5ebcd4707a22f5a5eac3db17a950fe2098beea87b054c31153dba7b60feaa1dc80b0d4e1f92a1cc653119d50de1f08b8ea86b4f1427150f1a1e20feaa19c40f189d50c62078c4ca85f103c9f5542d88e2147aa15c40107fa0d4417f4d3187ae34c2a14c3872531220e3f38882a84f1f841fd542582560862373c08b0dcd508e38986baa8431a8435a47078eb21a6c38386b2a83f0e7418f541d8c8a233aa0dc3cf18cd506640487e4a82f17742d6541587ba336a478c8f110294f163ac93c4a827501417f54118e92321aa07c387080550361b7832ea81715d49e6c5731bb145462319150947328e43ac93cca8131bec6a054078822103c5f354058d421ae2a01c6930d6550061f08b8aa7ff15d48374c6187a631829fec3d318bd4f2615e93c8a7f70e5c87953e1881e26429eac64d27c14f369e293cd09c928e63ac93d4943716f476a49e19056278451c853f14354f568ac93d4a7f307f4214863b27ef1f6c41a53f587ba303a9f9c99d12ba1b1a3fbc3790fee211a9f8c3730f792ac635d86b508e62ac29f7c5451f41481690287bca7db1c4c3de53eb84d23e82388c7ff0e214efe34d880b277d18de31b87e4a7d3036c13e506f8fd241ba9f3c58527cb20340c585d4a7c7157434653e18aba1a229efc55d0f6d4f761b9836b01c14f6e8788a74a7b3099412f8b8ca7af1fec41853d5a78a4f3426f53d38fba205a48dc64912354f462b98596853f116414f53cf87a631629e6c5370a7e1c4c3db53cb8e921d1c62244fb811613ea9e4c80b14e94f1e0458991123e13ea9e2c45b089a4f0e38986b2a70f4e1c9d38cdea70f0f749c353a587ba4e929e0c3cf1a954efe15e86f4a77b0dbc19453bb9c020f7467b53b9879e347a9dbc3d7194d49f6737927d031618929dac58d03fe18ea9d9c53709bd4ec621293af900e20d29d6cea70b354eae2a68fa0a753114c29e84dea74f0f3c69653a5879e303a9d1c3cf1a854c8e9918834a7430fec12a8202a73f20143f2539d8a6e15b29cdc5370d114e6627285370a3d4e5e0a3923e97a30f845e8532d881a4cb29cac0430d154e4e2a9867ea1ff4d2c87f51538fce1fac53c43f3a2a60fca9c8c0dd03212ba649c8ae8a71f00bc00f8168a71b0f6c5f1538b8b0e00ca9c4ccdf270f0f5c654538587ae32b2137c26f01c14e0e22d84e4a703109423347a78caa265c4cf892512a61e9a9bdc3e11721391629f835326f5282650487c10f861c9c612862e9413269c722893714114dfe40186f8a42f116c90b45058a0a20b29bec2990d694c3e3b2930ea6f70c1401884e4a6f310445fc53778dfa4a729bac70310294dae34d936aa6e70f1c9b8c253023e080a9b7c3cf1aad4db61eb8caea6d71c2c3775369884a49da9b3c41117fd4d962ee85d0a6c7099410d5361960a086a9afc7150d754d767538598a6b7154c7d0535992c625ec3cd442388460f1a9abc033071e4d562c487e493371fec0964977933625da8a8c5750a9245442ca53538b120634737535187ea20d29a7c3cf1a714d362fa859aa02340440ea4869880e21a29a5c3dd26930f3c5505347881a4a7e94f843ca68b11fc36353438e8a4ca2965c5df027209949658f5aa68324ac3f8899f10294cfe495899f22f94cf61e78d54a67710445fe533988e61ae299bcc3f0272374299ac7e70fd2337a999c24d01c14cc61ee8e009ef701647bd4e45903e3912997c2651f414cb62088bfaa657099410a53298aa63bea993c26916d13cb6132867f1e5a0852990c293069e0c1298ec13904ca3d1a974c7fb10694a0e4cc8814a4ef0f5c6595259996a0f5c683521392ce2d528f5cb9507ae2e02442c407104622128bdc823103e32fa89dc5f50bbe33aa87fca7907ae290a787c411080a2fca048c24301213be67878ef8a043016c810466b8a4e19aa820c60b2081099e124826685d30cf41745019866a) (q (ReplayFast.packedGroup 6 0x161c9cf49d787c2275a891c363081e448aa4bc5870fc9451629b84e0a1eb0d8c8a2462da1ea18b25e3c5e10bf62f1aa4ac5e70c022eeaa48c15b0749459e231854d0be6459c966548592a6260aa38d491009e08ca2e0c5790cb21702a33c46320dd504e2628b5493c30d8c3ce402596a600924bcc6c905ef255c4bc4025804a0bdc23e81f70c9218ec31e87e313c210041fe835128254f3e3f8884d22814e9e2319140a7131d944184845908a04f26f5c69b0d6d31863ac86ba85ef11f417b93cb004a50046308deb19a6337c6798d050aea519a6f5c2f708fa00949ed8c6128024e249c293cb276e15d42318deb27fe1314a42538985ee00949ed938898c34f2ca008ccb19ae33b4231943127fd0bde9ed847d004a4e9c17b8c61104e104c9e78c91194231fca37c575098a4ff62f98deb88c615346f553cf88264ff42fa8413104e4f3c1e9857518c6519e231854d098a37ae2ca84f7123a24a2630d3a707ba4e8ca2d93b918c20f3ca3d4c6188c64ffa17bcc611bd6324ca378da91c02519c23192a505ed51be6f58c9328dd4e9e01283dd274d31862098c61192d51bea3887eb132224ac1e98d17233234ea9e5d3cb28de3142316c5750c595246117823301f6029aa46c57120dd504ea0982ff2917007401884769bd7208440f8dea9b4b1f2c8374c9399261d1c3a48c76992736943a78c92a90f11ac35c5483881a103c62a54818bf647aa7b8c7e70fde1a547b89376a8ff1fcc3f78d26a8cf51a43f58d4b192e37f4a338e0106f2104c926547b8be6352aa38c3d30bea4c7aa33cdef0aea371aa00d3eb19f617cc66f53eb8bfe17e466b531f8bf234928f5cbdb0be62f0a8a3d47523d543e61b18efaa12301fc04280c501a642422f5c57320dd0f362f585f30bfe0f325c0d47707f517962f585f30bfe2f0c2f28dbe8bd72e042fc85ea989708bc7c181d0970336dc2f68dc693a3122c37945eb8bc237721e6c5e71b7d00963298025079a17aa012d4870bd62b5423a846d08de009432988cf189615f4402915f28ba4a6c5c089d121f12e068a3929b21f22f845c08a78a28f299453190f8989717ac237865315aa233c2b28c7b08da138c22f8025228e312c311882d0d62519c9f58553217a431498f8d0519a61314679531f8e064faa625c45f18f6451ca33949320960764a0093eb0aa6312c6828cf328be33aa625d3eb18f64f6ca4887031895451e6768ce3199633dc67d8cf928f613143f885ed0a9e4c7c27b504b8ca6054c8a3904b046550066648cc70af25002a33c5ff0bce33aaa00cccf19a651c4a3f93cb0fce43d22f5cb530bd54fae6748cd119e2340c262854d15d1180ea2284e08bd7521c56a8653119e00949ed847d0bd615f48af85ab0bba180ca478b8197021c0ca414b81a92631eca008b810fe6519a5c0c7e7194e31045c08551081e4faaa33c815110626744cf884b12a651c42a887a3087219faa00ccb5290252322f5c653004a17aca00943c9897524c40a8883132e521449c9467189643442629471881e3112625c40f1895519e2078c488c0733ec65783d9171917ae32985dd0b66054c3018cfb19d617ac5ca54018ca6233c012847d27b65004a4554638d2a1d9c3915401a80234146798d0719a6519c67554018fc61f7c2b8949128021bec35b54018fce524c63d88151106265ca40946303b24614a389400a927208440f8ceea9231fcc3f88caaa91f2e541ea8cb6a91b1fcc441548ba6da33eaa00d40119e619646755401a9161964a00548b87c22e22a1ec5ab287a16c2a44c7030dfe3402a43c38102be0e8aa41d483172552162078c50a9070f6465a46038c062e342f88ce2a903103c62946038c0617a45c4547f999e332489690e1198d51f63818d02a8f71c0c67c54798c4616aaa37c74f199d518e49c8955081e314462290e11895009656a8024991f0ff41ff808328ed1ab6040808307fd00963568653004a0f3641686b11a810096356847508da11bc3298393004a4a6c1e6857d100a517487c80c701aa323c82582850b4e08d29a5c57d273d0f361e69474a53703140678285117d43e6a3b803303e650aa1e6d44d03e60f3264fc6050bda2f1a1e6d44d079a07bc0c942f7a53637ba012c65302a64e448af86ad08da11bc23a947927b64d2ca3b947103e600cc01290f90b590096a3d86ad0b3a17743f5846f0ca6233c2b2840d28f24f6c0a9939122be11b42718c7b08ea0094016838d193e0ff41fd848f03b207bc7c182d705ee518c40f947d04ea03842a1876507ba269c49b89610e461f4c34a946f1be9518e1ee9462a8fb08d482580f9039951ee356846f0ca64f6c0a9847508da51ec9c8947d04ea412c11981f3269600caa3ed391046a08bc82581f3018e00caa3dc429084e1ab42ce846f0ca6233c2b293db02a64e448af846d09c611d4012802d071a517464f8199105e123c2a18fd904ea01c40e65463a8d2518c6fc86591bc951e69ed9452a8ef0e341c78032a723020403f82328d5b194c356857f03ee16c40a98b53272151561428230a7235134a3a46ad8ca61ab4a2a915f28ed1ab65a986ad27b6194c2d8815328e91ab623e86aca1f315c487c4ea99d5213849c885daa8ef4f6ca3ac3dd079e0f6c5d454738aa6435a356c57127b61ab487cc7eb07ba10341e790f8a8e3054c32982332856451c00e80a6a8df) (ReplayFast.packedGroup 6 0x4248f655b1ab5a20d4128883106b210bc1ed95b0a9bf56b441a825110620d64217881915322a5c1f08ba504f6038429d8689038e45a4a6f546d90660d4ca3683ff024a080aadac3e1174956ce3ac87130d693ade30a8eb6ab5b1fec6aa87dd07ba0e8465955ab881e0d8c21e48f19046102c4aa486f8efe21ba40cc64b1a52193468d864f1816190c9cc86830d0a20ac12c84112b5a56ac128842f11e220646aa83dd2b6344c465948f188321fb44178803100a1fec6a68d351aaa178ca818d530f761edc1ad86fb11e210f2ad5c82b0d0a190c9cc864b1a52193468d864f18161044ad68a99152e06bc41a883725d234d43f688031aaa178c6a683e1174a09cc13d80e10efe56aaad7c3e11aa956b6ad7834b06b2475c9eb883125461eec69a8d550fda56b2ad7c1af106a20dc9748d350fda200c3c08d552b5b178c6a695ab9aa6540e37e9502899f133c31c55a98a7620c2ad3c2650cf1500e4d689270b2e41bc1cb845f280643caad2d5a51c161d2c6d855a58e8a1d1c6d955a3809e01441164f13810201fc78955a180fe021428e559f8102021431f559d831a1752acdceab26a956660c183c8ab2f0f741e78aa4ab2b1f6c3ee8128ab271d642399422ab231a6c07c506785be419aac7c9ed07b629f2ac6c3e107ba271207cc80b057a5142053c0f9014d562e34f846d0d654db6a29936cab131aec35a869f08ed51d68a39474ab0f1d6423a942293bf17fc30289deab0b1f843ec83c6ab070ad414d4851a3522142abdc6492af51ba637487e4ab0315d42cc557f90161bd2a8ed31f2a3954e623a9538a537194c9c88153253555f60288168aaf742248978032aadf09441165505806607cc6475497901a525aa77ccd7259a33b21b4c32d065e0da41825455a2563792809c2350462052480953ab880a310a8d7c75910bd416e23685810b611dde3bb873aa0270204019500b8102020c20050058a9a4ff427b87d1235d3c163a793aa9df33be482a8f05062e4012789c0c5019e5152785c0852add3bf677e905b1e260c448094efd9dfa0c2418b8f0a9dfb3bf4185900a83eb07d4a8252978b0a4a5a4e8d4ef13a14f169e284deaaf30d1c1a6873aaaef0d1c17e549f8192527aabac253032555ce129811f032155c612a8208aadf113401954fd89c61a7ca7e52b5880e4ad281dd03b124555b61a88304aad7552462a445988b21372ab4c7e30745559e1e483c52acb095c0c9531f8bfe4c7aab1c7650e754cd63f59334aac316f46e6555f8bba174c1e6555d86fe4a5aaadc185039d44be2c686492a1618ec26f81f5225d4f36a6693cd1b8955660f8863aa1431ef485087b8aaaf202c75587e4aaab258439155538896550aaa8c1cd0c41553e1bd912a993f17fc64f554d8792552e09187e4aa93330c16f8d04a6ab20349aa51fba3f61ad2aa3c6b50fc21a7c35083a52a8b0524019554387060e14019553988da54e2755c3891d55494e0279252aa83325c2f98c868b9b17342e387e4aa7f1614a85553da9e247aa850c53b0acd3aae1c580329ceb39d42de8eaa9faf41e485083e91fad000e02d8002aa771f2c2ca553982be54d2a9bc2692903153433f51eba90247ac3008dc6aa6b49ec1d28383006551be3a3946e843f087c08f81ccaa6720342c4838b0fc954c632990d90066052c2d6552f87ba5002a96c18b27ca174c2c3848caa57028490555298bda2e72a93c18b078554960a883a6aa471f8c1e255218c4a39e430d48858fd62212a8fd40107ba0f3ca8ed47b1a59546e86a8d6caa3335fc86a8d42aa2f153c86355158e964ffaa4ac5f32929544e028847702d20dfc90a54b1a96234b2a88c64903e218faa87c18f1cdd54363a58d588237046c08e87e484eb033406e828484df09d4137419f8caa067aa85c6490c7154260c585daaa0f04842eb4091851e0242a80c54d2a0154162c6863aaa071d2c44154ff85ea246c23e94feaa03118c2f990a6a9ff1a743ab82f50e761cfc29f84dd29fb113435c54fb85ea512aa7cc82f0fc953de3ab885ea9eb162c26f54f38bda33a2a76c3dd189153aea7685fb29d553c62fc860516ed2eee2fc8605177536ee2fc85ed1b7536d62fc85ed1b6953be40486f0a9db36fc2f78bc2a9d717845e65147901e0f848a354e983ee18faa73c2770d215396225848ea9c7156c2b18fd89baf15d42b98dd6a9c30f5ca6fc3dd196553761ee8cdca9b70f5c69554d984ee1a2aa6bc767268953561ed8cdea9a7186440c54d1884e1e0441954cf8c9e239441854cd8aea15e46df546d884e51b41fd54cb8abe155c07050e18ca616b2612cc2521c153268c28d02a8cb207ca3254c787b62f6a97dc8090fca1a9497d54c58bda338aa61c3e11719530623485b0a97f457c66d548f87b22e4aa3ad475291d2f565ea8cf2a97b103c64854bb87c22f3a8bfc80d22fd52e62c386a5283152de0958f5aa7834f0467d538587ba4e129b7d36f1a0d4cf699e8d04a7734ee466954b5a74633caa59c3dd19ad52c61eb83d5178552be1f08b9aa8631034a1854ad86f21fe44b654ab8aa23e82a54c1530c2e16b291bc7fb246d529e6128720a4d3019493454a5898a13daa51c1e7092552862a784f6a7c3207c3a493e0a93f03742b3549d88fe42da012d131004915ae2b5810b01be0dd26a4c3d71a91526ea428676a85f1fa42fb942ea933))) (q (ReplayFast.packedGroup 6 0x2d669ac8720968f35441e78d00967b0934040810923852c9e126820094e70c0417e82990e7128f612492c491bf03fc29b8503014a007c26e47f98d3a1cea33ec7790f71185e2a89162850f29cc30b8b530cfa1fe43f58b47269227540318061079e10345508be107860f2455d84190fc60ddc41182870bba237c5ac8b27147a2d842a987451f4128f655d87eb00c6017c8958a3d06de56ba593c06100be0964ae186f691bf018c03083c90fc6275446f8b61127b1de441848df97c22aec59e806300c20f0c03288df0df61bfcabf8b4c91bf154c4118419081a1fac97f88df127a56fc95a81d905ae2c9c4bd937f0e8625529bfc73f097e4344ade8b2a964f435c51e87572ac62c9a97fc06500c6242442590d7147a1d5c593876526fe2d348d890c6964f018c02f94e90f4129ce1ee861694cf1de439d4a438c8a4bfa3fccb530c2e2d1c4ea806300c2017c30d81d503a6096409590ff0786106433e806300be0f742068af51eb624b447994e9087919f61ee8b0c8c2f2d1c3fc8a530cfa185c889467d8cfa43fa3fcc67d0ff2350487f47f994b219f452187f90df62d4c4ea8a590bbe164453c884d296d293649289048cfb29644ea8b4716a629e43f885e917c22924202934900c601841e483770fc60f0c20c95cb14e6299c4cb899f11b624944a983ef03b252dc4ea867d0a9a35f4526467dab92537c33e4a67902a45f437d8b2714cd19f6030805f0cf9572e52c8a790fe227542f48be1149210149a4806300c20f241bb87e3078610645a3805f26ea154c4cb899f11b624944a983ef03b252dcae494df0cfb569c33e89f304b2570aa6fc65929bd0a1e030805f03aa457414354b794b22d1c4ea806100be186c52994b703a52d1e4ea80d901aa031cae589c32b9a290c14283e114f23d34539856d168d5736ae589c307b22d4c53c55cb87b60f745a989e8ab93191433b865914bd2d1e2a98b46a4f31d2c93c55c78fb62c629a4d5c70ff629e44039348ab8f0f741eb88071485571625f8738ab87054c0e655c183be44b2adfc37b080e0fbaadec6450c7556be38982d2ab5b1d4c41654e986b60b2aa6fc63b14bd40e61d6903890eb21d431c4b018c8a20b2547c1390b3527763ee83a093ab275458089dd151e20345be94de967b018c0308a638fc21f641e4484790460dec42349dd96a60f5c59e49d596a62cf44ee8b53167a27545314b2790162c9a4eac9d529d2071c1d354e993aa2d4c2da806100be07340ac861a93ab2d4c59e89d513bb0f844ee49d580c2017c0ea81d313aa537e5a98b3d14c70f7453154d38e2a30b2838d071102952a63bc8b06a6cf1d8492786b891131d5c444532b88224caa80cc40d26cd0ba612182e88fff0ebc80c470f8ffe1c3a3bbc7510eed067e050819ea80f1924a7453d18ca652a29afc75928454c562069406a6031d8c99c4e458e6a391296bc76126bd30863af8c209f8f1d547e3524d8c863d2a0fac64903e946e63b094209e5319147944b098c962c228c9c80129a542e63f592d6a01f207c9264fff80fa403a28cc0592371145e28c882b0a2d3fe61d593029fe71b1481491cd05613fae459885500d600141564f9980f237327b0c8231e871fa420293ac9033190c346419dab82067440c868d1ec2183469a86131a5215cc2ee819d27a2066c40c86430c9e1934ad68d3f1816346c301892d0266097c20884631132085410d8f990c523d0c7f58fcb80a244fc0b24f999ffe13ac7fc4f61833a56f273ac6f30de21a94245419dab82067454bc7fb10620d64974419dab821fec0ce8d1b0aae157441893110f1906762a2819d152e354c73a92271aa939d63a591d70eca4f4438186050f3625ec4be8925133256fc9ba8b090f96464c6944a97833a475c40293d10f5256bc387c60d1035067654b84e71a6a1c3c2b195c30f521dec6a6849108fe35049e88d350bde066c40c8d5529be42dc85c8ff30c423f2cab98f990342067473a89b11ec13f2e85c8fcb260234fc270862921591c3eae187651aa61d2c69a8a9709ce15149e885692b8a032c6aa878d0ff61c3c3098d29274e24a442593150f351c3e9e88d530e961d94ae2870f1aa95716381879b1fa61fc42f88814ab874f5cae0cd5507c24f4254bc54527a214ec2ad853723ae20c49eb92a31aa634d43ed87ed1aaa35342f7870308fe2a5c4cb899d132a2494484892f2b7e12ec31c8d3f0af206942e155bf8c86192c69f91991a5156e6307868aa9bf1c049528d4ca7a32e94adc8d5529be15141ee95bf196657042ee86150c1e34a469a87f127a22a5c6a9899d0ef615744848d4d1a361c0423190c6ab832e94adc8d5529be2064345882b0c86192c327864d1a7e4e646948c0b1a3615d42fc8463082241bc3a58d530f5247eaa4ec701293956feadf8d5323ae34d45d283dd19664f463f887030bda20544cb8925074e04ac0ac93d11a5156fe8eb8d3529be15145d2855d1a3620c49eb92a30fb635546a685ed07ba1c048be8cb3133a242486384631a52056475b54dfa9be2e92adec8190d1d56ee0288476ab731feca6955b189d23ff2ad6c64d0b2a118c68d54df90321a34347864b0c9a177430c860f1a52346c6aa8d3508c61fc48a0892b133e2a5e40a917d0e0635349528d5290332a6454b88192b5a20c441a825106b2537c6aa95b70d1256c430c8ba4ab6f) (q (ReplayFast.packedGroup 6 0x20cb208abf1c823a4c367803701a600ac37d86e09c8347bc5978e912c822afc74b8419006e1b3c9008b5d01a600ac37d84c515b6193472086e18916475c37096029c83101440f8b651d16034401080c500fe00ac00c808300520204520837506c60b7c7208fb503be28544148f3f11e60decad58a7d04b2404a74bc03701a600ac0d7848a9d2729041ba836305be4162748c03701a600ac2458aa501a2033c0d78ef9085d1b3e01b802b003200a401388e0806f00dc24286ce9d1f021404180811fbe0fa47d64e8d80fe020c0408ee107d23bb2367c0d11efe00a416086cf00ce42523a0c08501061d0216dc7dd0fc21bba01bc2db006e0b761b78e90806f40dc37d93bf28122d44520903724022d7416e835b2c861b3ca048a7d081a40dc1d4808301023a340728037096e129480390691f6e563c1ed839d23f23d440de8f809d1b1a543a4807f01060c7478388c30d7e555216ec6cf28122d449008b5d0d2a1d2416d8759206e29f437d9641157e0b7c3dc87650e4625ac47192b50862020c252905685b740dc367940900ae034c06880c5010a01fc04180810df62d947478a4106ea0d8c9df8b5124022d743c687672116420c82f8fc11e2e3a34295844705be0b6c16e80e5006e4b8455f8f890776503a747d0370df61d8479e922e9d171d1473bd20116b9323e04584fc985b1d7c84846cf991e1bec61686ce9cd72ab416f8b2092cb0b7c55684c5154d1b3e74986fb059a3a4c7488a411efe2d449008b5d01a6034403f80830d9e1e345b2876706c6417c78b8311202d1b3e1548e931d222904207920116ba1d247bf8b510d2a323c37d87592c822afc16f87b90eca1c8c403896512d61ef44ad88e31cd61ad435d87df247a39dc20c83ed2a121f34588847f0d9d39de74a80830d6a1aec21984310fc248f474b8fdc9cd7020c0408e771d1e3a2c2188e6a9d2f06fc1e34e939efe323c900807f0106020437d8c2d16ba2d44917875906de290435a87e10fb212142008abf05be3a4c16183c92b1e06fc0dd90729d27020c74786bf1d2e078424e8e92ac870b7cb208abea45f1bec6168b510dfe2d92839cf31045a28527bfcc8f0df64efa647c6fb191e3dfc34d960301a2031495283749eff3dfc64750378df640da7bfc07f0106198c06880290582480404186fb20e64f4c74c8aa516ba290455f8fa9210e0b7c20d8f7ea0e7034406286fb06ea1d6435a87d9102e41d2647cc8f01a2033c37d842f1d3240de6a090749df33a648394c8f8df635046474e9580fe020c77c4c8fa4022d7455280d1004200ac00c8083005202047488a411d2a0b049528b65191e0d8c55f841b05be415274ac6fb05993a4603f8083064d3a3681b86c3210539ae1d4808501063a44746852b077639ac74a8115048216f4314866d245e28f2b20c387201558fe46c95be9d33020c0408e9891f7268c47d8420ac7b28ec5ab82df15712ac63af8ab0ac7700c40178390ac731d7c359524f8ca211bc9278c20ac6f207c3a38954ac6b162c31c5633ac660bc45c05633806607fc64756318ec204da7f3c2f51fce58be19680fd01491be637c88b90e7158b616181ccac57134439c56298aa633a2b13c84f00d5143628682eaac4b0b04165562387ba338ab10c3dd14b9587e43791d6ac3b308c09a8bfeac371e043dc5619827e176ab0bc6a30f061ceab0ac36d065d584e2a78efaac2319040d685daac1f0f141e482572a9a4a640c951f186fe47c29e4c4252791583614b82fea14b1c6426284e32149582e3b29188ac131d943d040ab809a02aab03c70b2c0b1d7c79e56038ec21ad2b00c65108de16aaacdd59b006557fe26b89ee88b3161422c54d78dfe535a65ecc4f197a0b7c67e55fd905608c29cbc57f070e07fc9cb55fb8afa20340c585d68adf1fc432c856e8407190c3278202814f20ac1954047808e029aafcd01d0c96181cafbc0510b55453e6888573229d47262bc91c8abeb062c0e946378c6e1002af9c7611e7957c63f487eb170d1dde3518776abdf1eac85955ed8ebe1aeaaf5c119023a18eaaf4c6530b61579e5b883d716d5548e1a082b0a1871f6ca9150af86a60c12828c5390921413e389930aa08b0af41664a09903e28227d5c68902121a2a7a0c7e912a93bc6778904f215a1b148614ef19de2411435f90509de31b0c36090ae9dcf3b9c108820d1de13b9e77382131f553cee7698f3b041e3d1a739cf35041e3d020dac1a3036606d473955e5805a058aaf1c11b02c5578614b82fcabbf09541fc803eabbb1ac441655db852e43b2aecc82d0a161ecc0858568abaf032406e8568a8c314dca3055d586fa0fbaae9c07b00f23b8aae8c031005e0e4490a5039875e40e2abac11f2ae92da61ce81ab04262da2ae7c53d08a6124aae6c00d002626d23fcc7530ff14bfe34d92feab9714d43ba55c989020b2a1e5c4d70795570e321863aab7b045c0ca55af84ae065a9cdd39b0c7155fe1eb83dd194d558e3228f4a98fb062c0ea46798cb219e263cd40918fe1c043818c79254a31f2a6fc6fb29be31fc9e9d3d30741537e37d94df18f21bf463e94e98eb247eaa6fd2a50e0631f237ac6a509121bd2a5bc75928421aec35a83a508a201440a28032a8071f7c31d537f8fc61f742ea43b187621b1a9acc57328054bfe38586b4a58b136c31c51c38b12175a6a8c8b10599) (ReplayFast.packedGroup 6 0x1fc040822d006e1f9c90089bd14ee2d5c5078af3082a207c7988ead02721c748f790cd167649045854021806e01fc04086fb0dc2279c0109201043217dc0d58a6114ee29c40b486fd045a29a44fa869b1e62580c16f8a168357086401086e1006e06ac0b48703165106ae93185f707ca086490080210dc200dc03f80810df608b40d586fd139e3cf4415875f074a1f8cacf8a0114562b1404589da8bef17dc4a14219928608642fb49e3806e3a643818ab88433250c10c83a6939f01fc040822d140e2d148f38a32843300844f386e100fe020437d8219137a29dc50795fd23f526f63818036843304ac4109201004200dc3f380270032082c20581df02ca498c83289c91322225c10c89bd139e022c4e049bd904226f401b49cb947658f458a8ad693931d7c74b49bd8fce097c4c88897042922fe2ba81330b2d06ae03f8081045a283cb1e8f3080431b8403f8081035608b40b489bd004248045904021806e06ac00c86e100fe00a4010802b117e404c32789bd166e195474c8acb010208b40af812b0fce48049318ab515de278c3fe8a35081248ca4dec1ab00321b8403f8029004200ac45f90130c9e0204116815f1d3205a409580370fce498c4de8aa913962ab45578a1d238224ac9f049bd83560064370807f0052008401588bf2026195493187fd0c9e3a645658081045a057c0b4812b006e1f9c4de8a2b138228bc51291c1125610144c849bd83560064370807f0052008401588bf2026195493187fd0c9e3a645658081045a057c0b4812b2bfa00dc3f386fb081227244de89cf158248cc56449c98fce2b8c83f93ad138b117c35d49bd85be10240d580190dc201fc0148021005622fc809865524c61ff474c8acb006e1f9c41d86e100fe06ac00c8029004200ac45f90130caa193c04095fd01a6031437d90eb0eca159c3db48bf8dc222fc0d5c9e7006e06ac1f089c483571b840d58169006e3a644de917102d246ec407807f010227245548a0b139527260b480d1019e10bc77291bb101e01fc040841b150e2724505d1ef219a17f430f8eb8937b00dc1f089bc93b701fc04189db1cd6097c77649fb85be2c524b2c07f01060cb20d5cf1713ce1b840138019240206ac0b18f2e835706ac3ac92011e2e1b8404280831d32498c4b28ee1137a27e44fd8a0b13e20b7c2628fdf1d2609a45014ee19d321b8404280811dc2537c51a89c1143a13140ef8fad04c23d645174ee19d321b84042807f1dc62b440458ee113962ad42628ef304c23d645574ee18dc201fc04081df05be3b844f182611eb22cda568caa705be2b42771ce990106020458a8aa7139e077c7d382611eb22b2258ac08500fe020c040808b1e123b8c26281df1569259674c807f0106276c5008ac51456022c7358eed04c22c520d5d2011e2e279c3708027003205947978e9924c606ac5008a2b1cd63cc20d5c6e113ce3c5c00c802702ca3cbc74c8085010625944de89f913f6282c4f884c505be3d4c0d58fde92cb3a64370807f01023cc47568f0712ca2bbc5688ab5146a04cc04581df1d79259674c8965098a537a797ca6113ea294453884c51d593c8e74c84170816498c50e4f17806e47a44ef86e1101e1c043ad91e900fe009c00c80811d2e05943128eb9254a281a75cceb91e753c1e4ed89cf098a48044f14ead810a01fc040926b1d5a3eb41098ee89d5b021403f808124d63cda74bc65108de568273bc0370e0629da63cc82110462ab24f3c3dd006d250eac680368ffb445c5768c788dc3033c062828504fa193c467803707c21c0c4f345f79d3217dc01b46cf880a4a7a2fbc3e11395083e5828ffa838b0f844e44037806e1b3c37081c5041e2cbc3fe827e82d346ec010807f0056009c00c802902d109fe4f68b4123762be42fb80cf0042031403f802b004e0064014828504d2250c0b4c16504fe05a24a1c07f010208b47a3813314291ff68dd80850102187c2e2864084ff192480942119d3209fa107c6e1041e28540e286cf042209fe55f8b41104227b406780c500fe02041428f13080a08b4329865502562be456d87e9238224ac4c8926315d908464f68e9914fa59041e88aa4841f1b8473b86e1038a27b43678b4104c2033c062820b04fe083c03f80830102131456d82111f4e1ff474c8abf05be29043b1832c8ffb082c4f680270032020453e816302623cba108c9ed1682098406780c5041609fc1078027003218a40ef8abf1d3229f40b181311e91083e105808500fe009c00c80811f5a077c9358abf1d32058a0e2c6e10ffa07143298a1510563a5c56d91bb165e1b3c5a0803701a60314042807f00560204246848b0ace15344a1860b16ba13147e690bd1e4612ac10890a50b523d8a0e2c6e11d2e2b6c3fe91bb165e1b3c5a0803701a6021403f802b01023c1c245854d0c16457c70f8a1524022d742628fcd217a3c8c25b820f1d5a07147fa4f07818a4b523fec6e10d9e00dc57c92011d2e1ff277cc6470c793a5e01b80d300561becb02848c8ffb2d7456d8b4101a600aca378b2f219a122a3d9c4c50e8e529c315470f818a1c1c3ac87b70f724b5428487b28dc300dc0158027003200a43fe88e08d9f00dc069802b0df61b3c387848a8d9f00dc3678e410dc13a4e32588ce9d2304e47674e4181a600ac3bd91d709151b86748920116ba2d9406880c5010a)))) (q (q (ReplayFast.packedGroup 6 0x3b2c5658ed122063b0400d82c9058e49bc7638ec31e9e0ea422091cd20992b362da8a1b1d76093c0df81930036440c7688acb946a2b261648ec695830b1c76140698b6a2b0450d8ebb049e04040df81932aea065c955801b1d7a0ea41a6835906a60d5c8818ec71d923b147618ed101ee0a3c0344ac18b6a037476a85b70b7a3b4c75d81cb0326006c88d4ab9866e3b2255ac49f0936125472e8ed3116a3b2a51aca3514752abe24b8eca9553061c1e34aa785921bca54ec07b230d2a1e15889b323560004b134a8389fe518253fc33500b626d48fa918d05120a3c4a483071d8a1dbc7bb90ed0e320fd4a154a779d7e299611f8ed494c314f40328f9f1d8a0a3c89e83091d8129761258ed48fff1ffc75d4a5788623b22528cebb034e488251dc49f1cb91dce4a48772946b125424d8ecb1da622d45174a3388763b1a517c43b1d7d28ae1a28529091612342da85cb0d7a3b54769824b0ee619ac4a389708daf12ac76544418d8a110429984868da31b5c3684a25812a08d250ec12d01c1285e1b987bd141f041416a49f5903e27d2505d1eb140f17e430285ff1779279e4f383db07c2334a500c57d2c3106de3ae93bc835306a473f81a51ee506a60db81a893f3173c3f2413593f228045f6813517cd28060988133188d27e65bb8b6702722dca4fbc6492ab127d641088231af527c632a851493cf2ee41ee8b8489df279c7b184ef1da1279e27a84e91d9d278e0c5861a93b701440b549c588224cba1fdc40104aa0fea3fec2730d1d1c3e139868a85bb2db460f813517f10456092820081131d1ca32403784ca3fea010c0890df6008434d877b1006390437740218e1e271401b87010ffa022416e9201022a208401087e7010a00ac0138019005223845198b45159a103c262898d123a278c27b84b1093a4ffc4ed49e3822a00dc3809201168a131401080850956125c23189dba1561854575470f938a00dc38087fd01120b7490081150fce034c06280850056009c00c80290df6159c38788e114662d145998acd27c213142a6891f09ee125c85449c5806e1c043fe808905ba1d6408a86fb139247a43878a3316662bac20785ff138a4ffa3fec08905ba480401b86fb0ffa47a4380909b0e1f1a6c3bd88030e1e1bba4e5c3dd213926f62be94188dc30f74528422787ba295a0b4c15f044d022608a8021006e480404481690dc2139c4de8b57098a276c4e58a0f13c6279c53b49e38fce45dc4fa49db94762bcc042807f004e006474c89db14ee05ac507808b1d21276e83d80248dc305a44de8ad71476103c37049438fc21002370c08915e648040b49065022a00dc37d87010bf22d2c9ff869b08be58e22fbc37b21e505a601b86fb0e021c0caf98b4a811300dc044870307ba29da044c9c9022a00840cd80d1019e031404280811d32498c0ac848506ea10bc7d4816913c6089c04494df143227c4262841b03be3f0a113c653272105a690080370e062d5a044c08501060b7c0448ad7153a131420d9060822b00840cd80d1019e03140b48e99022a46ec55682270dc22ca49009263090a2c845158375085e3ea404442278bee04569318114843305449c8411582d23a6408a8acb044e008401b87e7019e03143fe89db128608641ad89f7144a537c50e89f1140e25541418a2f11de17d4132932f087a3a342758e8e93ef00dc0108169044e04543fe89db128608641ad8e99159600dc3f389a711b2480450089f7011627e24fbc3d7090a27da500ce99154e2b4486a8485150527e674c8037159648043f3898d118e0c7474c848507ae2a6416f8a7e93b705448bb89db211d086610c8a0713f247bc5004a07a3de28aa4fcc219044e1ff490091ef006e1f9c08a81691d322b2c4c88897134e23641138aad158a022c4fc821b025639ac86a9171151927e60b48e9900fe020c9008e6b08763c0a10cc169006e008403f80830df627e4500821913e20f5c77e89f7141645c24fcc115044e1ff40b48e99159600dc3f38955129e033c062828300fe020c50389f915922cdc557808b05be3c0c21d8eec93f305a411381151d321ff401b86fb04ca27e2505c1c905a927e656589f8940f00dc51294df145e17d4501c265290127e64fc85451e3127e63f3808501023e844e78eef20fd04560b48e99006e1f9c9009263090a1c0c4fa408985be021403f8075010602041b1808922724152044c2df20b23ed47be8f0320aa130412081150112107420d851893eb2ae454e8b57147610141be841b1e7d250e74c8f2313f210244f84227844e1b8432391ef18591b863af8a02844f1d6c4a180370e024bfc58d416980fe009c00c808102d2089c4fa816b24961b82501c0370df62ca479e86fd163517de8dd8037254a17da113c22713ce39da113c1691406089c4674a0382d2009c00c816b13eb46ec370416982d21b848f789f493ff0f7453249fd9046207c55a49f5819e031414189db80fe02047cb49cf939e178c2fa8b02939f2b7c2f48ae6928702040428ef88e3b154433f416982d21b864f38a608bef1c0458d416980fe020411680370fce46ec0b492010eb2279c4fa8a5714e23cc475690cd0bee178c52e45f78e3a207c8dd8a57010a01fc8f790cd14ca29742b98411265e41bc2a284e92566294210cd1bb13fa02042f185f513fe493450141ab8ae6178c2cb4169a376) (q (ReplayFast.packedGroup 6 0x213c43b814091d739740d28e5d1d922ddc75f88eb146b00ec76048eb9daa14d412681111d7a0d1402c823701ba03248c580ef01e23b1c76882c51dae0eb40a0887f11d60ba41f18ec507ca12dc14995771da60dbc92d465d8cba263e1618a328cbb3b5429a82551d7a01e411b80dd1cba03b432e9561146a3b3232ec339131e1972560c3ad1d912ad68658ebc955f10d47644a61a6aa122a4c7c0dd0192036c06a86fb1cba02c419f83451d8a3b24149928904ae095475f8ebb1d7a044476a81a11d8200ec03591f9109e0ea443b82c1131e4afc2da8ecd0dca4bcc35b4a3580f23e6491885b5007a4bcc7654a2b80ca00840708f9f06620d541a58ec51d863b1c1478a2b055a03bc45b88ed259e1c7c5308ece935f28d437589ae946b16d4018895f135f286c766495f8a82124a490c33f1db20ccc7638799135d240612b8198916b008419889931d9a0b0c453c4a51cb91e4e083920e8ee7127c76647058776295a36bd1091675197676b8547858a3b1a24bc2c7093a3b5a0bec0351d7e03d40d1805f02fa1af436286c31db23b5c5778ecf092e040c51944978a7e02141ac80e11daa09542de8ebd00f249d46e68ec5066a57bc763417d851600d475f81a304760abc45986dd143605f2172c28b209a0abc19a86c305c73b1c170c2c91dad06fe1d6828b06820aac45991df0dba2194004817682f700d458140f7875a3aea01ac0350cba3b24034c2c305c100d676180f702f63b4c0348ecd05c6446c762801f006a3b04147813f0d7a460445788a705460c242a38ec680d305ec76988b51d9601a424b8ed682f701a476b86d700d23b5c0bd84b11da105ee0348ed702f61284766417b81ee0b940df8ebb03363b0c171910b25f23b1435e85b523023a5c60f40f79d8601a476b802100be3b6436080f7116a012c76982e5033606fc75d83af17da12c425088b31da23b3436e910b25f214e4225880913a216d43ef87e102f6043c97e42e5809648ea07bc0691dae3b2c07b84ab1da503de76c80f71d9601a476b8ec30d8204040e58ec113ca125c25388b71d9a3b444af85390d0e1c142b3880f248d03de76580691dae1e3c3c98ed109563b4c34390db092e3b32034c0f71d9a01a417240f7958203dc172c2e51d9101a64808ed90cba3b0c1648ec700d214ec51a465d8ee60b1c76b865d1d9a2ad4768911909423b4a3b9c04b058e3b5c32e8aaf1d99197602f810104a200841aa80e10a723b442588ed3116a129c7654555a5b605f207bc0f700d1151e45a82c91bd5131e0f3848c85c71504080805f01064a241a98ec901c2483c1a0824d1d763b5475e83b302220b8c43f884905cf413476042e385c6151c2da8ed32236007ca2742e585920b862188ec680d30404760828b0552017c12892891d8a0cec1648ec7064e1dcc18482ab115e22cc8e986dd05ca0f941708ecd12023b641ac8acd01c201a40408019210e289c75e91ad031635ea170c05f02024a247628ec105923b1c19d828b055209443b982ab115e474c1738ee31db21c7c767870b1e3d03de560853d0a72148402f810104a23b8c76c8ac906863b0414582a900b63b3c03e8ed51da203dc3cb82e11d963f543b982ab115e22dc8ef890d12422194263865d0aa90b86760828b0552040496c81bf0ee63aec155884905c13b8e1ac92f70a8200ac0704a2b80421b0c3608ecd252a3b623b9c3a902023b0c1d78ebb24de06fc95e42b39db21e5c29480f70d7a0cc406f85b514563aec02c8247001e3b0c1a78ec50ee640ca007c24700b20ecc61d886523b6477c00782b2987700240058c3a945712245154ad380f60a3c5694ee1856646841714e9795963aea735cebb07763b223ccc07b0dd63b3402e86db1dae038c06680c9019603147358e5d020a04045c28ed11d7e3b1c292879906660c24532918c9cd71bac7354e9187760664090954a851b0a3419d82ac935f042c7688b0b01c6040c72e81071d7e3a4476181a1047600ec03d80cd01963ae47668e9705820ea403589af109e0cf443b8ec902fa0ed41de85b529453ae60818e5d02163ab624f8ed09d2f00c4066848c9d2308ec19d8ab69d1f064475d4e8d86660c2492b82e495a316d42de8ad09cff21dc73b83a907763aec0d2817c9cef434c4588e6b9d9a1b6c720c4a51dad35ee1718eba988f1c641824c1f91661b741d7817c97db0d0c1d782b0970b017c08180e096ef10cc7644b6d82162cec7684b678336038c5794b4b80f60cf44324b459db22cde29a8ed4877f0efc72e852103162cdc76885251d9a4bcc59dc4a91d952cde1df8e5d01660304290818b03362ca4599c3a925e641442458ecb0d7a202c0f3803d0772466c7614523866a0cec763922d1d890efe0c581bf0a463b445818ec9076e0efc58a8b29959a3b3258ac1e721bd148e0c585250a463b3445c8ece9617149c76a4b0388663afa579d2111d812bbe2248ed495d729944324449956a3afc33a823f00fa127476b82c91d8e03d4292805d058e3b04761828b066a2b4c433847f08912b9e75d8ae383863b4a56fcab51f912b460cc8eba959b14c476a4acb84923b52480c765159a2b2c75d82c91d8e24040cd8ac1067214cc36283af056222cc45b86dd1206449c0bd4a35946a3b42480c10125b23b2c5668ec11582110622086c5120221244f24acb9db22b3408081bf25b2) (ReplayFast.packedGroup 6 0xce47638799858a0b0c76b8e5d116a1ba625a8ed085170a2c29d85410a7e3b4476686e39daa3b3c224c49f08923972333c38b023e0eec1fe428b81760cc40118027005a003c070828b060a3b141998ec70cce1e64760466786e61e32145c0270662008c00780e1017600bc00d802d28ee0a2c15582c10f1a0dcc2128ab91d8d0aae37186e8851700bc1f280bb0662043c01681230b1a049c75d84e51d7a3b3c14586bd0dd63b3447d8ed485170b042128a9b281d02ee0588331021e00bc00d8023004e00b40078ec306860d0419a833b1db23b247638ec515923b4405d8e4d170a3afc72e828b07ca51dc1fc8ebd05560bfc4b48ec10f1a3b5433381230b1a3aec27281a11d9e484442884208ccf143c3b942ab9daa3b0c19d8ec506863b6439a8ecf0e320d04764828b07f23af41f283351d8e009c05d80231c9a3afc5648ed1018202f4087802f0cea18a4210888d122a252c2668667088e16d4a278ecc85173b0c19a8ec7001e009c19880bb170a39741a08ec900462b24768833b1d8a0d0c76c802f005a0c14399842f07164d543c1895f0ee502ee76183431db214fc76785411d9a111c76a802315923b4419d8ec506823b2406080bd017602dc198810f005a1e1418283e507f23b0475e828b0c521084443888d1082252c01d86691cba19d41554ac986863b64007853b0a4523d641787330fc923ae29f8731204921fe0cd819290ab475c018848e89430d0c2de86c51dc1050675f800f02de08ec0a08177039a3b241d4842f22d23504a3a42e5848e0164078884f001221841a083371d863b1c1618e5d05c70b14170c4b51dad070e2a0800f069a2e1401082e080233b0c1458ecd11ea22cc45b91df0dba240c0088ed50b6e16f457340118a660d0c362805b090e00340088ed5033600d475f823f257e219475d80f303863b1c76982c909423b5a157c34d23d9093e0e091d8837f0b2416186f282fb0b14761417985920b9c76340f5801e0cc419c8b851d8d01a61d993052a45003e76a824f1cba06fc76880f102fa3b340348ec3046e0374064852701ea066c8d68ec1003e012c2468ecb0d7a129c00792c705c503d61278e5d006a3afc07a8ebb04ae2dda07ac1bf1da2149c1278e5d006a3afc078817d1d9a01a476180dd02f209547648341076603d435e84911e3e16d4767807d1ef505e60348ec3049e3974760828b1d7a06fc76880351d7e19d4293817d1d9a08dc06e83af25be21fc440884912960abc35e84911e3e16d476786290ccd03d60348ec3037e3b44078800f046e0d041d989b2801f06fc76880f102fa3b340348ec301ba01f403c80b71d9e3af4229825304aa3aec764800f0b6a122a078c0f101ea05e2155c0351d7d05f60df8ed1147606fc768817d1d76032415581c3235a012c24a8eca855706fc768849b1da505f61558ec9037e3b44292849f1cba01a47618ec1075e05f2155c1bf02f73b4424f817a837f2b240348ec3037e3aec12b8ec91ff23b020dfc2ab049e397401a8ac9037e3b5c0348ec3019205bc1d781d11d820a2c15788eb003e46b2155cac910aa3b1c0df8ed7049e39740348ec301ba03247608ff905163b2412b8ebb075e0aac15782e506861af44758ecd1db2007c24887ad247215b2564c24f1cba00d475f80691d8622cc36e8ac91d76068c96f8ebd04aa2dda564c2571d92093c0bdc17b1cb923ae35e86c3220a3b3242ac24f1cba0b9e01a8a2e837f093c72e80351d7e01a476182c91d8e0cd4079824f1cba3b0401a8ebf00d23b0c0df81a31d76095c12988eb1d923af476a91df00f22b2481041bf80d23b0c76a8ac9037e01e40048ebd04a6095475d8ec910aa0ecc8d082e6959314c45648ecc85cf01a41738ec2837f3b040348ec300b608dc43391f50dba212447581bf1d7523ae0348ec304ae3b241d5904c837f3b040348ec300b608dc42a811104aa06fc764485580d23b0c11b902a849f01a4761824f1d92095c12a88eb1d763af442a86dd25bd21561278ec911d6094475f80ed10a92b2629a852d1db22bbc767485590aa2bca127cac91d76093c5814aef88a64bda564caef00d23b0c1d98341046e2b247718ebf01da2ada564c87f109201a476183b326063b0255ac7ad0ad9263e2528ecc91d7094412b8ebf03423aea44ec297060906ce18284e507ca2272034c06903663afc01a824f159239720d9c8eb036601a64c7887700d23b2455a8b029af70374064856c956b093c07b8ee2935f03cc07781799d7e00d472e4069931e21dc55a823704ae09546bd8ebb02223b3403481791db226bc5a44d7b846e095c12a8ebb02224aec76a498f909e35ec4c78e5c946728cc75f4d7b9b9a3b5c1628d7b1d8d3736760803b1de64bc475f84a5049e3b3475d86eb00d23b626bdc0ef15e52ad66bd8e5d057a0ea4760803b1b9a3b1c1628ed71de6213c43b8ab51dc93bce03580f1095e12947688eed9d96442c7664ee59d920ea443b8b031dc7093c1268ebb22923af26e6cd7b1cba00ec1d480ef00d6213c43b8a57156b094412b82551d7e2ad475d4d7b806a0b0c75f8ec7085a2aba60fc4911d99263e01a898f1d7d2fb60d28e5c91ff251c47f4aef83663afc1278ac9834a3aea32ec1b31d7d01a603482511d7e19740d088eb931e3972034cec900d23b2472e88eb00f2000400480ad1d7a093475f81a100d6))) (q (q (ReplayFast.packedGroup 6 0x4bd476440ef935e1b149638ec0812312dc769405d823e03d475e4013823e3af407a80270046003c04880e101e63afc7e480ef1db21e4c76387970a52038c0098ec900ba3b0c08f8ebd00f208b453f40f381de3b6459b811f1d7a08e411680f31d9e03bc76c80270046003c04880e101c60174761805b00f202ec087802f005a219c8fa91b312922a743ba8ec50e3206ca116c22d1d9a024401791d4845b03cc76780ef1db2009c011800f01220384071805d1d86016c08f8ebd00f2048c05d802f0d8a14cc56f8ebf047247d44a483c10e321dd2079c0ef1db2009c011800f01220384071805d1d86016c08f8ebd00f202ec087802d0a5e03cc76686c515be3afc11c886723ea2a748d989491daa3b1421083450ee903ce048802f091603bc76c852f004e008c007809101c2038c02e8ec300b6047c75e8079017616d476a82450c52219c4a3866c81df009c011800f0122038407180131d920174761805b023e3af403c8123024202ec087802f005a20bc3f28ed5048a030c767852d0c52219c8fa886b2366251c4248915084219b41f285b501de0c1476292a722c103be38c86a3099a257c2238ecc81871cc41e0409180ba3b0c07780911d8a0a3c290805b023e3af403c81230176030c766853d0a823b543208ecf1db20914314871f23ea26d458388490d82458476b83a70e2a33bc1e98df88187030c768805d1d8603bc0488ec501e63b6429f86e281e7148408f8ebd017603ca061c0ef01223b1429080cd00263b2402e8ec3023e3af405d80270a72030c7668ed901e73b543628245153903be02e811f0246003c07880b31da214e429b8ecd0c8203bc72e80ed1d7e093c2518ed281df3af40788ed10a6e3b3c76a86290a723b6401a8ebf045a03cc7638aa7006a3afc76180f11da214e476686c5185209745e780111d81024608f8ebd01ea006c048853d0a6e3b340778ed083d31d8c28240ef819a127c24d8e5d15c646b2048c11f1d7a01e405d852100ba3b0c02d8867236621ac48a8091021e00b47678b07060a0f942108ed481231484087802d0a8214fc7668ed51d9e18a4210844708f1004e02e8ec300b6047c75e8079024202ec087802d0832090c00980b301de46cc04885210a8214fc4358ecd1daa3b3c48a86290842111c1f481e90999024607791b3002602cc08f8ebd083201747618123024200b404886bd0a1e3b342e782e91d89173e12180bb021e00bc14783e9153a46040f6852b115e189c76791d309ca1c6417642e98f0605ea048c0130166047c75e80790176090c02e8ec300b600bc090812305d221ac48a80ef23661064087802d1daa0244767862908420fa4762817b0e661c643f284cd088e3b342e7895e81233af404883c189ca137c323863a8123016c38c873501223b12174ced50a6214b47668ecf04c7257c47589f881df004c059811f1d7a090c02e8ec300b601e40918121017600bc4338ed50a623b34287813e8167008c013800f01c603c4070853b1da1004e08f8ebd0486106402e8ec3024202ec0878023004e00b40078ed90026038c07880e11da214e429b8ecd1daa3b3c362862901de16dc76980b312e22444ae589ab03d31c640bd8ec4816703c47688ed50a6e3b3c31480b32366251c0f48669041619bc1318a1f1d7d03be81488ff1351004e76c811f1d7a090c02e8ec300b601e405d82e9166e47d443388651092251c47e80ef0b6a0f0476686c5090e004c91443c18b6a047c75e8243005e172c76a8ed30cd607ac76840ef823e3af403c80bb04860174761805b166e47d44a4802f1daa03bc362848f1d9903be05d95cb0e3203ba174c80305d103be08f8ebd083201747618121005a05ec76283ab01dd0ba60918121226905ee1fe830481df077445988e905d1017607783bb0782008c013800f00ba038c07880e11da214ec41c405d8daa3b3407783bb1d9205ec08f8ebd01de0eec76486d51d9a017476c8023004e003cadb8b0280bb017412180790176008c013800f0a66219c43591b3128e245424b8ed10dca038438dcfc9021628ca372ced10a66090c0878e131c2a14dc7678ed5088e18a40f489a9099a19a42db871b1389125e24b8a3a8dab03bc1dd812102460f043f2818d005e1b944af883881df048c090802d058203bc76681978dca1bb43f240ef8246048401682c10556047c75e80bb037e397407780f5032d03be0778ec7058a390223cc4cd068b0f946234197855606fc72e8ed90a66017403c8197051506fe23c8035037e28ca145ca352315065e007819b032e20243f286d51c8103d61228ed481770cc414580f51db200b405d83450f060b02428ced1020a229a1a2c38b075203d476c828b017602c41a28ec706660cdc7628ec90e660eec1de87e51d76049c75e88511cba0b1c9854851834a1e6651a91f8868b003c3cc40f581ea3b3405d83391d8e0b0c1628e411cb903d614580bb10a23b3c4468ed9068a03d4764488d805e00b45a486eb0e620e2c44640f5804e0cc4011800f10a23b3c29e80e1051602ec017801b005a0cfc19c80f51d8a3b1c39b8e4d116a0b0436f86ed06da0bf49ab91691a823a440e69474916b2144767853d05160cfc7628737005e0e2c530488da6aa257a443c023004e041491a4851817612fc01788511db21bac09f4851851621063b28b06851702ec007828b1db2) (ReplayFast.packedGroup 6 0x1a405781c1012102be009800f032606442da83a91daa0f8c4d488e707ca189c05940699d7626bc76383491d860d3476c86c106963b240788ed1015e069403485b5095e4be476540bb80ae22c47628ec100f60cf401d918a8167082475e405d82160aba02cc35706b23b0c4c58ec8802703bc7668acd1daa03dc75e805900260ea401680f31d860d541608127024a0aac951401381e63b0c02c835500263aec12480ef1d9a16f407b8ebd024e049405d810f005a28f4440890300ba476c03d807d001a3b14767848707f21af499082c10e6e0ef43f2405d81de3b344d780b303663b1c0ed8ed880b303cc76180ef1d9a008c013800f1d92017402c80e301e226bc7688ec7055e0d2476c81b303b71afc0d1c2c51dad016676480ef1d9a043c0098ebb00ba28f44408903237e03cc76182490b7a03dc75e812500b202ec01691db169600347628487069e1af41608807078d05fe35e8e7a81e705fc0ed8ec701de3b340d18ed90d8a03cc0098ebb049216f405d810f036630ec8ed40f381de3b340098ebb021e0d1c1a58ec51d920ecc0798a3c8347076c76380131d7609240778ecd0b7a03dc75e80bb021e003c1a680b303ba3e148ed81a303360ea41d98ebf1d92041c21781f304f9077607b8ebd005e00b403d807d1d8a077476741a383b63b1c1a680b300263aec12480ef1d9a16f405d810f0345076e0098ebb049203bc76685bd0176043c4d781db1cba00d475f82391db207b40d1c1a31f0907b6016807b00fa3b1476781ed0e6a42ba11cc9af00263aec12480ef1d9a16f405d822d8d8a04820f6c0f71d7a0fe455741db935e076a0eec53f0e6a0c140ff84e483b7004c75d80bb037f092455b4121883e573424340f7837e048476c80f71d86004c75d82410176009c007834d0166076c5c28ab71cb9076e0908ed901de3b3429f853b1d9e3b542248ed0837f004c75d80f71d860ebc0778ecd159a3b1c4d781dc824303dc76180131d7609040778ecd01761b1429981bf03b63b1c4d781ed0766048476441db837e03bc76680f71d86004c75d834706963b14764828f0766128476a41bf81de3b3407b8ec30d8a004c75d81bf075e06ca0dfc0131d7603dc76183af03d906ce0778ecd00263aec0878023004e003c07180f101c23b4429b8ed504ce3b3a07bc0ef1d9a004c75d810f0046009c016800f01ee06cc07180f1135e3b447638349244a0abc16085371db23b541d482c51d9e3b5c35f8266836706fc0098ebb03660d5476483ad03b906ce03c80131d76090405d805901ee06fc43386dd01de3b34087802d05820ea40d941bf81de2ca207bc1d903b60d5407b80131d76090403c80ef1d9a016405d822d1db206fc2998e5d10c23b0442781a5242108b61168ed103b60d540778ecd0046009c00786db0a763b5c42880e0845b03bc24b8ecc81ef03bc00989af01663b1c16280f683b7076c76b822d135e151a116cec903b63b5c36d8ed900ba07b60778ecd0a6607760778ecd00263aec03c8241021e02ec50d91da83b73b240ec80ef1d9a004c0118027001e1bec07b835703b6148429280e11da23f240858ebf155e3b1a0edc01301de076437d80f706ae02cc75d824100f23b3402c80bb021e219c36e805d036728f476a40f7ab2a0b6c37787df025103be07b80ef1d861bac3768830832f14e4768417f80260ebc75d412186960d447638ec5135e2a72077c0131d760ebc077411f9d923e7c76240f7805e123407783a900263aec01680df058203d61d78ec281df03bc76a80131d76148412485391da203c408780bb0a7a3b3c03e85190336033400d91ad17d903be0098ebb017600bc00d800f091612342da86bd01ea3b440778e5d006a221c0828ebf235a08ec15d819b0aaa3b0a077c0ef1d8e00bc24585890b6a12340098ebb021e3b54124817f0dba06944d786bd00263aec05d8feb1d86065c37581251db23af429a8f9881df03d47688023004e003c077810b055e2d1207aced501e200bc24686bd091616242da80131d7602ec08782490a4e476c03c8c3b1d7a3b0c092819681df004c75d810f005e03bc1a4834b068e3b0c7648ec5091612342da86bd03b603ce8d081dc81df004c75d80bb021e00bc0118027001e03844c98b8501c6041c7688e5d1d7e068411d851900f23af40928127096a1b4c76b405d81ee004e05d810f005e047c09081231d7a01e4009805d01de3b641a6835906a60d5c7638ec91d8a3b0c4d783e900b603d40798ecd1daa098c76784210a5a469a079c01301de3b641ab8ec306b23b241a98ec52436004c0778ed906ae3b0c02d811f1d7a0d6476483531d8a0fa4147834d1d8e26bc02e80df00f202ec087802f115e477c8e991a910ca0bb40f6852b0e3203ca07ac01301de3b641ab8ec306a63b14147834d1d8e26bc1ac8ec901be047c75e8123024202ec35e850f1d9a173c44582ac81df004c0778ec706960d1c1a48ec91d8a3b0c07a88af03661af41d581dc836703d4457801301de3b1c1a48ec306963b241a38ec503663b341d589a48367004c06f925c81eb047c75e801301de3b1c1a58ec9068e3b141f483491d860a3c02e80df0176043c01791d323520bb40f687190e3e03ce31384e51d9d03be00980ef1d860d5452b40ef80ba004c06f811f1d7a01e405d802f1daa14d40778ecd23aa26bc54e8ec506a2)) (q (ReplayFast.packedGroup 6 0x69c76480071d9a019400785270a6a14b47688ed91d9e0d648e24059817e3aec29080071d9a019402d80111cba003c59b8ed91daa149c2968ed11d9e471478f80590efa496c75f40bf800e3b340088e5d0026003c07880bf032503c60038ecd00223974009800f077e066405fc5cb1da63b5429385351da23b6425b80ae800f004c0078007017e03c40bc85b503260efc0cc400780223974009800f09463b4c0be8007075203d475d8191038229da07ac00700d203d2076c3a90026003c0cd81711d1d001e0be82411da2004472e805b00d23b0c19a80f3094a02bc76c84991d960ac445b88ed000e03b47f98ecf0a6e2a0c0d18719102503b60cd8013001e16d40b980ec800f01a476182411da203cc0088e5d00b60cd415891ab109e22dc481817d135e128c7698013001e01ac0038a65090e3afc2da8e97032f07040c9417d80d23b0c1208ed101e6016c19a80111cba26bc009800f01e205e42da819903260ea40cd8a8681e71b140794179959a0904768805b00d23b0c19a89af024208b4079c6c3015e3b62078c05b00d23b0c00880f281db064c75d406980d20d54764843100b502460d18777150501a6031800f00d23b448e28ecf01da024476640ed80d23b44031800f0a72038401580211dae1b7c0f540919daa01a4768805b00223974009800f094a128c0578ed31db202440ee823f04923afc75d81c10321024619c89af0022397402b83e7109e003c76092110336476432e406980223974170806904823b32034c05b135e004472e80570026003c36f8ec11daa00ec29380691db2215419c82c109660ea40ee8ed31e3e3b3c03e883d049e462a034c6df001e15040bc405b81da3b44763809100ca01a402d8ed7001e0b147608ec301e2213c8d5828d13ca3b1476c8541245503c60088e5d01e2004c00792110966066c0d281ed1da503b6763805b1dae1ed40488539015e3b64007806524563b1419f80ef1e4a139c034882d0a02142c7678ecb0a5e1c7c22184c9122625243ba409180b63b5c0be805b1dae065c3da80911d9a004472e80ed1d9e068c24c8eca834713fc2b440ed9d9a016c0cb8ed70f6a02440088e5d034603b475f80111cba128c2b686871da5068e03e805b032e02bc76c83431d9a14cc76b87b5012201a40088e5d0026003c251856d1da61a1c76a8ebf047e26cc09083a915a1065e1228ecc81233b34034805b1dae004472e82c51d823b0c01d81971db2279445b91ab1206213c9788ebf093e3b4429b8ed51d9e268c81480911d75065e00881a31cb901a602d80111cba01a476181971d9a1b1476c81a3815e3ab20cbc19700b63b5c35e81bf1da23c948858f1f034506fe0088e5d00d23b0c35e80f103b6150476a8ed9068612a4765844b091e12cc76985cb037e3aea0edc0111cba1af436b41978022397402d8ec100d23b0c11c80df032e3b443b98ed101e2004472e803b0a823b5476c834309663b4c0ed825d156e3aea12ec53d1d9e01f476a85210022397402b8013001e076c2e5887f2315093e0cd81ed83da3aea11cc2391da2004472e86bd049e1b5c766424f847209167688241802228ea11cc05b1dae1ed407741db847e092475f8ebb0d0613c20d1c75f0a3905e6032817901c1065e35e800f015e3b643628ecd0a72264c0bcc02b091901a60d1805b80223974007802100b601a4761806303b605e476686bf1db20174374417980223974171819680d3016c010800f0d821b0c76c8ecd069a49a202dc05b00223974032898e80b7016c76c80210022003c0bc8ec3047248ac0708ec500d20d2c03d91811d92477c59b90211da905e60088e5d02f2263a11ec19b032105e60088e5d069200840078178847300840088e5d001e037c2528ecd02f3264c374405b8042004472e800f00ba0d3476880e10a821dca01ace911d9100460bc8ed7004200d475f800f05ce3b1c02d80f11da2004411c899280230b9c763800f02f23b5c01080351d7e00445c2823986962dda0e1ca0d0411004676682e71d8e3b041618ec3001e05e476b802100be016c0788ed100ba3b6436089e5116e240c00985371d9e3b5481489a30b6a3aec008819280b70b9c76382c31d8605e476b805f00b62b241a18ed11db2070c11c405b82f23b5c010800f05ce3b1c02f805b1db201740e18ed104731274766405b82f23b5c010800f05ce3b1c11c8b850a420b0c761805b1d8200d475f86c113ca477c5758ed71d861b043b2807d07e23b3c29e86f284730b9c76382c31d8605e476b80351d7e0cc41a6834b068e3b647648ec50d8208f459b8a9c83db172c0c941e1847e3afa0eec249049639aa0edc00f244a042c1718ed083670a247468ec4834f3aec1238a50824b128c2568eec821f442c76540f78d3a1ae2057c0af1d8e151476b80f71f9228ba07bcec701ee3b4c21d8ebf006a397425684a31d963b3422592f681ef1ea429d856d1d8e1a1c51740f38ffe3972057ced70f5214ec08580af05921b6472e8ecd01de1264aec8eca81df15a4326856c815f3b5c29d810b03c21ea405785690ada1d5496140afa22602bc02f806100c6397475d81d3034e3b0c4f483af138e45c498640af83c2003c900805c8123004c00785b50b6e064c0e08ed280d339744c78e5d135e3b1c1a48ec3069a3b6436083471d8a4604459894711d20d2c76480ed1d7e) (ReplayFast.packedGroup 6 0x182c70f40e388da11d42d495348183105c3a793c6817f1d14a3140bd8ece1bfc3cd40bb8ec21ae2059c7650ff102be329943c81231d5c17a873e80d7135c241406982c20e9202dc25f06c63f8c7f2871f1fb9016607f80a280af20843f4862c807b1d8ca9540358fc21f641e240138ec24bfa008c3592011003e007905d06224052007c31706164032006c2552add00261a687ad06e9001e2818eb3003e4eca001c00d1d760164560803d1d86003475d80111cba00d475f81a10006001c07180cb0026003c0048ec1007624840358ec5109e0a4c43b8057058a04440a040098022397401a80030012001a02cc0111cba00d4001800700b20026763810d0672002476c8ecd094a02ba02cc03d1d86000c0068ebb000e016476289211d81016602c8ec9007a3b0c0068ebb0022397401a8ebf0342001c0718013001e0a4c02b87991d790166003810b1da2003475d80111cba00d475f81a10006030405e80e3146a01ac42782e51ce1015e1fc901f1eee08243248a24807b00d40018013001e0d0419d8ec91d8a00f475e83f90386407a01ec00d1d760ebc00380111cba00d475f81a101c61e6201ac0071f92004472e81071d8e1dcc004c003066e3b241998ec506723b6419a8ec3017a003475d800701c603340088e5d0dd6434c1da83bd294606942da8af31cfe213a001c003000e2c2c38d8ed08007003475d80111cba0694001800d1d2d000e00480031d8600d400380e30022397402b828a806b004c007807b00fa01e47628ecf1d7a0a4c1fc8f77264208243ab86351059000e0088e5d001a3aec0d28009001a3aec01e8acb006a3b1c0068ebb000e038c06680111cba015c432918b0006477c00285b5055a11fc35e8c1e807b003475d800701c6004472e807b00f202d47628ebd2582467a01ac00d1d76001c07180111cba041c75f823b156d00260088e5d146a003475d8ec9048e004472e8057000e038c43d8ec11d92004472e800d1d7606940088e5d0012003475d8247000e038c1d68177233a4842006c007001a042c7688035002239742598ed30b961dca006c035001a3b342e58ed3002239742598ed11d8e001c0848a2e801b3b1c0068ec3006a16d476a8335000e14c401e823f15be3afa01ec00701c6004472e806902410036763800d001e004c3828190801b00d400380111cba003476685cb1da612cc02c400d8336001c07180111cba00344278af2801b00d40c5819b1d8e16d40088e5d1daa003419c83331db239dc762400d9d8e479400380cb001e00f4764800d0d7a22c416081b31d81003629888f9000e038c0088e5d00ae121c24f800d1f920784430403d8a6223e400380e30022397402b824b10c205fc05d40358026003c0cc803d1d8e00d43828ec2806b00d476680111cba016c034c0f31d59016e01e8ec7066a004472e8013001e06640c983a9000e0ac48d5884f16cd00f601a8ecd1d72001a01ac013001e001c06680111cba00f40cb92f3006a2db408640358026003c0c9819b0332001c07180cd018e004472e810b16663b1c86f90510a460cdc352880b006a3b0a01ec013001e064c0038011007a01667e481d6807b3b4c00884b31cb9001e0088e5d0026003c01e8ed100b23b5411f82491d7e3aec003819700b5001e02c8e97007a3b440038ecd002239742e5805b89663b4a02cc03d1da2004472e8b3b000e3b3422580911d8a020c01e8ed1000e3b34032805b001e01642468f9f01c2122c76483530565016601e8ed100b2001c766805b00d23b0c4d785410a7a3b64767879700fa02cc24786bd01ea29fc76440b38b6a016c0348ec3066a26bc0088e5d00ae01640038ecd0a7a3b3c03e886b11da252c01e8ed10a823b643cb918d060e3b5406f80911d8a19ac3b88ed30e3217142e4960c812300f47688059000e3b3402d80691d860cd40088e5d135e015c54e90330d7a25242548ecb08963c7c09f8ecf1db21c7c971403d80b2001c766806500b601a47618335002239744d7800f0a7200f4057802101c20d4c7628091153a1af4257810e812300f40038ecd00ca14e400780af004203841ac80be807b001c766853900ca004472e805b00d23b0c4d7800f023e02fc7cf8ec501661af48858ecb007a024448791dd23be01ac07691608123001c766853901661af4246843f01223b3c76c800f00ca047c05f8f9f1d8a1c7c0788ed700b21324273856925aa1ebc76a823f221a3afa059c0911d9e3b640038ecd0a72003c032811f017e3e7c762871f00d23b0c147805900b60cd40099181115e22dc8e9890d11da0bb43b783e50f1e15a427384cb0c4e078c059411f81223b3c03e80071d9a14e402c806500b601a47618335135e003c0928a9d01ea047a092c05b00d23b0c19a89af01223b3c03e80111cba015c02c80071d9a003c35e910b20a204947658ed3007a172c8c58ebb033606848ec8ebe81eb016402d80691d860cd40088e5d135e015c009800f136a26cc00283a90766462c11e8eba81e302447678ed9000e3b3429c805900b601a47618335002239744d78057001e1e543608a2b1ffe02fe52e8ec88123001c766809108a614e489b88388123001c76684530a72016403280111cba016c0348ec3135e003c7cf8ec521be3c7c35e809115a63b2c2568ed30b963a5a02cced500b601a47618335135e004472e80bf00b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34143098cdb0c322e449eb8a9725d20ef46818a6d14e239343c692b717f6059c0998f5706c6004c628411182220f8e1de8d030a9e11ec6674111875a17741de8d03022232cc40388310eca0f8c67387f126ea2674425841e82230eb408887650845107e1de8d0328fa107a211c7f3077a340c2ee947d26ea2674425841fa2f21e6a088c3bd1a060eb42ee883123ae4a8c3ec8ce719fa04449bb8997133a249448483d91722185466d90c7274e117c667875f0d710eb61d6841f0d121a2c7d58a6d14e210fc21193d71a09108e5388a6d083e3eac3458689084610fe29d8010875b4ba441a83ad1a09107e1de8d030c96193c326864319b6333ca4987e90e96107c34791131a0a4cb41de8d030a8a0f5c659880710621d94a3e9188883f107c8898d04883f0ef4681864f17f6190ca49864b19b61fa43268ccf0e9610844938999083e29b4538843f08864e9c6734443835e00448eb443f877a340c16e8cfd0bf24dda210c4111359107e342864b19b6190c6778575077a340c3268ccf0e961fa4a49864f17f6033413d80fb09c22e440b3932d026613bc9ae43bd883e0ef440e8d04877b107c9528cfd14da29c41de87011f561a2c344842119ce41442f6847f216e1ea4211c3ad106110860d782512c3d107e20f8b910842336c30983e68843107c5c885dd254a33f44b78ccf084234143068ce70ae64e9c3fa847f124624bc2e181751e9a32ca210d37b083f17749528cfd12de333c30c860f0c2a34146738cdb267e4e9a1f3c3e11a090f8e307937a8783183c2e943bd8c96193c326864319b64cb46678cef0bf2118c9ff92cd279624ac4cf917d07790efe32693e2877b004c67e43b3a54a33f21d6c80724ed0e7e2f6888286d731442048417197e00945fd43559f5615a4344434fa4b20d2e1e783dd1aad0d1e29d8ab4868b1c4cb01434189ae18e42c6816500a201347e3433f8bda2eea19ed495178e2ef42f78db686770bec14d433986f6101c1cf43378eb21ad219ac35505810cce0ef840b04be106c7fd889b2ba90cc62628c250e410c5e3a980f68623191c949430b8b0a2d0a184cc5d19163d3464442ed85be21a2174c15d0b4e43c2173c5e70cb246da172c57f16610b8e40f934285c31d7c07b42dd90061e2441842db8fea24bc4ab90488567103c2028bea85630194aa942af8fd24eb2156c639040d0aae75184eb1d410a3e76d8f92851b007401681648517032c9f4428985ba0a240998139171d0a265df813119b1099e07d80a884c7200c41a425d90e620d2117c231009a08ba127c2df017d047608e938a84971a3c29c85d2849317b423f93f322f9091e32581592ad216b2122c72322d60fb2120c6b3255a1a7c890423d80e602ea107c40b041d08ee02680a48473079c24740e39056038c116ceaf07490826aa187e483db4db49e041eb9b461d3c64841e38aa615346d041e1ac52338a0eec73f065a14fc27641db8eaa37da0e1c03105fa0c0c1a992ea838317d444141bf8eae0bd419641b58aa21e6a0d9c203105906a63ae940c834f1de441941a186d6586a0cbc187070e108a0c8d543074905f635b81798fc20e920b9c47125a1005e00b91d70fe21fcc69787ef28ae374a080c7cb0f8e28c200bc17302f205f43bd801702021fcc69d84850321064e3b1832e83230f74676410182021934325864f0eca1fcc3e387e703221d140c98c051a2a10440bf41938f8e1f9c9d881972312153c6c885f90325065e20884051825064e3e587c70fce41bc518846302560f748b88cc883231f2c3e38c2b1b82367c20885f90e96519a080c7890f161fc43f9810116422c746ea8d3f035e10b40708fab0c1e2f42080c7890f1604040c981af0321064e3f887f3032634bc2128d6e8327064c344860f07ba0f845c591311755064e20c87450eca1fcc3e485450f3625ec4c2896311e61c8c16b81932b5609641f095b9173e10945d54193832610942148a8d1516317c070805d01fe0c9a0c9cd0b15562ab421695b7032504063a287650f8e1f9c20291950201064eadc83dd07c212145c541018e8a04020c8c7f30fe234bc3f683dd23e23382080c40507ca1e243c587650fe21fb441a86890d1a09442178191020e09ec08083dd07c22e2c5e2837f057a0b4c1e485c70da106463f887c703222bec57f80e083231f9c307827d13ae09e48188ac502ff153c8c4417d82f205cc3b287f10fde1fcc3e387e71a7a37a46e98df1035e4ec41ac8d79080a05f400b878d0e8a14ec0bf86890c1e52ea0bfc64d2312153c6ce417d8fde1fcc69e87f11ba64ec46bc8405035e10b420c8b1716361f343f3961f0ac63cfc64683710eba4fb20bcc1730fe21fbc3f987cd0fce1bec0108703002e1dec3c0877f1a7a37a458b8dd31be206bc9d88419085a35e407084050ac63cfc64683710eba1ef20b9c7650fe21fbc3f987cd0f8e1f9c3c187791be634f46f48dd3035e4ec420c8d79080a05cc4aa882912f6238c1f682d702f220443ce41798fde0d6c1b18c8d0eae0ca20b9c7430e9643946ce4017802e37b20b8c02f003e058a0a0cca3192e154463f400f801e3c5477f83091e1904fe3ed87e3078d049623f86cc8243385c70c9360823f1d743b18568822333f437e8d02821f06d40d440f58e2652da079c649100a3d2c58f91d7106a07c49498781085d03c62be960081db) (q (ReplayFast.packedGroup 6 0x89416545cf91620b041ab87f88b93378c31c45c78b6a4a2a2e2c3e1172516e633f85b7a2ca2a3a2dac1ad1e9516463bc91d68aef1f743f1889c8aab1f843ee87e3052e4c8485786f0855b0ab431f454b8af2511c8e4454781ba037c06994771d5610ba2a0c14702ae00ca29ec6ad229910fe3a689e08213042421f44a1a43a128229cc75927d914d626996348a67190c9cd43e3805a0f8a298c16925350d1e08583468a5f1d8c8ac452d839226c2004c10b001114ae32894c0899f190c26745278c1657ea292c8090de9148e3a88a668a4319142dc45198ea64ab2287c8050259143603b95d28a1715f4afc45058e2a4f4a278c0ff0a1913be89f951289db1fbca8144eb884e51b2266c7e92009132e3f4898689931fac9a344b78c9e239225ac38b2a990da63ae836889171d34891447b88223cb221ec40f0dcd0f8e00d912e843f046410f43b38fd652b21b5c41511790d7eac6958e867f0cfca75425b871250ea07dc0fb05d508e63f387eb19e5073e9c294b4816306941d791f901624b9a0d1c537034505be3ed9308827b1f643f082388223208c367406782b203b201cc0670072340c5a9848b1a09019e5a98d0507ae32cc4038835022205bc033836b21fa4cb2033cb531a0a044467b813d19ce17a43f88815134223cc01c8d03083205bc3ad806714da29c41eb843d19660d6c403842d0856073c50e416f80ce044467b8b531a0a04f467385e90fe220544cf89532902333a09ec06716a634140888cf7035e17fc1eb8cb302de333ca408951133204f20b7c0391a0605bc5388a6d085a201409693dd084a45ec21580e104b631443ae81ce84b72d4c682811119ee17fc01c8d0300ce1f9c7828ccf0eb6073e2b093ec82df2d4c682840526d232fa079cda50381019e0888cf704d22e440338cdb04ca2fec0a980f319ce00e4681835f16a634149528cfd04b626744ca8909125e122c0b795e908be11bc8678cce82df044467b85710afe45d432c8cee80cf0d7c01c8d0301e6339c1d98925022233dc688845f0e0e33f412d8995125e26744848b531a0a164423d8675035604ac2b987f104d22e4412c861b091611fc2e184bb02de019c0e740f38766249401c8d0306be044467b826517f609a45c8915f19b60f8c0798cef259a118c81a8cce890f19dc31583e78a8a12fc4f843e380724a9468143b386be00e4681899704b60eca1afc11119ee09945fd826917222d4c68285e90bea52fc673425b827a2d4c3808d04827b00e46818b531a0a4a741d94039807233f4243813d199e1d2c00984ad07c604445a98d050fce31441b590f8827b1d7c01c92ff19f900e60888cf7096a096409e825b06be09ac01c435f822233dc5a98d0507ce336c2fa83e3253a2674425835f0ed6154c3d0413d822233dc5a98d0507ce336c2fa83e3095a12d409e8ccf04ca2fec94e899f12a62674425895d0fde152c3b4875f21ae19dc628853101421b1c3e987a6896b2d4c68283e3022233dc1f38cdb0bea4a744cf8953272500e65358a6f10ce251c432887116a634141f1811119ee0f9c66d85f5253a267c4a9899d109600e42a9846321ae19fc6678c5104ca1d7c5fd84b50142339c2b987a6827b4a744ce884b0fde1d2c2a8950308721e8a01ccb531a0a0f8c0888cf707ce336c2fa929d132e24949a685950aee267c4a9899d1212154c25e867f007209a4132813c896b0f8c5a98d05022233dc1f38cdb0bea4a744ce884b0aa6435c628899f12a619fc1328bfb132e1fbc8c285b5124a118c6678f69025646f433644ad87c62d4c682811119ee0f9c66d85f50f8e1f44a49917b20e22054095899f12a64e4c0888cf704b2099460d8bfa87c71e3c5a983e287cf1e3c5a98d0528fa2d4c68284ad19ce15f41f38b910c164f9493b44af8c8a3ebc9d485b887cf2d4c1f344ad96a634140888cf70bd21fc440a899d133e212c4a984af17f612d4667874b0aa212b433f87a322f610e444144b5822233dc5a98d050bd21fc440a899f12a612bc5fd8b531a0a20544cf8953133a212c0888cf7090e435c33f8c5104b209a47b48153172112be0888cf716a634142f48265272512b65a98d05022233dc2f485510ade2b5467744a98c923c72251c76108a9128687e8024893b154c9c491888937269c46c95d488f7339c3f8811119ee53241eb8cb308f6201c0964497900e10b441a447b99ce1fc4407811107c20f5c5c88cb30c3611ea245c7010765121e088855319ed11ee0888cf719ce11ec24386fb0e1a205467e8995133e11fc49789530b7e569c2b8857317f6457466d4487900e121c3bd82bd1ce9121e6738cfd0922527223dc1110bce33da0dac74b036911e63f48a3088a7054c0eb44498c2a4572223d37107f9110e403944d070e10949b944238d36308220fc13320e10f8ea3e8d04877b17e48cc43ad84ee4a32088c3bd1a060eb4088864b0c9e1934340868319b6333c20f854f07c5107e2ee83bd1a0618643078d0519ce1c0c9a093a687c72fec66d8b9102ce04cc12f8f4482230eb41de8d0314da29c40888d050c32184c9748a9727ae18345c88cdb0eca339c1f1841f0846333ca65842d07aa32ca211c74b274e24a442594090f35107e1f183ad022234143068ce70c26336c2ee83bd1a06107c16e847b19fa333c37f93a708c624a448490c6883f1a341f183ad0222) (ReplayFast.packedGroup 6 0xd543ed8532929b1afc9d44949860a42bc1a88832928f02840cf8233097e510245fc1df117e24be5a795d492431d8c050832c9237028411949158ba6244e12b825c92230bd4a138090921f499c18b490d804656dc0048e3892071f8ca0348ffaaf203f41ba48fd968657fc3ef88fb8c8e135c03595df0c7923e60118857258a00ca398c6430fbe1f6431c8731106123b6321875110591cbe4f78c170e5e246a475c1150fc923361ee8038916b1094ac248938ff6191430988508af7008c2bd4851804647bc0848830908b182c74e467d8ea219f23eac67f290a435a3d5c6492b591e6632388cc85e3008c48d8b1905e2215a37bc80304c620c420c876507da1f5439146bf8f064a8a293c82121ed12962349182888b008c0ad954485574dd43818fd311150a461558e5e850f1a54a6b42858f8e1f4483841e58ae611e20c9c76123f5044e3af90e4821f1d1c8e540c7818e0e9206cc6451d01035e3b3843e81ab189c26e40c78fc616c2058c7670071019641089ac80c702840c940618e92403a02fc81f1ee1015620286be8077057cab495e880472d4c011803b0bba0154032806107ae035c063806300be0b44165870b0e260dd45498bd3074e45f422f92030256265c8138a8480c32d4c02a80650076008c06c80d701aa031c5509131085e2aec20d88f911da129424f879900c211fc586860f13aa1c4ca9286f70ada0a0c7f440618e162d3202ac055004500ee011805516a6018402f806500760752032c06507ae0f844e3406595420f544f4403b821e008c030805f03a609dc0ac8fd100760e84011403b8256008c5a980d701aa0194031806100be0e04089842f03ca2a845868af51576178420d8fc52036214474f903d1f1e00ec05841e580c6017c1eb88b515122a142f682d103561bec426410f8046018402f805515ca2d4c06a80c700c2017c142810f13d20f5c4e34055900e2df2011cb5300ca018c03090ff02de008c02a81e5050e4d242eb41e580be01845a98a7907c2270c0ea81d311d629642f687f1138609dc4f9825902560184031816f17c2010c52495c314be1eac7fd86fb2506224a02ac02300c2018c5a990ff078610640b7805f07b60f744f481d303aa04ac12c8be111f62aec02182772b8628445958ffb03be58fc447402396a643fc5a9806500c601840b7802314f20f844e1852713862d4c53c8be11492101441189b700c6018440383c906ee0f0c20c816f0bba454c02a88eb0c2a296452987f10ae61eac37d8815132e236c492898907de0fb414881e503b2570c52f41e58ae616540d5844508ca077c0f288448f57018c02f82d08047018c2ee8b5300be0f6c1ee89e911f618541f582d115ea23f4030806307861d945f08abb0832017c37d8023165646f4494892310962364adf81df14220b2c1d6835b0f5615143d08b608047018c0308be102de035401195c30c8618e410083ad222a20b247ec06100be04ac09c81cd04ee284247dcb5307ba0f6c4f4806300c205bc0328527850e149c93e48f980ca018c03090391f1523b6031806100be3a141d78e6c91d70184031816f00ca39e2474c64b0d11239e34a82448f33018c0308799207d23962b984ca917b1d143b3879a916f0bec20048b58fe21fcc54448b38e721cfc1a995e0915f0d442bb48a78a9a154c6b0489b8ebe11bc328925e911b194c2d9488b8e963e52443c42d035d220630787fc90ff0204999487b8116000a43bd60508ed21ce03b807d1dd121c640685d71cfa1f8c435d4972b3510d67ba8f91086a3e1a433c5410b5d2196102812880af102c02b48618fca215e2c6858b006521566ab841b1b190a3e76d828f1dba13d47cd485188fe17848494109906a1a2c0848688909f276c35c48499002498241ec0910a7e222207bc75701ed2076205840717fd204e038827b021920463e687ff87ba17123e9c0c901964bbc41b47cd97ca0f6c68347c987ba33d23dac7570d560bcc39d411584aa0fdc08a47218196037c7b344f389e613a439047afa6ee215c05f47a7947214823ccc3af1f2107ee0fd8f4a8f2f101c5f543bb87760cd23cac10b0ad91e4e41594e68efb19342ae87bd0a3603f43b9477785ea1fe23bacb0526551dce28d92e50a2919de2bc81df066112e62f09141149a12e216dc2db129a19da3b8c74b134d1dbe17986ab2b051dae03882ca8ed30bcc14d4737ac021f7c61047298bce15e432c8b228e370e2c91f46738d560a6a107c207040a4dc4093802f01ba12342ed40578aea077c4118057146219cc1074707900a112c7e7848c8e0b15443d146f58e8e0aba379c57d01da182c2938541089616aa376c78304551bae37d96028dd31a743f246e78aa62712372c45f062d1b8e88087388dbf14e436ec4f1065d1b463688c188db7201441a868b0db3094412e46d7844a0c9a36ac7450e8e33420b5c02f003e05aa0c6c18d02511b0e5c186c28da7292c1ee8abe8da304e46b646cfa7ea2fc2366d13f13b51b162be8f5482673eac13e868a82631b14b0e81330262337a362cbc316e204e45ca46c399860f6c5d846c1a98e33ea35fc41b2ba9084e7a0894f0fd2118c2a685f3055e19fc109927e8d7b1ca435e83e117fd1af61ed87288d0b15743de46818d3a1c54b01466b9d4a18b232ed563100a20d431ac25504b918b6abf93b88c57380c1328c3e8c1b))) (q (ReplayFast.packedGroup 6 0x21dc95287030fce275c25585ed0c0a12c42ff8ddb17b232546ff8da722be2f424ebd2a50e06096c6a4880f254a1c0c12d89d722620d3a4ebc6fb178e1a6c43b92a50e0600845dd8bcf177a30944eb817c984b1c0c12d87e707ae319468e8c0d04ca3c125e8cbd11865307e010817d18270e9c602c3a117f711b41c18aae974f1c0c12d8ba707a6523a5d3ccb507be2e9a5f6c60b0afa19442528beb8a8203b25b3c0210df62d9a5f0caaf07452f4640f9280978f004c5e392a50e06096ca6d4bc78df64a945de8703178e17e46f5845f17a1299653281f104b92f465859131179f10142078c6e978f1d0c79e4b0ba2620e9c5dd8b0a978b203c5dfc3d72a392ef6952825b101e1c0c1a74bbb9046207c6c44bab903e084a5cfd2cd19e12e4e3e8859493a3037c4e84b9187ba4f2a5c7c3dd19552e2e32182ac970f105c2098bf296ef12244f04b0d88da27a212dc48504b51726411881f18d90cde3ef85c91061096e12d833707c22c3211ac04704691b5e36b82d496cf2ddc070495f92be20c25a4c46b2c710cde12d833716912d863f78db895530db403882d4866f1d641f5877f08ce201c01086fb066e285c3f080e10a4b10b4554425b8df6201c15e825b0a4a37aa518c7f900821e1426e4a258236059236ac6d50071149634d8b250896514212dca250a4a096c5b04a2580421bec443850f08ce29240708a0f1e31096e2be80210df6096c5184525944a14945b0c3dd090a2d9a512c525101e1bec3ac8887144a4d7c721870724f92cce5b08b32970b221c28784671703285c0704b7d8c8a4a2a512c0210df6143c5128b779492158c78c43c183160f025b6c58916392c163af8b0488cf10ac2334a319bd611b4518487788de58e2292c6fb057a14946f5887700960b425b3c70316cd284694b86a11421112622480ae96cf1c0467f4b618e8a1d3464c4b4d8df64c2a5a5c44b10e12d263818701166d2d164d78b2a967b1d84197417d80421bec35b817d16771a7c3508aae966f0f7467f4b339c0a1d2464d4a9b88d62a6a598c3b903a528c634d847514612c8e1ee8b229657150475b4b298d3a54ca591c3e1170d2c866b285e91acd2c76406959c9637008437d86bb0d6a2c5e23a80728b47168c4164b0d8e020f745c74b0b82560aba582c0210df61aec23589b496071a842a04aff8c1603c22acc5610ab20382577cabb0eb62bbc3be4afb904641ba57ac40d28652bce1ee8cbc95df1d949574aeb882a04e423c4ae78ef20faa572c3dd286d2b8e1ee8ce495bf15f42ed4ad38b0a27da539ca730e792b462bf8645159b0ab408c863e959715fc3f24a31935e28c20c3c18707852b263f183b90bb516362c5858d09be2c9c31e4aaf82c22aba562c651134216b42d584690a8126863288581135e150423885b291af0e1c4d0420381c2080c46b42b388220aca560c26f029e073255dc75b27bd2ae6afb85ac8be32ae45c385f119a92ae62f185fd1711114e13b8452840f04641034ab587ba33e2558c27b00212abe0a6803290a3190c4284aad87165662555c74b00c928de2128a36954f1e2c3c480e095431d2ca554a9d94ce443a25ac4b52acd2a6e4e1886a9527270c3f24a8d88223d0220fc5fd083d25c632a8970848f185412346858eb61a12362c6070d892a2e3ad91589513028432a8230928f19544a34a8786fa2a1616f83f295070a5c1814a7f84ca0486045812087e713142bc81df07e618ba53cc8ed0f4d29de3bc87b688cf1e042334a719f9e1742084c109106129be325857f1d3a4e54ae14a6d86ce0db40704a6b8d1a575c12e4a678196444227ac83704a24bba274c0cd01ba09f2148cfed2b623fda147c28f034a0a4473184e909ea3982532d57110692986ab881ae94bf19648b14a5d82a6194c13b8615046a1a44929888c94b31fec08493d6801b0974006883490a70b4442982cc94af0b44166804b10a5294e0af956894a328f413c80e101fe08a24c3c0cf01b6037412a8251130e28f428895fc949b032c2b44a4b81fa02a243fc08b1ded008e011887e90e3008c43848618046218242bc02310ad0426011810890d7008c43548678046219a379c0230de5150601185408a8f008c2a34a4980464f72174c02305d106460118190847b008c11e40f5804603d208ec023023928f601192b69477008c97d40e38046038a104c023041128d601191c480bb008c02e40118046004250ec023143928ce01196329463008caab4073804601ca517c02326ad28ae0118b80944b008cb0f4a1f804656da50dc023167921be011886e9423008cabd4a0d80465412137c02304dd27e6011954693e7008c78549e9804654c24f2c023299d2786011954293af008ca9c49d58046532a4e3c0232a69270e0118eaa936f008ca3b49b580462ac24d9c023251126c60118fd892d3008c4b44279804609e225bc023096d038601180e08067008c01949af804643624d2c023134926ae21281ae934b06bc8eb860f085221bc2b189a49353008c1c088050a1e06bc30794d10852538c7ec89a584f61a3a4d1c6a929312686a269575078d26561c38425178122262bd88889327570ca7a863c931f1de48fe88310fb61f64403863b1ef2148a2e3c8050b8d262e01f863c930f008c06e95d7256d26167b48ddf04b24fba4b8c02301423da46ef819f167a08ca4abc64310a2) (q (ReplayFast.packedGroup 6 0x17ca574c018e2630925fbc75d06de27025f4c759119e524432a958897c31d1c68e4b9d9a6e34cc06b8c5c80bf03a41f083a1173a2e8c1bb857300bd2bbe3f38ba5179e258c40f8a8d1812070434a8aef180d2f3e40f895516eb1d243a38c5886930d24160417b82f6100a4fcd49113f1261e40f898712aa097c3a48b74978b10442028c00974b10442078be892ff4f644bf42bb857621648a34b998ece222a4e0c329065e22c4ae442bb93822f440be8815133a25744cb83d705762ef43f383e108222e945ba881f0e92255215dcbbd228e0e9c0b0914707420e043f383e108222e745d28ba32c6e0a1c5cc80e906de0aea5dec80f07c2579a5d6c47f20d52cee61089c91676493a034d27b047a02ec3f08068970f31b498a4b59a3de28f2423c7eb108d114e30a845295931f745644b49900a0422178cedf05e11c1e38394e481871f7c061456f8bd215ba4dac873136906563ee8194968f10245c34b258ec2508a457c8051f9d12b640f84ac8a6b191c29a43e3805e0f8a439c69f1691167e03c887287eb0fd4457452b8b0214aa174c59f05d11c0640f913281e717d407941dd83ba1cea173c82105cd0d06323834084931c0412441018f7e040252bc74516b113ae06d84ea899b118c26643318e8e0cc2120c75f048102f63a280bc85cb191c17240c388b6030a529c7571fcd28ce32386388fef1fac3fb4a2b93a22d1a187c30f2a81289e3a79448940f498c071423da4c608f2356c6ad1465277e3568a2a850f1fd414349d784d24e4a4e0c00f228d261e603826916d525fe9938bf68cbb153c86b430f8bf217fc641409d874e0144788400f813a003c00991312a4a0aca04ec00f101e0f24009809d061e177432e82b312fe103ca9e497f82be4ac232ec381140e1a6c4de430f801e004c04e865d004a05f442c880f0c4a1c2c34d9607254a1adc817948b179e159418190c520f2154c2a7830f18ed1976009800f090a197204ec0130792003c4bf809d1fb6261a04ec97f00260f2400782b31d320e0404e8987881e53c24bfc00f002644c41e482b31fb625fc0be84850e061fcc40a8997124a1c2c34d86b708be47dc2cd497f881e1014635480b8e1637aa3c4c15f14a643821e4c00f002644c4159878910160dfc15e9171078a0f240a495648f130f5c381465d881e10441eb8be88b93183c0d791e304ae4dfa2d0c76301325852007c013001d11a63b183a707420e0c2348f11013f027c2aac32f086a0cb2234c92100c610d61b38304857749c499083a1059612048d68327019615da13ecad109be03740b68a42832b1f8c4eb95c2801f05f4385869b0d6e3cf422f875f090a003ca929203226227741d392670b9256ec015844b0e162c9415d936b0eca04ac79e882b0e864a940be81950eca04ac0be8789195209f42ee81c905aa0d6c3f3898d12fe11a213ec70f01c201c413d9010832b1f9c4c68bc5055e212c44184690fe632c43ce400f90061c2c79e84850ebe1d0c952869b0d6e05f440783a122620e9c1c183850aaa32640288a570576003c0b295bb0056112c0ca833f175906565de8625035e261c217400f9e7a1d0c952817d08da19740078033018a0dd20b4c7e5242a1684add400fa4f611b423a8195006601fc06280cf210e05a4007827d1432270421a8a268cbb1a6c0be846d08ea26f4584865d13c227d44ef81c4813b15f480e850b029a28ea029c09d00a51a9e3538be09953183c0d782dd23c632a436d44698fce26b444189270f961fcc2cb8d2a82e71f8c2958172807705a45998469007532c61b18c5a99530324077888099372abc1d34c8d89122e9a0e2c8830fe607120b9c383155e05cc4f04c158a8a3bea4d8c429084e26c25d6cc8d11051b6636c8834883f05f441187c70fa2207c60a8d69083e2eb264cc823103e0f5c687443582ea10d264aca6f13e91726411881f0b92389c60a808b1abd32363f887f307c22e72636c025082d251e22f8946846710142068cc0804708cc13a8022947b0b74951878b1479319601784de98bf27841d04bf388be0aba5f3c80310a10f661ec8be708122fca62bc81f03c9314632c854a988f32bc2fa8ca8988717d42f18ce29877375c2ca489f835e227c8eb4c37881a4de2619d321059930ae12b8834985316242ed41a9813606a260fc40d1e1d07e61c7842903f2100a569cad304b92f463f78bd09813349c5468c0897bb045412a816d07452ef65d383a502b604742e84ba78fc61742599c3a1074e056c4f04b0b84ae174a381c40f080a315a20bc40d081e4eaa1ecc4170816310a0c9c3dd188105f65d386fb032630a40be87030e022e9c585825b1a9e54941ec8bdc96171c0c614870102fa2e9c5858c1f1b912c2e3818c290e0205f464d8c37174e2ccc5de8dab082e17e42318b0a977b2ef45824c29974e1beca744c25836e0dbc6a84bd18fe21fcc6994bc787ae34625dec38507412eee0c29124866f190c19b46df8eba0dbc36f9422866f1f6419b4ba78e0205f412d89d187ba0f5c65849c783420b020bec01302f912ae3b1918e8603103c2068c5281d30f5c074417da54a12ac0be9131174d05f65e38bbb0d36008437d817d08ea11b44e389e1155e0adc14d90ef13a20c025ddd2a5174e12ae5e3825b0e064a942558247101e0d3a4ebc115106912c634d88768957004c37d8bc70d36) (ReplayFast.packedGroup 6 0x3e139839f103e0f5c02f817d0fce08f464181c5174a28643428955110625ec00783688d0b017c139839f0d0a064a0e2c273190608f41cf8193103e0f5c02f817d0fce06445e983a7074244c422f948b227e04ac0aa87e3178a27cc5c581c50e062644441892b1b6a56041b4c5ed1a4107160e280a506d108f611e8273873e064c40f83d700be05f4407877d171e4e1c3f885e3109a275c4d28a4723d209ca426c39f101e4e1c1eb8b8f0ae6178c3f8819300be1df440f817d04ee213462083bf148f5164441484d9ed204ac838477d873e0f5c0be880f171e4e1c31687f10bc621321cfc19300be091c0c98b09073d1c0e3a28be0873f0f5c02f81930c2a1df45238b750e0631dc40f817d171e1fc41cf4a4780be064c1eb870318ee05f45c785ed13491c0e8af8b9a86af0d5c419400f8bc6003c5ce46f58326017c307864d07ae291c5a442bb9392493c610814702ae01ca0c9c2bb07ae017c407819302e6547437a805f0576064c0c883d715aa207c0be8a1911061c0c3f7800f1a8928663a49459143203d2381c75f103e03cc441845f0f9611e4095822c8deb017c15d819303220f5c56a8173103e05f462d931f0e923264441419385760f5c40f817d101e1bd40f68c07270e1c0c4d28bc70e92064a5e3c88301e61fbc22f89d10d361c2cb1c49a5901e207c4d28013069e27443a294428e07203c0f68b87134a004c1a789d126ee154c7e980bc8deb0aec1eb881f00be05f44078aff0dea07b45c787f10bd2220c3a48745069e26940c946f588de194463b8b8702a6067c6ef905b01b22f5a15dc3d7101e1c0ca8e82bb0e060f5c40f817d0fce311c37a8b751322220c49587cb178e349468b8ca70b292f1e0be83d70e060aec623881f0dea2dd444187ef194a329c0078bc6994f207c0be888308c6326237ac17d07ae1c0c15d8c47103e2f4c1d3845f0256329c69286f51a2d329e5e9845f24c6207c1eb805f194a1d143a380f51a3932960be888301e63266007947e988f207c40781ed2afe4e1c3a3846301e50aee1eb805f05762b56a92913117890aee38183d702fa2e1c56a8c472afe004c15d89d112fa266494e4c47881a311a56ac40d195d1c0e02f817d0e06480c56a4c83801e2f4256ac81f101e07b4abf87470bfe1f9c4d68999131a212c407929d13a24a941a7931903690aee40789a500260d3c15d89d08e070f5c02f817d18ee457c32981530e06233c0348ad498ef480c4eb4703804a1c0a56ac40d080a32ac6578ca7196a329456a85510ade32b20b9c9c902b205ca636c6430d1531ae2c2921e98bb17d433f4947a37a4b340958946847b549402f4191a4c606440aa8145047a11ac62f41918ec60e940c887e1290d281e0958155028a281c2cd4191a4c60e940c887e1260131668de92cd0256117c11640678ca2019a600c553133a212c45e4b0b8c1615f48c14ad3900a2b4a4d4c60f27a926960098c00898f269406784c6934b20144d4825c898f201409692a5035e183c4d291e30b92131c5854c4b94720112621c3a122621722606c60f0c9e5362603c80f03da17d49c34bf181f6075a5f4c07329312f3e5c38882977b1f841c283830d7211ac239803287eb1f7485783f510652e9e2fc85ed19a92e8e2f68cc697431d2462941a98eb21c4c0d49588914f35746b08c69114e435a55dcc4319aa17a466b49a1832a1f923bec75f139211bcb00940513411a1607a935f003200ac8f4847684e71d64389877d15761a1429f8a4904e60efa07ac0f50fc256ca503c45f047901a6503926300d20e9482d847513c1213642693a69737193c13b81530c2a312a02fc05f07ae0f845d085f917352e861eb83e100be2e8c2ff8b0917412e8e1eb83e12a52017a1d1c40d081e2dca0b9c173074527e631285d0930f35642a88d668abb11b44f04371a49e30840fdc15d029601ca01ecddf13e600f20e2c75d01960dc42bb832880bf0f5c02f95b481d3004c3b089c080bf0f5c0be881f038a03a402f9459228e003c5d1405f80be07144c380e903f60f5c0be87e7228e003c4fc8ba5179e265a0fdc7590e2650842ae864d23d2564c3be8685157621cc90283730a7e00cc07081fb09c92e8e5d28ba281d33174074817d07ae451c00781c5103e2ef25b5d2650651275e208840d17e1261e0e283d702fa203c3f3828113ae451c00789f9174a265c4c38b6b167618945d3871320012dae5d2881f16ea2e8a4ebc3d7038a207c0be9147001e31744fc899f12a6275c20880e91745275e5b58c0713ae30325decba308222ef24fcd29d18b1071602f9147001e2fa48d79147001e0f5c0be81c513f200943818ba7a8b2207c5d1c88307c21fbc5d149f9a28e017c4078ba6838b0f5c8a3881f02fa317401287030e261d64ad987e113f2286484281c498bb451c0078c0098b30f845d14c41881a103c62040e98e8a03a2612d1d7113e14ec274868c97d3201444f80dd17d130262a784fc97d344c412e4ba78ec2259442c8625175e2ccc1d0844b0fba2e9a577c55311790f265a480d3113d0aee3b381b480bf017c1eb95b480bf0aec0be880f0c420f5c8a383c917a220544ce895d1096017c5778b9d01d20f841438ba295df05f45e88815132e24943898c612b66117ca7287e1216e2fa46048aef0e92344462e4c099a4211fc693405fa28e0f241eb82bb1802)))) (q (q (ReplayFast.packedGroup 6 0x1e143c3904f0ea6480402088b10ee6032403881991ab91dce3b980e10e1e15b26aecd3b03a90d5689883549aa711b45574d518aba4d2a6a7c255106d163e90a858e98271f8c3ee88b3089a065426e80dd04b90476028869d2402522c89f811d19a91a9e34e875324022ccc1d0844d089e1f744594355801e0c5c9008c130d4d04ce1aa80dd02651a9e0078317291644fc35383a500a22f844f98d4d85fa1e1c58346a7801e0c5ca45913f0d3a1f8c3ee86a719a9352629f898a8af7183ca96443590ae10d20e1c57b038600ca3d4c7a900120b526a3d0ed23f9351626e883701ba4bba69fc03118bd34f6403842b23e534ee88782ca97932f244414d23900e15ec3f2960f056a26ba635ca9518d52f263f787f107c22f22684c0590a2932263078b48808706546368851074a1f6c02195c298d7195410c8c889807348c6848c0303be18ba590cb210bc617d46b84c2b900a31ac615825c9a6f15444e24d0b9042208c1eb8d0a8b8f19142e34d3582da010caeb881891f71cc45a188fb27ed346e4018d1a84d309a412f8c349a670f545bf4d2f881e321a14dc69d05362f82695c40f193934a65ef8dfd1c1232746d68551285d349e20790f49a43373c6438d6d243234b268ec08b21d1346e3518f9d149e1bc2167cf1f25521ce215bc2b7059d346696185010c7111462078450896712cc7324d17a00641443db4d158e2656220bcc1792b65343e78d90629a0b1c4ca108a17235a0d22681c04b247a4fc48d6455d88ea157267ed573148533de1ea8d1e99cf4e7428e41ad835a18ea659c1990399214e32795ac80930d244298cb3009128666738dd103ca379a386c3d51aa911462028c70854f1c3422842a19b9e28646b64005854200141534ce7880a363210cc2191e251146a928bf6807b00c4017845119ce00f41a3806299132ccc354c6a90387070c644434d869a0dd2677cd2d1e86344a108c211165d19c68cb832c88bb01c413d81d4886b136c22e40a58ce206443b08ced07420e0c3ee87e3086a0292676d62f06512bb60ef8c2286930b541a482d09443445c5768a2099cf1d542418bc70e71338652082df157d336e6ba94551915335618b875313e622ca603cc070eaa22ca64dd1bb055a326a667c3d51aad32a606d80c9195132fe325868c864f13c4aeb805d064d32d665a8c1c997b427c74f849f212532963469051194932363ee8c8c996b358c68f83331b45172e3f087e317f6311a2dac5b50b96318c22e4cb381960b024e7d37f091d120602484810206032c1934381870227840e189ce855b00bc32284db055932c606d80c906e932b6ab992a107f932a61ba9624994f502c23c4ca5a28a117264fc8052521326641088231afd273e3f08c8913c1177e4e78af91682177c5884677984637146b68d970cee36fa644c4d5090522762a88efa809346b402483a6864f0c9c19787571139079e0f385d69907135402046a589121a92620cc410ba931de63b85da937b56ec40546a58d4a26f41c18c9a98ef06f42e842b18d4e0ac2259c4b31e55318e754802f09c5316e8eb853b113d310606e928e97b33a6c846849f2101025e04b856c896712cc24f8f20976b31045ec854f1769312e45c9003160d311e2d5882b0d71310e3258f1c988315342a98bb68bdf327c2f74c0b8ca21472603c08509aa317a5f0c31713e601025ebd0c91b663744a808e02892b411c821849520a52f1e1a982fc8e7b1cec39e80850af5210e42183a6978b01445124ba59d0640b424f9022973b1a0c46743ab973a0ebc1d58f8e973b3d7481e4b9b9d12411c24f9052971f373c2318db0971736ec6f285e11b9d2dd65e88882814b1d840524165805e007c0b24b1f9e220e9a56acd1119111c7e3af846b175d0ec634a8767076102961d381552262064459e8329014a032c44e46a780a20e9a300d0bb215a1c7c83545ef8bde18042f38bcc8bdf2f6c2f78ddc8d4b1f8435286a682eb36fc0ba8d2c95a756bc41a4a9985be1c02205c643132509866118bc31b8e35b4130840b1c764d6a523cbcd1bba09846134a1985be321a4ebc54d1b6526a6a4d87a2917f102c45f49a59046102c23c484d923a153c2318c8e908b36bc0c895a48fab2f4c2d38068813b02745e946858a9e1a123bec6ff0e07153c37ac46309711a16231866b88fe12e22f4d53f1e3e3eba263c80710a10e7e03989c3253109ce24b88070c864ec4418898b0a7e137c4c98193805e0802080c1011105017e3f885e91105003e00783d7033a0f5c007823d1816104454c805f02fa1f9c6a382730326064463180f52262354c68783630aa61d341b4c8231df509ce1eb800f047a302c6a382651532017c0be8d1b03260da463182731a5217d407a8d530a9a1f52139c26506d2318c3a7841102fa05641cf8d350fe209ca1cfc7e7108a4e642ff8f0486d305f49018d290bea0da494e80131a990da64cf8953290109ce2f4915b1106208c687423d801e017ca9294e0838b2c7c5694193a9c2003e0e2819300be310c00741c587ae0714007839f02fa08f437a87e7103e3104a2c89ad124e203c9c3862d0bf2118ca9d8882847b0f5c1cf817d101e08f44eb93870bf2269211ec76110be064a0e2c05f0326003c26381c48183117c06041c5901e017c0c9800f0c1e0e7c0be89a9189650d49c3866b270a1c4c26285f92181) (q (ReplayFast.packedGroup 6 0x72469f814c815702ac09582b30502189450581651f9611142718269052232d20a6c80519520972071c48501de159402d85c7023a31ec01e80c70afa038c0a6816100e635449cf8c4713c216940ac80ab02560acc4028c63088a32d42da828f0a5a032412e40e381c60e942ae85b0823b016c0d68805062e04741d341ad80b6048634e831724023542077c05b01de121446f40ef890a016c0d791e304aa493440286d923ae2c2453595d71056220434e819f163d016e28280ef00b6029409083a700b605640aa87591a2904862428121007a03bca2d82b300b60e9c0ac815502560f3430d829b13ba0c9c1d08baf0fc61f841c1882b159a06b435b82c1097e573c37d83771b6637442668e0286ef1594a2d8b3d21921254853902d1cae3e948588515187616ec2204327a8b62cf422f831319de0abc1bb8dcf1b9635b41508dd10d2a1d9c20d824485370acc1938a868243121401e80ef28b60acc02d83a702b22cf40a28155025604840638a8700e627741ea86b70df60e841bb832717160dfc3b3829a864f516c1598b3d07e6329c5c78dcb0ece0c9a1ead45b05662cf422f831307e60ddc5c5829b0d2a1d9c33b87e928164d7214dc3d51b0d03be1d087dd127a1414077805b074e056401e829b0eae0e841c1814502aa2594019848519da22c416b87dd06ee1f8c09583cd062e4c2c306845f13e61bec1ad8b0709b61d944e084571ac6347c20d858c88af00f43008c9908ae1d2c4bd8ca719de236ca8d40ef85361d5c41683a1032a016c1d38159007a1f841c1814502aa259401984d9090a33b445882d70fba0ddc18b930b0c1a117c4f986fb06b60db45368b0701de1d943d08835083227042bb858d12f6115e22b86019bf6355c6c68dd118b22d3c86a458d9b2e358c6cd903b228115de0ac88db124a0fb45038d6c886b3834728849f1c9d0a6e242805b074e05140ac81550d3a0c5c3b9948b089e173c66a87dd053504863218d350c761f6c09043d5987237846fa8dad150a32721bfc3270fd217846938c8a864f372c34a867684fb10d4019405b890a14141d3837f007a0c9c02d85e50c3e0f545fb945b04f90f5630f85e5007a569404e827d850204ac15980ab088a2f6c1ea8cf704d221fa02dc3a700b60c9c1bf857f04fa05340b0864515a200c44f99478888b0a0453f4327874e016c1bf858d18da1884321857f148634d45dc8f588243190c667405b890a016a063cb5d142a2afc5208adb13f62cba02dc05b06fe0e9c22292370bca04ac01e809d0566031c055945b064e4d7c090845f17863d845d84445874e016c282803d02560ccc31185cb0741016e02d809d088a05e47e5935e888b0dfc02d83a7090a031a1f9c2b313ea304465387c51b9e37146df8d971ada308c15083f2818f0594271812b056600f428295a5150e56f40ba833f0aed016e282837f007a192c78e805b0e2605e43ac95b326be561c4ee94211a06345c0a694fd1636111403985a712ee2d745a88b110f5211fc300405b890a192c282837f007a016c095814d02c20ccc03983a10fc61f745fd89e10db2329202dc64b0a0a00f41d2905b018e1f8c3ee84e30aba2a0c36c805a86ff0e9c1bf8c648ffb28c4226804086ff0e841c187e3193614141d0837f070600f41d3812b06661ff2667c6d914d531960b287728a4724f46a38522987720a423c88e31a41016e06280d106ea016a001cee71ce6000a0bac7e902ea2f0a608c5771a5e34aca5e840f0b3631fc6508929098a484a2bbd469194e269c6e28dcf1b2e372c4b0941282eb1fa46e28dcf02ea365c2628e2c86af0dbc3ae81b70cfa06842bb42c185820cd41ab4bdb9a66319a5dcc58d2b861a340b687a51a9d048665a828107aa09a4090458d8c8613a42c689930c72319459345238fb2148a5b8c41b18e129fe5bf8bb916e229fc5ed43d587aa303a543ce0b1b66355c6f38ca3187e37ec5438d8c980b106c6874be58066421c41a4b3d9046207c6c549eda1de4644419405b81a2034c50a89ed14822d745b2878d00b52ace310895691bf227c0d780dd23c51eee3bc87bb11be1ce24e0c411080a30623fec3171aa63f2a3b9d5bb062d14568c48d27028113566678be4888b43b4559883285370c5c14d95bb291611346a64333942a27b455f8aa506662cba193cc7116fe319c5f783331921067e00f801d0f0e1e1417e84dd0e7d028e3a7874d1b6500f60518485001e1d5c97f832680470d9c179802302b6111497584d5007a067a011c65500464b4a26dc4db0ff9136626c87850e710d56529804d037d0c9e0518485001e1d5c4b283170ee6028c242800f26161bec34e8757062e0b3c22f904f12ca0e9c0289131074230143f183770fba0e0c1c285cf17c227cc16b82ef160e1d943c285152a4a0c9c306835b14da1ff463b880f17a21e841aa47fd906a2f7432047a18bba1ff41e64355906a106440a8997133a236c492884b140e0d54608879d07da5432306c60d167914560518485001e0c5c1d383a1070601441c289f3160e1e143b287dd0fc61d5c4b28c0502564c2c37d869d059e117c827880f13822c7c1ad8a6d10be282c4fc8bd1102a265c4ce8925109654441aa859b0f421e743a585531b250d5661d94da814712141aa4059a242013402c80a30a2a03349c14355801e480418b83550ee711ac2398c5e8333) (ReplayFast.packedGroup 6 0x54940028013018e03d400296070241031e9018031890a001401e803100261142018c03d01c6001495284d5018e03d4074874529621fa464c91f70061031e07180c70c461e22063c0f5000a00f40099607018e03ba07ac6bf0009038e24280e32c0e0012071c0050026001416e8803007a114435f945b01c6138407a9525101621641d38ad308be04ac0ba811c81c70b7440180e281eb001435f80f5048e048601e80c728b6114400288030742202c22f82b1074e4dac0958765023a1fa43e086771b9d03d601e80050d7e031c401869b101603bc5e283a681df00141d0855d101503a63868be281c7190c4c9863504c50346309916e813b1d3469340058a0a001202bc5530cd500ee2c2939e806317944c88ca7126a34b45e18dbf1b8e17046e240238e8a1d9c3804005a26212140028031206a00ec01188de807700ec01880050046015ca92846880af1214018805702a204ac01e84510046001481a803b02260cf426a8bdb01de52c202bc005006219549c8875f177a0e92011c031000a2a546358655043254942d080a100c6008c490403b800a00ec018c00500621d6c02b83a1036e0dbc29787dd0fc20e0c4a487bb065d019e403852480af1214002803100ce201407180d100ae051401e80f50e262c1403f9087154a29046028abe80cf015c068814500620014033809d0c360f3407a8081007a03d43898b050106421c7eb8abe81a305e4018405780ae00c204ec0311afa0012033c03112de001202bc0050eb6564c6824031806200140c8800516760272018c4850061014650a8af9157e2cbc02b8b408087193430783c924022d22018c043006200141d38155024200c41d38005008600f464c81550256019c028880505661d7c1d087e30fc21ae4603871f08be36bc0748149018a03448438aa514820dd420d8e94829335b46c185f3055d048632385352112317a028c60f00a1010e242804281cb163c35c40499ada35d47ad8d82808700c41598005007a05cc3af83a7025605540a280490c8e03946d78b3d00860f3461680730d72117c1578cef1ada372c6e88dcf0542106c1be876711cd010e323814502aa1d7c02191ef038e01cc34686b909fe28cc4c5863d0fb6095441a40e58c8e1a7447d84d703b6186c0cc404980620e9c095800502e60acc01e8c99024201241e68ca7143235b46118dc51b8e077c2a9847a809300c4002817302421d7c01e864d009205540a28b0501ca1ae4ad0807281cb081c09582b308be53940a680e5023b32644d68829124e238c690940b0b310396159845f01ca0474a728207029a04ac0a4414d8fd235b46e58dbf1b8a11fc5768e30829332644d689911052349c493893f11c61d9458387f9097e0b5ca8c94cd0b32546c6014121807a0acc422831708be04743a680e5987e379c6c688551ba2355c0728dfa823b0acc6338c7117de321c6458c91083603968a081df125d0126002875f074a08b43ee8383070a11ac2398be4806312140028031100a237c59d83170d3a48042358473144a03a41d24031800a2cec3af803d0c42039426a803117b609fc3a680050a6a2cec01e82810c420cfc1598049167a03a41d2812b04c203be59e874d0fd2269c4b081e51bc235d41278de481d31d7c3f0933913c1012659d8317068211cc1c083a4806300f426a82810c420cfc1598c9900621d3402482610256502c1d2906f0fc246c2072c1130009038e49e89ec806354f401840ab89d20a2c3c684f480b70c5441b40518c9a1b6a024c28109aa0acc64c80310e9a329c130403198ce31c45f78c8716fe324420d88be800b44c4002805b006212141d083a72a4a1f8c3ee838309020fd416082cb0ce20c941b38835085e3fbc12a95fc806314140184047952e1e32018c4850062016c1d087e12b66012401e885907061f741d3814902b604aca928451000a282c31283270bd21ae441582c1029a2984421804680930e843f095b3007a016ca9284d510b2187c1d3815b0bca00141d087e30fba2a0c1c1812b167a1144a2d856500920c9c5eb86fb1cae429c83b9189171e0a843b38d288063121402d83a10c9e1f741d3815b029229941c182c10db2011a002c005100a016c01883a12a4a1d5c4b2850500b6216407180050fc60c5c15889f8806300c402d4047905a011c11840318d4e0c5a002c05b000a426459980310a4612141d082a706ad001607180ab00b600f41c98505090a1d4c18b869d2a4a312c90085e50c4613541d383a12b76159426c80512916113c89f86a72b7a1f742e78be1060e03a4240832114da12cc5cd8ba5219208dc0028fa51d6a22ac1d781a501ca471a071c85300b5011e0238f6d059502ae42c805ba262016a052cdbf08fe372a02dc05b100a02ac07785c707421f843f183a7013a2f4c3b080e3014903be07780ab00b60474052c0a5013904761d3812b0742121401e910724060ccc3ea85ca81df02ac02d81210eae0e843f087e3074e201418b809d01c70b3c63b40ab80b62014055850f0b22038c2c2883517ba3bbc9d4902508b6176caae891281c7016c055803d0b222284063880502f24d7c3ac87132b660144a1087e11aa60c4a055c505090a038c077805b074e02ac8668c2b02c21892055c3a7007a03bc08e8c7b01c6159402d80c7015605540a2807302c2317c0189499029a06ec9bf416182aa))) (q (q (ReplayFast.packedGroup 6 0xcc2d381f328e10e0eb188b0c80cb0c9c0328cf0851f1d2c14743819ad634446b9437f8ca602ec0fd936686ef2e7c66e437599ae332c23194ee85172674425899712320a2a1abc74b06790c9e1938c530e9e33421a0c00527d508464118b2104210cfe5fa88f119710cf666292cd19910cceaad803286631de43fc43278e961d34622432588324ad2181c03919ba2ff46688bab19f10b062f6854f017a3392158cc7b110509862ff94c4845b344411641e38aca20844118e5903c635da071ce111caa127c72c403b8076038c00782b104c20c2c2ee800f0ea61a7418b92ff059e11ac9809201000a08640199147030a174a130c00f062e00ec23782610563003c3a9869d062e00ec97f904f01c64c04237845f2402001413482b0854f0bd40ee426980d60bcc42b8b4284c300140ccc3dd174d04ce2c482a6807700ec2ee8133001e0c5c07181bf101e066461583cd11da255a0ccc00f062e038c0df8133000a1b3401d85dd0ea61a7440786bf059e06644028915035d066618b81bf0ffa0bbc181833f062e1ff417781bf0bba098402581992bae10bc0eb817324a906661e6833f0bba1e84347827b033213d2130c3cd062e17743a9869d240211dc26c8261065e13c407d868e84c30cfc1b68a6d0ad21e8201dc00f062e038c01d81bf94a6013c0df403b801e1afc007869d04c204cc18b948b000a44fc1c8803b001e1a740718345001e04cc0028c1f04c2203c160861b0aca09a2130c0e3001e0c5c3fe82f5001e1afc002826086071de4159844d160d0a366ac8d111ab504ce071800f062e1a74b188a53051a17740998c2b14de34c2099c5dd08da003c34e96310ea6480451886bf05de0bcc16782b3135e00cc0998d31054f2014a83939e8267192c5958132851b003c35f817d000a003c18b845f209e038c15382c10d3a58c452985c705190b063a9885c854f003c35f82a685671de46a28b06854f0014071800f0d3a58c45298261983e203c82789d1069e55fc68584ec81c7003c985870b001e4c2c38980e2845b08b46cc40e381c609843ee87e3000a003c18b845f0ea61a74900880f054e11ac23989b71166439426b8bbf05610a9e0718005101e0acc0718005262a003c18b845f101e27441a793872afe4ddc27689970fa23a1a071c00f04c21f8c3ee869d0ea60c5c23a920108da26dc45984bf101e308422f800502fa038c15385c717a234c440a8997069e55fc0f6891912e90a9e3f187dd0d3a1d4c4598a3109ba037caf04261854e0984002880f056717e49c342a784c2003c34e934b1a620a6e3a98f5884c30984007831708be1d4c34e800505360acc8a382b1054e135c0ed806b25661e1445887950ed615b2159c29b04c20014007831708be1a740be82b3051b2f4414642b3a73e1614158429b84c2003c18b845f000a0a6c47d82b1901e27441a79387039e4b249bb42a78ea60c5c34e91cf11fe141c16588b100810a6e14d8005001e098418b957f12ae4c5422f880f069e4e1ca8a81ce8537003c18b826108be00140be957f101e0d3c14d860f228d0a6e3a59315101e1f9c5e88815132e24949c3829197262552147c14d0e9a344463a422d829a1d3c56a419f8ea60c5c34e948b227e08b43c3819f05fa2f82146c815132e267448c884b001e203c0f6834f2afe0a2e4ba81b504ff12fc4204261800a003c18b869d18424c543a9880f1eb21594130826993a207b41a7957f0aa239642764261801e1d4c2d14247960e3ac4197423b99da08ec0658304846f4a5c34f8a1082fb1bec985817c845b1fe458382fd01be130a0a4c14918d21d2c637421985e60772108c8231cb2261c6b540e58ea61a74072420788c6453a0d6c7f116c1069603988608157316c055868e833348040ad419193aa10ac41a41798c16392a0bad4111b9d05ce29d883682cb1a8c37c41618e9e15cc9fe415f9942322c62b8c8682b71e1c3c280e082ab0b7c0a8d12b23fe1c020a6c14d1b2a1d3c642414d8e9a1d2c63941498e9e1d346b041459c1636cc6fd8e0328de3742090c29712910476402858523ae20d41ac878d115e14fcb0840f5897e0102077c69503be0cc2074c1df0af20cc2071c7e10ea6304c18b40c78216159a028c6fb0a3205f201ec0a318fe1d2c65140318e9e1d345db4005a26200149888485000a00c440480c7007a161486683a702aa051463b8b77147500f60639525000a004c00280e3254a031c1d38159025600f407a8daf01d22be43f4805081d3001401880c7074e055440480e90fc627842448c7681d300140aa80312972317a071c0c7006217241d040c78062031c0718c2b0c4a433400288090d4a33f456f40c7800a004c01e8031000a031c077811d04222ccc07494b8823b03bc1d38165000a581c4de40ef807a0e9c095815f066603ba063c3a7006206bc58491e304a2032412a80c681d3189464640e3835e493412a91e2818f001497f960710164a1c7e54031800a4c442428005002600c4a92803d000a038c95286bf1b5e2cf422880c70bca52c41d3812b000a01265f9880a806300140098049000a00c41d3814502aa0e843f1838325fe202c41589f31599012600292a5007a038c06394b10fd22f6c14085e50c3e270426a80f50e9a2cf407489ad124e0e9c095828d0092079418182df148e3f82063c031237603ba018c4850062) (ReplayFast.packedGroup 6 0xd7c001803b02fa0cec0c782b1056609cc09a8e93067a4ec416342b3900e0c5c34e847508da270c69185830fc90ac62f6860507ba2e220a4c003007600140be880f05660b040a4833d2082063c0f18c1f05260984441429387ba45ea0f1c807070e1094b2083c707ea111a0a4c2b305820014001803b02fa1f9c90083170d3a0d5c23a846d031e09844e18815132e236c4038acb0fca1ff42ce89af05ae0a4c17d82b1078a307c0f1841912aa052495a832685830acc001803b000a05f419d861506ee136464a8c1f067a063c3f384d5131a212c1ee803929e60b045d144d5992a0b1a1bbc29b00050ace001803b000a05f4820818f09aa098426c8c1f0566507409a86df1722220a159c4d9000600ec900831708ea11b44e1837708ce0aca1bbc69d06ed13669d8803a84c30f7413044d59d26000a266c425070e201c3228acb280655d4ac243f5870e0fd224fc4250d5a110a234d11d15ad107e3f28b030b590fd62bf9397159651740d2869f08ea0d021efc807084a235a11dc04d047506c632285c7036250a46f19380876f1b7c98a4357a4020c5c594846886833ca406c85410c450cfe2be860b10cd0cee820844085630ad43b440a997962de432e8bb280630ad419d4003807600140be80310152000c0cc833d031e0ac460f837485630cf40c7944b05ae0dd49968c370f5e0ac2163cc1f1105000e36f8002815300c4001803b000a02a42ee82c706ae2c8a163c5f901530014018803b00061b7c19e89ab183e05f4163841f01522c8a163c005006200ec00186df067a26ac60f817d03a60474163433d87ba1b52142c7e70522265c40a87c71b4900c6002803103320014018818f00060edc827831708be05f43f38285102a265c4ce890907820f7419f4285800a00c40c78003076e413c60f831708be05f4080c7e7102a265c49282911a220f74674874b198d00c640780050076000c3b083b7209e0c5c22f817d050a04041a08b2300620f7419e929d19b1040601d8003000a1774080810c8683307c22f83410fce4ffc1488997102a1f1c0798016852324941484341868224ac4cf929d07ba33fc3a58ccc850b2ca4142828886832ca422f869d101e16542b882cf2a1e08041ef83dd06810f7e9268288878306641e083dd19ba3314a8b8cd8878336f43a58d8e876f06fc18b43b58ae6211a1abd3e703161d8489280bb29161b34afa8443044a1552080c76124020c5c34e81bf165200c41428219059e0d5c24b81af14da174c19783b702010d5e274868f0a761b8a158c40d26750a2634e8356850b011492685851e3e543c10041018176013c43540ab831616141678e6e80631a7418b8761059e0f02001c0030562001401883dd0be100c600282b1101e279c5918031262a05f41ef80aa80070ac40188005262a05f42668c7b1646000c24f80ab8152207c5b782848153220c08087ef0511000e1588005164617e4158800500764c5401884cd18f62c8c40786bd13ce20340b38273035e26ac612889f026a083c055882b0d06033423180a9062a000c1fa86af25b20b2c1da948d273d133615880050076203c3ac835f09671c4c5c2449f8bea17f4240c3dd17190f7e9e587470e9e2dea158c031000a4c5401d817d035a31ec158810d058e04740c7837591060c0e40f88cc858f1f9c09a89911256220c3f783dd06062fe43738374823b4ec408e42b1a62a09cc0e98135031e066415841d3913e22bc1e041ad8076201c24b812d0eb2345438983f5003229220c7c7f10fde2b8a09ac3dd29250436407952e81c7062c30781d28063203c2408005035a413c34e83170ea64c5401d817d059e522c89f856514161894018810d0856109417e819f17c23ebc02580e3179104360029315090206b4407904f0062189450585650ea60c5c34e82cf02ce0a04487803b02fa04345e48e3d1c4a38fc5b48e2a8063203c3128a0b0aca059c19383df176a00c409a410d900e243c34e831724024c2c7d7819f070e1f9418988390096430c162810d1cce063c0ad41ad890200ec002880f058e06b224ac69d24020bf443087fc858f0c5c212842b0d3a1d4c16786cd291644fc0cf82fd0e7e2f84025882d0c624bb4a9081d2835b203c240803b100e069c18b845f0d3a4c2c3a98005262a0b3c366948b227e159424283cd0c3606b416387e319aa012c0eb8b3114ce34ea163c03b100e0c4c1e2804b058a2f642188cbc835b00ec002817d070e29d43f282c70ae2038c244888320de06b2244c3dd064d1216a938ac91781120601d8481084a1d4c42e819e89034ebc01d41fb8fbe07ecaf443d998f60f644aa447b8d2a2a62234c475073f11b41cf445b8236213a22bc6b90d760b1401a445183ae278c0e643d987b22d1c20a8796888b1c2c8224441a03a142c2be8607163a058a1fac2d52b12012c35d43f38316183c89243d58c864a2a1e4c387252d0ebe16381d286ef201c5654135826a3daa1abc2cf0b0a49f21a0c35706ed00ee007803b07920d0418b845f0ea60ebc002817d101e413c98f957f03da0d3c97f828b253a28aa1a0c03b06820f263a98454868305f400283af0076413c1e98341062e117c3f988150f560cf21d7c03b047b08f4429803a874b500419e43a1933a212c4cb8925114e0a2c6b38d111ae10cf64cb892529de0cf41458376870b194c23a846d13d2)) (q (ReplayFast.packedGroup 6 0x302a222cd9b08fe36b2221cdf51b5a37842a682e687df35fc679837b07dd0af640683110c8e3d2c15e93c9155a061c10042b18b0a06b4a9f894d24f903f61c482b0806b03f447f8315006907868a583dd03c2435c624442d87ba33d4627947319fd08d6325827702a608d4229418d8b1206320c8c497100e064204cc55f01320db4409442b8a2e1b821fac80708ce069c53b842d0ab10f8e01989af07890f563ab8454878b0e2c0c1814700ce21921e0c80d0c1e062c87185d4830f10b40c343bb8c9a567c26780e0876f109453a43a5805a0e2415a95668737028432a8f69073608c21d0c75501be1344539875509a214ec4f8439b823255f21aac65509ae07c431e433d9046101c4aa433b90422dd2177c75502b658aa174c6150d210b1e3c18d1a8583135c47e891085630ad48bf42ad8316183c22e828e847708ec2aa42ab8c1e1a3a147c497100e056c4184165900e1e0c15e8164851b15fc19b89a085130f741eb8caa84df0e1c565424b820a15a2124c57f055907468af81d0818714fc06142378b021292119c74b2491080e0408202845b10443ba414b82960ba2108c8210e5107763ab81dc83e720145be41d1a7a211220d4c7f1049105f60c993b282931e3441a853f0fb6542a09ac9630e45040e17a8a53037e0d5400d801f01b2040c3f093a1172d040e048883d09b90406b1d829e8007000c009803a815717e49e7406587ba019201dc003006200ea054c5f908c60a12018d2a50e16111415e945705a2040c1a64003800602ac25180ab000600ec002817d101e00c41af8ae50fde052409a831702020ac440a899d12ba212c0544101800602ac407800500620d7c09a81fb062e00ec0a4848915ca1fbc0be86c5058e1b14a148b870201067e1ee94c2826b203c01d8003015600c4002835f029205f40cf8135058e0b04158413595ca1fbc40a899d12ba212c09a80a987ba0f843ff80a9050e00e209acae50fde11d4407835f08da270c24482c1046e2e1c09a8882833f0014055880f00760d7c15941498eb2561c9af87132842201c5c2846d13d2188c24b89e4806302ac001800502fa457c0a9818f00620c5c06c888d1722297409a85dd179d00c6055800322be00140188a5d04c100c600280ab0006457c0c7817d00622e4452e8b87004a04061498882806302ac001803b0062194c0a9905b08ea48044e1869d100e34f43f2833b056a1252055c149000a067c08081490156000c01d8005033206a4086414981560c5c002817d101e1f9c0a48b2313ce2b949af87ef067a20544cb892508c60a442cd839b007217143b382aa829302ac18b8003007605243b080bb0d761f843ec86a11a7a0edc18281f3051e0ca41628aac829302ac18b8003000a05f45c88149170e009414981b191061f2c3f783dd199a519c66c41ad8c924a4a0a4c101000a02ac18b803b02fa4ec40a441a984ee062c1f9860f08ba092c35c85690f2504069af80ab800a02ac0cf80ab000600ec002819903a20432055c0ab08be000c002817d101e040459189e715ca06a43f78815132e2674492884b0b3606b419e8285073600e45cc85c4835b0014080845f000602ac0d4817d15ca1fbc40a81ad0952203c1ee83a4835b02aca7b80028203522c00180ab0ec2117c01d800502fa06b40d4833d27620a4c2aa8087013611dc227844b1cf2063c08088150466265c48c8925181206c20d6c0ab0ec2117c001803b000a05f4407869d29fe2b9c0d6856504de063c30d8815132e267448c8925109608440808827045904060c78101110508463e88595042104060c78815133a242408083c084df1d8434e82cf29fe44fc14481dd05de1214ab8826f08ee113c73c426f993e09ba0d6c0031eca02ae00280ab1722117c001803b02fa06b41468b87004a043414988830fde0a141c0c3dd19b10a361468199033e074613b81d08293074c0a4428da7b6105c1498b9108be0f1413b80e503a3522c307818b18fa074402595bb00562d2a0cfc5f91645052620b8293172203960c7888281570a34002904f01ca105c34e875308be00ec0be810d02920f14055819e8293043420b818f102a265c49281491106208c1d08380851b000c32780e5240200ec407913f29162b9c4038497033e0a3441893af0f0e1e140ad83ad11f201c40858ac107760b2a1e2cb2309120a12072c80f078a0014827869d0ea6117c0be913f059e04340728b2313ce2b94244929d050a265c4ce83011232212c0a640e5800600ec1c38807146e109424280e4878b214c00143b781761a7c3b09405084a5904506809b08ae0cba1cfc42b0572549a1c2c46d08ea46ec4e183e300e62b2a137c01904de568a19dc583100e2b2c1e29571209506e641881b925190b0623a857d0c0e2c741cf41f3805201fc2aa4143870e07cc0a1818321ba04a2147c76101761a84039809b0aa90a36403869d033e4ebc559858525da0f52018d201062e11b423a89c30d3a53fc0188384845b08cc0a681b1880a0a320a6c88b29421d94ae24149829a0a3c1164003807600140be880f0fce000c0a486bd06be0b0416382b306760cf457287ef253a265c1bb88f1036213345c14377826a220c2218c1e867700ec0018149000a203c1af82b305820b1c0be87590e261b7c1db8b851722188c72d8bc8858f001430285ff09010b06002880f0292) (ReplayFast.packedGroup 6 0x11fc85a431f89b20a0435e8167263903e63ac871328424a9440395872b1626bc01989c30fca1a4c05180f9276250e41e240f98fd611c41ed83df04220dec36140a38a1e12349a94053a9a602cc6fd87cd00a617cc2f38dd12082379a029c8211946104c3f580a31ba215d40a980f9132a014c0e1c03d28ce36ca029cd8d01fa328c18f8daf1652070c037847300a50c7e1bd85751042104c3f593ff08f2117c1ce831b062e382a187c57510424ffc8db852708be0f9a07ccde70cb2459c6d9875f048203e470442418cb215d43fa917508fe24c4499914f1272254422f848682a737443158c3f266e46f449689251132253c01b86791b1a26546f340a399460904329815322be416c6f386590af2028c8ba8e0905ef1c2cac840a3904224c4499893912aa25443a180a308de121a120c821194618ac78282bb1b65035e4398541113500d63af869d189601ac26b85192102293c1a38035241502ce05980d70fce096c0cf824101fa0f74626803119ea26541cf8cbb05fa208c04e87650ece1fe401c4241a862096c13083dd19c631343f8874d26ea220c4ce8823109632ec403843f084a1d9441c40d78166534c67d86c1048200c46fe80d7104626546c140d7992e33ec209874d0fd61e3c4aa897b0d82090407e83630dfe035c77d809d2662113c3b28995073e1a7417e8f9c8483325c17b861b079a371c01883631bba09042b9874d082637f437f847f063e519c1878da8863f207c72a8c4b26610c3e1b1874d08261fac8378efb013a117c2a2876722864cc2120c5730e9a104c3f58def10424ffc41481e515d6519c22f88cb073a30d46d4831f0caa1d7c04382410a3e1bec60a42f7900e0bdc4108823103e37bc6c193310afe0e1c37442f78fd61e3c17b8dfd0e16515c2588765089e122a17bc74d08261fac3c783630dfe3bec15d844e81f31c2c34d887301f10b8e269844683c336fc6e78dcb03b71bfc17b40b38f1e534c059830f0e9a1d1446681db16520f741f08b7305c60c9a0edc745119a1d0c2ff825b0aa605940c78815133e254c33f825b0bfe20544ce884b0aa61d343c783dd03c210ec193960903b50c3e2ff825b0fce154c18787c70fde0d0c57a831886874f24a2b84172c150c3e2ff825b0aa620544ce899f1096254c3d1843b0cfd02ce01880b284d710ec2f38aa08167534c2a9878f01661d3401e8daf09b6327418786ff04d6322c59482e3932a03f416dc6a9006611cc18b426b88fe076c3b282db0cb2490c26b8521190e1b9425c41db8d3a2c1c0ed84bf15d2490a059d4d30aa6520c05994891a02315486b897b12fa258c4ad826b04de25543df87c1266a0b8c1db899528520aa434e86c90ece13b2171d33518aa330c1278357007109be4108823095a33cc661869d079109aea6980b318aa154ca4490d71306254c4be895b1266241c680826f19d61efc3e087c30bce11fc8ba867f09761b2c36385c30cc209ac1a18ab68167534c40394830fd602cc37f8471193a0b8c5a689951c0e361c1bd912b06bb106441a42e38fd6154c6f082e71bea0b8c51b8c392596078c6e542e38aa61fac1738df50bce32746c3882306f6122c9ad8765086644ac1b08e0681671faca698553100e520c0598471193a0d8c77d82e31042208c7038df51b0e1a7451b8387132a30e45658de12596372a059c7eb29a6154ca41826f06d21faca41855301662cf477d91890ece51aa059c7eb2906154c059835d23121e6c4118c9913061b0c185895327ce06b46b185dd140630621aec76506c21fac64c90f88167520c26d8c7101fa0e7c41182fd01664622137d4d3290609bc9ed855307da2cf43b3946b1df509bea698553100e520c34e8c4b04de0d741b4c3b705520da43b2938086d346243cd87cf0f8e25e21aec55307da1d941ae85e706c60da46ba435d86c20d721f6c55323121e6c3e788230f8e25f46ba895b26890d8634e88070ff2076c18b88392bb643b42bf948a86bb326418c426fa906154c64585e705ce11fc921831910463954638826f0c350c662a98237846e3bea187c5dd0e6e0c3a186c37b0fea15cc18c835d06c210c418683ed11ba234c499896d0672361434b8699025e04ec330865f2349146634e81da883f15fc7948ab908da270c20f4517827a539435941fb962e07ea124c7530d3a2b2c1248137138514563af845a8a1711ac23989c28a0f11d42ce846d15250c6e16f8823063610c4895450586f6336a088c35b022113fe775943e89eb321c09c8bee89e3339c2b2448f93560f7a1c4c1710a550ad61c4876e852f0e2415a82970ce508de21d935a82bb0f6c238847f0c4617bc360865102ba08dc14086bd091e09947f843db99d60f6c5e6447197be0f6c680415d846e27a4238815d0b6513b69c6803889b72dfc1ed8c5489b353545e144cd881a29f2156c5e10999074e15681d2882b2074661841518310e861d08c550812330a1d0c413080e31c217bc2f715dd025e7e383a1012e450a26acd7529f63792268c57303ca2bac09589851871133e2b993fb03c912962528dc680a7053c02944cd8ae61fd426544a9881a33ea252c6e718451256206843719f61c146694489881a3402242c40d1a0d1206411881f1b1a53ec7054457917a0bde17b828688a733ec89d8cde876f201c1db444fa192275c7014449852e33b2223c6511a12))))) (q (q (q (ReplayFast.packedGroup 6 0x44c41196131b2d025e01a94d300be136c3e6880708e24cd431086ff098e2f54410819280bf00d4068805f254a1c4c3ac95872842145cac58b4507b611c423f84db0e261d64a108807092e04b404b8467091e27b42768b670d860b7c835405f806200d4068805f18aa341c1b180b319d6520c6809489034e185439b8cd3046a153c5ff90d7011625ec4be88c51232256c18e84f9050e0b5c25f80410071069e01a80d100be33ac6808d07291231540898cd30a9e435c4be895b050e0a6c276405f806200d4325880700be1854084405f8fd600d406887cd08e200d406884db29060acc02f40e98ece1a5407441978c961bca0c9d389013905d68e78a4b05a905966f08dcb274e36b207cc8210cb208ca059cc550e9a341a032c7490fd60dec16f912b261e1c8a02fc74d09da0f7c3b3869515321b0a01ac05f006a096c059819f28622ad438987592842119c952809700ca143c443818b132a292407082930a721ee40388a1f0ab2075464985dd11061fbc3e4406580be00d40598ab50eb21c4ca10809727b600d402f962301662ad495287590e26145c1309421012e119c17f825b29a6019430d90b720f2035e23f8af280bf00d402f8467254a1c4c3ac9421012e2e1c06b850f110e292407085390ac204148da8b91060617fc12d80f918fa182c0d840f9a8862b9206bc05f0eb21c4ca10809727b6017c95287590e26145c01a818f2842119c04b82ff170e17fc12d94d30526019430d90b720f22bcc23f80f9119a07046b282df1901019638980d70075017e01a85ff04b61f9c05987ff0602017c018899500ca0a4c08e816529ba07044c687ef109610b20b2c11d0ffe2654149818b04b61f9c8af81f315fe0ddc1ec87ef12f610b2032c0fd132a0e7c17e8b290082327c78f82db08b239e202fc05f00ca4f6a02fc0350166452c180825b00ca0a4c08e805e80cb00d412d85ff0166452c3f8881513320194a6e86e50155019618087ff0fce07ac15d806482bf1d6438994212b2621cc019411d919a0f745d040f9919a1d24a7640d781ae188c39b40d781ae1a8443b40358166534c01a8e030eb21c4c5c2803529a602cc70192a51bfa37743fa846719f6325c20987eb0eb21c4ca1086c1012e0bfc700881f0e921a5407c941d023903e69528dfd1c021a543a4881f0eb21c4ca108ddd08fe1fd420987eb01f204766e38309099d03e66f78e01254a1d6428b958b01ae4ec46d484e31b06131483340a38d2a1c02029c2bf10ad00d605994d300a600d462a8d070e261d64a1092a5012e3404a4180390d2a1d2405191d7275e4ec43b284191986552438087c50489028e3ac87132842025c23382ff254a340462a8ceb0a2e179c23f941d0c3641a49d89548806b014c40394d3006a04b4a0e80a30b0a221c952927d27623c7c246953f03263bba051c0351e4e00d4233941d0eb21c4ca10809705fe201c09692a50922534c0ae80a3032e2e02051d4830eb2186c1e68b3d119e191ca2d80a301f236fc61381751b3503e6a2d8b3d0fd625544a780f91b5a280c61c40f9967a1fac23f87f520d24d6415040a389ea057a04bc807034e0cc421290ec806b1fac05994d31946104c05180350b0a1f3493e839f01fa00c4188899505fa0ac478f8041023900d605994d30fd6328c20980a31ba217cc6f38573006a36bc705881f01f207946c68a37266d00d66f3861b1ba217cc6518b6316be201c3a9869d02ca3824625847f03a228dc6c68035089e15948584035989617cc23f8e550ae6104c3f58097006a117c186906e83a34cdc22d8f5e814702cca6980a320821f32051c57f0166534c40380a31bce1f34227803d0bce07ac705881f1f4218ac1c281d083d715fc40387530d3a059414b8acb026e312c1c58387138609f422688b282eb1d3c109415d9416189418f40a38afe1d7c39b846f0c46501406c81d10682055c17140538166534c0298d070e261d64a1092a502ba50042f395872b1633ac051803282bb119c95287590e2633cc0ae8cdf02ea221c2878a490a7219f42ac803928de334a0baccdf1a0233ac30d85170cb20d820aed2a51a02201c3ac8713284233ccac3958b135e00cc4e187e501461a7467580390cb21fd423f854b19a6035c0ae40f986f6104c3f5874908f20e7418d4037827246f48ab803680a71faca69805302ea0c2407c81eb17a90c262ee87590e26119c50583cd110e143c0c58a4901c214e43dc8071143e07520bad4d300a6520c3ac87132842119c95287eb02ea32445ea8df503d60c244ca88870a1e0bf46bf8a4906621ee46fc87650e9211ea184cdc51bea1d643f58dd90c36145c3fa847f1caa4d6457387491bf107aea4187590e26508440395872b16035c4d780330a82270c57381eb03061c6c1e394692762269c0ec841911b20fba0bad4d30166014ca4187590e2603e41848b850eb21c4c95288070fd64f3430d851702ea0c3c9d793b1106210646ba87790a090c3e32c916706c232746d683f506d20c3a0bac8211b9636fc3fa847f0cb216fc4988ae702ea2552184c71308ce0c24443850f1492038446785390ac2195a184c8210eb24a941d493cd0c36145c1a383b7184e0c24575874f0e92366c1fa8de4876f208432c916706c2327461c8dad15d60fd41b4c7491c0d0d863fa847f15e2453c25390b6868f372c6df83438cb2) (q (ReplayFast.packedGroup 6 0x7046d68dcb29f61d2c2b98afb1b0d0706018919303524cd43fa94fb051e0db403882cb055206c43a58d9708fe344425c89290f22257409241b188fe07042b984b90a9e06c483741c19b2e35b4a8b8823121626420d9c099051d06ae16082a6835353ec0c141a78062310c09e4183880a1034661413da9a604f40c1914b1bcd060e0c1825b027a534c0d3861b079a00c4009803b035223340c7881f0e8a2054441899d10962b8c3b384370f3906a60918002830704f4a6981a70c360f3499a8031007636fc6758ddd0aa6060c2b28d9b205a39643a58463073a0e6415741839bba004c6f086ff081a048c6f2881f0e8a0c62091c807056a1a7407b930b2602142c23582690fca00cc8948123075e05ba09ed4d3034e186c1e68031002604f40018565089e060c6d98dd11c063824a80847f29ca42c20c1c61b0006113c1e685651cb21d8400981832b4a064c6d68dcb0912118c2f541838c36000c22783cd0aca1d84009869d189603dc98590b108be1bec0528d111252247442584450e96053209ec1ab0fe2096c0c194d3034e186c1e680310ec2004c1d481b308be03dc35c8693027a537440a8465133a25741ee8cff007206a423f876d20460a9436541b384b602aca6e41ab8306534c0d3861b079a4cd40188761002637446838e031c1212042b987f508fe201c0d58e0b0d2a070435c813d0366408a0e0c47f08be53941568395204506ae0098e0908fe374468387610d3a312c98081d104d209046fd4183a9a6069c1e681c104b61fc440a8997124a186c99a80310ec2004c01d818303c20e042b985950356117c09586b90d261f8469e8971186e0dd4412874513120e5c01c41e184b61fc440a899d12ba265c4928761002607842b985950356117c35c813d08fe0a1c811839d00710786143941483a71a7498082688383534c0d383cd266a00c43b08013007607040c98e071b9637f46808489103e1d142b9906f08be13420c9c61b079a4cd43fa81930d721a4c09e847f03a639546e38cfb1c0212a43a284ce83a71fd499a847f03c2076c72a90230ae600e40d9c39d072a48320c9c61b079a117ca7286ff08fe06cc72a8dc71c0212a42b98192836711fc0d981e08383186c0c1c2b50d3a03dc985930108d600cc0c1880702360ebc55641b38aa612e20d3d4d30062004c01d82bb0006113c0d38d9b1bce33ac6f0874b0dfe1fac20681b303a637920d9c807056a1a7407b94fb036658c4236838304920f8a0d3c0310076534c15d8003089e159400981a71a0e380c2408e09090a1fac23f85e7100e0704ad282e7138a37ec61f838506fd07060098c4b036642c20d3c03100760aec00194d30026069c6fe8d01091236b42f388070fd61d2c2218645083e06cc70381e3103e1bec18c41b381ee06cc98541a7a9a600ec01882bb0006113c0d395a503c61bec0e08cfb1c0212a43f581d3903e074a0f1c80705761d848dc96032b161aec2a087df0fc211d4033807303062ab438d9585084a55b40f1855506520b0c10f41e395520a0cb1686d68383179c0e041d38ece46220e0c6fb29a600c401d82bb0006069cad2844f0aca004c0e094e50366070e23f90b083831d84a0286b90d3e0d0440382bb00061d84251901903c62cf44a4832906b626a477d8659047106ce40386af0a0d069e15a869d01ee58c423689af032f270c40387e483271d14837418d8cb22bc20bbc82114bd00ee018803b0006534c009815d1022279c1ed854f0dfe11fc0bb80f70566117c25c84d882ef20444f386ff0a9e115c276403b822600ea0aecae508e1050e32c87b2807700c401d800329a6004c22785650c4617bc1ed87cd0d8211c40ed847f09da312c858403b80621d8401d80a100c6201c1ef83a50aaa1a7498580f7058a142c25a403b807600c4001801305021594a69862313ce17bc3e6901908e2113c3a586ff1cae3ff472c843b2c2500ee01880130076188c2f786bd0e6e04b40cf818f0ffe4dd45918553133e254c1328c5c825b059c14086c1026205744bf8f468077200438a92d7103611bc30e403588fe081a018c031006a00ea08ec8cd0e8a047201ac1130069025e32582e880bf0e2c0c640318062017c01a94d3161226ac8eb8097266a074c36187650f9a136c238882301c71bfc04e406f87e62db40cb818b0c1e213c071806f006621c422586b881a3181c078405f806a017c04bc807092e04b423380e11492158c29c405f8062017c01a809729a6340466f8ceb1a0e315499a81130325025e04b805f006a534ca4180d11bce37442b985e102ee050c6c6882308fa070a0bbd4d31bce37442f08573187e4cdc089803d134a4ec46c640d1812e017c01a94d3266a520c068847d007a05dc0a181a71bc236b46c385730bc2118c57d41a7a9a6069a0a1c2770c9e125c1c3842527b60ff40a187530365069e01e86ff034e322c6cd83630a9e3bec41193b11ae905de3278c871b7e372c6cb86ff0a9e435c4be895b050e56b46e7412f88fe17843fa8479099e26b409d812f0d321a5c499883f1b0a170c43c866502ed034602f803529a64cd40688113007a07040d38c8b1b36309c37f84630a9e435c98b8c8e838332740b28dad1872213449441a7834e064e403847f0dfe064c38181b190464ec46b141a798fe11fc3be40d1a66a520c6438dcb0e9a0d8c37f93b11ada) (ReplayFast.packedGroup 6 0x1f7c7374065a66a005c9008083036e2e1c53e8b5d16a2290440f86950e9226344b3964100ca1b4a037c01722da410490080d3018a01fc014856d2c8227f403789ff044e1b4c20280710e86155408e40718042021403f80f30152117c215406f802e45b4900964113fa410499a802116ca2d0403384cd15f217cc18c405f80be4a9400b808300c601bc8c9805f036e1c4c900809f2c8201c4069802b092600840418b51162202645d6409f80de3a4c02fc01700560bdc00b806300de464c900819b0752017cb2091ef13fa4cd403a8071137629f45a88b1100ce133457c93cd025e2cba038c021010a01fc0cc818f2c42089c40a8997133a249448493a70dc219343af90310a3a151422f90c707ba29a202fc0172326480401091bb139241ec02f964100e2063cb1085ed06ed01c65b28b5d16a22c445978adb142a03a455f406f80de4a9400b8f4d2402020c0db871300e259042ef80d30056124c01080830c3642dc83c809901ae588204ccce116b901c600b8f4d2402020c0db89c9144259049d7841913fa2e1c01086d300e229f45ae8a41010f1facaa7406f80c6005c01582f7010e005c90094d30042034c062808500fe15b40379621044e02ac22f84630855021e00b802b05ee005c8dd80212402272402f88492c8231e42988c1f00de01c613080e480df2d445ae8b1116ca076c5a040679d162d92031c005002e534c1af405fa23a11a43a38b56802f001400b4047808e4f5a02ec55315e100ee3b0869d013e01ca01bd48b0ec25012018c74515d5005e01880170eba12cc01d4017802e00c47b2801700e200ec00b922700621d8402e80371021017630780fd00dd00de01b80310ec2004c01d8017244e279c91386bd00622034220816702621364231854f092e26ac8eb885d041e1b0c5ea81df1e723cd402e86dc806f044c00bc031006e000c87e8031007600dc001805f0026096c0318995006e00c401d800304b6004c02f80632082043400b8b37253a265c4488ab501fa1d842aa8087057a0f745fe8cf11982077c38b4017806e00c401d80030026096c02f806320820434407806729664eec40f8745132a03f4001805f0ec2004c12d87e7183e15544418829010e0af43f78017113230c467a8d8103be0daa033c037006200ec001801304b6017c03180fd0ec226541cf8c1f05260c14194835b00ce1d1446640678fce4ca2031c19f0ffe2b9446685ff180245f202fc2b5013100de018803b00261d84031916d01fa410499a803700be56942278067132a0e7c0d681830aaa0c1459e809b065256241ad86fb1df60512033d04101fa45b43b08995073e1554182823b044a0ca4676845106da013c14186bb058a061a02fc03b0062004c031904122da00dc99a818b0ec22d3434e80f703520b3c227845f00be53fc0d681dd19320b5c03381230e96380c6838d8d1ba237ec2f992cd124649f446c8325027d048e6d48cd31b2e358c6d185f3259a248c49288d9129e4ad4219867e80cf117c0338dd11bf64ffc2f98e0280cf1d848c48efb0eca0d6c123405f88be113c3b0869d059e410436681bf00be019c701874b1b51019e033874b1a0e30fc6e885f30b6e280a033ccd31b2e30742f982650b71017e22785650d3a1d8402f8e0319f6371c61a8da91b06019c546932512f624740a6405f80be12046d98c3f0426374202fc44f0aca062c033955f00bd019e411826f0da238a202fd335046d00de87e80fd013245b40099041266a1d8480c80371c0637f470087670dfe207c3a2869512aa1c044bd82d716d500de07e809903161d8401b86b90d76298c16282b9065226541824037a2da406407e809920824cd422f850b08d611cc0198b6d0bba265415e8067167a081402f812b024600dc3a28d0702a637ea01bcdcf007230f46fc80371b15048e15784a51ba1026634e80f726022a6a031c0310076018c3b08013101a1594a6987cd0d8205744f3844f0dfe1d2c04c933509b2282c3129501205a39642778f6b073a2e5418c9537290a125204cc7cd06ae13b434a876714ae13145808bd480c700c401d85a129a649445058625025a2db40318921013226d41b382c504ea26cc90783c28133195405087630736377c2d084f0807700ec01883450d422c943ae836f065e013c34f8033209e1c4c16681b72642199c45a403b806204f401d90e7000501c60898002807700ec018813d2326004c0918de71a0e382424087f5188637442b985e100e2382c34a93b11b1a0dec42382ad1246118c2cb8db321fa4cda038d1931bce37440098e090fea4c2c37d8807051e02641b680711b660b2c9d382a91252257441887650249048e091803b027a464c0d3933500621d8400981b32b4a05940d88de519d6366c37f881f0ece10340bf4165a66a381c24481650383207c75341b1a326569499a93b1167a060c4d6895b03620a1c5c541b1ab4a4cd40c18b3d135a256c3fa81b108be1ae43498337279a0a1c879803906f6362a0d8c1832b4a4cd437f81b0836704f48738030824700c401d813d232606a498586fb01ee117c38c81a7266a066c1838123036636fc67584d5051e208c04c8d9b0e96153c14882af24fe241409c8fa30979048e07b869d0bba201c091828f12ae44fc1b6807108ba163c1dc82ca836700c401d813d232606a498586fb01ee117c0d380130366))) (q (ReplayFast.packedGroup 6 0x31b440c864300be1f6cae386390a6e3464416809f01be1f4c01d856881bf00ac40c86430fb618e429b89f723de20bc25b8a4d0291027e40c85370c86263c39587d30ad1017e41a805f04aa07dc00b825c80bf00ac40c88310a7605fc41a803f03721cbc02f801700c9017e321863d106200ac0bf88190a7600fc0dc84d71ecd00fe47683bf081500ae8f78643007e00ac10e95c30c7a1f6c48b81808057190c01f95eb013e017c36c87db0055017e32180df0fb618e4ae1805f0d12286c2138837035242cc991405f807e027c02f81c701ad037e01f80050c8657ac428817f1062071c2748167023a29e414681190f19017e32191ef0ff62964449861900be057412e409f807e125c9d8809f02da290c0028166813f4ebc1f593b1092e47bc32182771a922ac201fc017007d016e55880d6807f190c01d803f020e3c741a6805a807f00ec321803f0a42011404f863d0c721a1c12687db0b1620d412e817f1062257c7bc81f700822174089878d09d2186400281cb027e0d3c316812d02460b54231854f08fe1ac4851403f807647bc321820f27ae475c4188837000a573c3ed82512b863de43fc800f042a49b413b827b203200fc06f83bb01c2286cad28533105a177416a86b10c5a04b409184630ae610d483740df84ee037c2138b27005e044c26f403f84ee09440e586891436109c089803e842b083c9eb80d6841f00ec321853f10fa14fc0bf87db2b862a5c3c38359007642cc08984df005e4c8c593827701ad07ce47d83bf0f1907ae2b991d719d502c60588d0683d3056c44440039842000a0d6c1ad172a35040d68715172904667e3857f01b204641e541e38aca388a0bec55b081600fc12a88370f4a20b201fc17d007d077623f8de480771c4c01d4125801e073c31684c5267900ee3ac86b50d361a8401d896f024a1d640ee87130d6a31843f087d900960c4c0f0c64b0c2a1a2a0eec71312de04943ac86b518c21a7c025923d197e11da0ebc56310dd07560978cb6824b1c4c5ce8759024a1d648864125824a1eda0e9c69f0d7107461e780171aa906fe00b862c8367240c200415186fa05420d8c7991a8506b640780d6823f08c411780ff023d06ae6a080d6835347f451c41a7901e064a0cfc0190005066622f82e08327005c1a74119809a04641108162831f11fc613418b8aea251a0c3c0171a4a0f3c0028cd6830309e40bfc83106b220d208fc511023e3aca0b2c44d257217620aed13102cd054e55d84528197228c1364043802e00149c3403b802e0d2200cc761007657b44168513065a0b5c98591b90aaa11ccb0187d9003221cc87e86df002600140218817027e406424f936f266a008c99e4043a61602aa01dc0cb00861a7435087d9129203cc87e86df02a620d434e801306b21e3406e803a82a7010c3ec883080771a843ec876112ca00ec93882c5155a3eca0a2c5e11b09032e065871500861a743b0882d0c8e51a4089800501e60aec99a90fd20321f6437d86df106a10941a781ed093a1d1499e40f38e2a035a065c0430d3a02aa021c7610176010c06540238d2a008a069d3371a0d032e4168513065d010e00980cb028a010c5838c210e2a43f436f8005022606bc3b08017069e28ac091800f0325032e02182c918421c54065825704a2044c06991d70c35034e00280f28197032c3b0896514d9032e02181450176004c3b08707105a14242a14043802e02ec235836d059230849808715000a43f43b08043105e032c06980dd0a8e43943f282830c3618942c485cd109e0732069c0bb08d64bdc0a2836d06ce3084980871521fa1b7c009878d2402010432d82f3022600cc614861a81970db41b390fd0dbe004c00280cb0f1a01ac9008fef0cb603ca065c82f06da308400290fd0ec2037487282830a2a034a021c36d0592308438a90fd000a1d840218835100a4394141861b2022032a021c0bb08d60514162836708be308498087150df643f436f8013000a033c06e81af0f1a074c02082f3022600cc30d83cd02a60eac0218bd1102a265c49281cf259a4e1a0a9c181019505160f480ba82871d2c69b413f802e0014515413d8af20eca07ac2d701ea18ba098c7eb067904be60781391a5904b600b9386824b1a2441588e927aa1c4c6308d1525fe4aa402589768247005c144934f19d504762d3957c821b15e40a140fd803a579207bc4ff1dd62ffa035c7610d3a53fc17a8317054e01ac0df40f383aa032a074c75927850396384960281af001406540d383ae032e00b94748157005c00740a9802e28aa021c36f000a010c65b4091972e1f84048409f9302214204cce3704ce386a042d1e121ad01c6160869d0eee0bd49808c8313be26dc5cb83fb117653e2021caa503a6355c34e86eb0ec2350c410840d0fd603dc22f80431a3e1d2c4aa899112f6247c0a6404381ee004c23780430ebe1a740d58d1308de34b422f8d43259a248c49688d9113201c487d8c0e80e3101c09c81df042a10ccadf40439a5a51ec2fd85e11752010c69c406fa3c20272032c0cb019210ba031c3f71f19017e12892e880572c9cae14029853e4eca013c29f09b9006623795ec802f0014031805f0032005c1e080d30af5006603792a500de45b40c59041002e480404181b7170e1c4c010802b004e006401488e100ca043411389cb01520a14370845f2c72) (q (ReplayFast.packedGroup 6 0x603c807d00f6028408d80050ff600040058649182e164c1918fb9026e047414f400b8002046c05084a3006e1a043fd807900fa01ec30189491f71000608d80950136028418380ad0016000405b807500f201f403d81210252180c7dc8e331c6a0c8c19082d91f6203947df8fad07e20a8c45488d106ca10e40118acf166a01fc3eb412981360bc2090cb9705ea0e3c1ff842903d1047600b963a82370884111882d074e1182081c00508c2217a07dc00514f503ce053893b1266296c52a8659028a4c4a053c07900fa15248688adc81231184416407f923e425a027c017154501160028461182d00fe0028158805f1a5483e816c8057066c07981aa8037006c1ea802e8037441c06b857d100a00bc027804500fe171c048801b002e182c01f81b3005502463558128805700ac0028391012244949cf403f8c16006c00b802f008a1d5c402857d01da4b742249201007d01fe027801b002e00bc022802b220e1d5c40287830e8208ac35187b50066046c06b860b17da0594099404fa20e035c00b802f220e0114015804f2696006c3ab8805000a15f43058b0b02f211240d98390809f1aac06b860b067e3ea4892401b805e005c0228005003a006c1c8857d0d3a4e7a015c005005501160179209008a441c8af80d6808b040c017403f808a00fa017d107003f02ac2518005002e41d406b80fb0c16048456284af003e0db430588050afa00bc0c484eb14e20382017c60b2445007e06b80fb003e013c0178185100a1d84039832b26a24d2a027c0d7003e03ec090802f0c1620142be85d7009e112c8928a2e809f15f406b860b100a03ec090801f0b56219c0539351023900be305857d157220ac197401f80fe035c30580fb0242007c402804f005e2eec517404f8ec201fc090801f006601cc23686b8803f01fc00f804f067d0486402857d28b903ee06b88050afa1d8407d801d15fe112207dc0170c160484331807f0ec220142be8ac501f605c40bc40fb80fe182c5628191100a0014ae8804f01f615041994121900a15f4090403f8c1615f4019803f17d102460c29371006627cc0488fa882e308ec00e844882cf069c0b88167091a15f462041a7834e059a0d9c117224a046a0d4c5e103c9025e13d855f012d069e2be85d083471d3424e419583ee06ca0c8c07f158a089209bd44509bd016654586510712493c2378a3900b204dc2234181802e1b3a0bfc017274505f600b828881bb103c06e416f8e9e13ea0b6c6ff15dd05ae00b957e82d3005c9c2415d802e514a072c69b01c905660d38d0680c70954031414f802e073a0a3c7e9052104a63ab8218823b161c0f34119802e547a087c74b0e09037e3a394a481bb1d34452409f8e96227202fc695021d016e00b81ec80a7014c5a98cfa80a70f5c00b8cae808f1fac209874d132100aeb1d89a2805300ac6c18005005100ae00b871500550116322915f0afa00bc5dd8147030a01143ee89cf2385011601781290fca08142e980dd226d00fe1c881590aba16ba014c017005100ae686800519760f4c6a08d82805332ec1e98d0c801b044c0068029008e00ac1318be725461e2c35f82dd100647bc321840b04e60a3412a80e104ba4ed40298045120200fc34381052aa100fe8f7802b05ba4a8c1318047007d014e01582dd0d7e102c1318803001a09cc12a825d1ef20cdc0ca8636807f016c40c400d805200ac40191ef05ba060460d8b59007e014c0c885030019014e015802925461e2c35f826305ba47bc205825514a100fe014802b100647bc16e8181183607d4321803f0c7900a6002802b25461e2c1318be7100647bc32195eb0052148431e863904aa027c5ac89ef13aa097402f81bd029e014a04fc9db101500a6015869b0c8657ac00286bf17ce200c06f81c70c2a206404f8195109e1404014409f80561afc5f380df038e2064401809f08fa00a204fc02b17ce037c0e388190fc6005c04f40df808e035a04fc00500564a8c3c586bf04c62f9c40191ef2b86095412e89d51632027a029c05302dd017e023800500561afc5f3938f0c424ecc0224047a62200aa01fc01714c900ae8f7802b1032037c02f87fb25d22a5c0238563143a095401f404780be00ac40c864301be56b4023405f823a00ac40c80df00be036c08c95d70f1a0d540f941198c86017c9fc802b1032037c47683bf007e07c40be405f823a00ac40c91ef03ae47bc01588190c86035c644805f01be04640ae87db100e18e4ae18f83039a041412581a30a021ae20aed1ef0056206406b86431912017c06f883502fe03840828017085e4ed465941198056206406f87d90e6204620a4cb7118cd04769eb80d70c8600ac40c80df00be047460d87d3007611f47b3411d805620dc41887db2b86095408e92ef040200bc32187db0c72206406f8c6d1a3220b46e18720823b017c015883707d620c43ed95c304aa475c7c186430c7220642138a35020a073206fc6430a6e14ec502405f81be017c47d8731032a04743ed8169062d0476321811d10ea037a08ec0df07d620c441b87db2b863de43fc40df80562064636864301be0efc2ab81190fb6346208cc17f0f1a20c206fc05f0c8657ac0158819023220c429d80df0815046640c8c6d0c861f6c31c8005013f027c9d940df805620d40bf883104aa080c3c6409f82e218540b5405f8056) (ReplayFast.packedGroup 6 0x373ca5489510e4a3742017c0b500ba1fec401813f016e368c2a6847f0dea1bfc6fd904f005d02de3fd8057016a19641bc805d100a200c09f809b000a4cd43f680b704221a546d881dd040d02de05a87fb100604fc04d88050c36312c1a140b580ae01743fd8805279a200c09f809b0fda061c6f78da9016a1a54700904f0c36312c2b2844f038502d6410837908c6132a02ec05d005f1fec4028057100604fc04d8005266a201c3f687d9005e56cc05a402fa8d24f3437f802f1bba352c700847f06f20ec2017d469279a02dc69c8de506f200ba05bc55303b6373c0c68df8816b382c7018d571bce37ec34a8379042101763fd8803027e026c402805d0c36312c8278de71bf60d0c701405d8ff62014401809b00ba061c6df8dc50cb2186c0528c4b216901763fd8805000a048c00c87fb0136200c09f8057100a4f3430d8c4b014e11f402e8c91185e11fc3a68e5515d5017632c805c80db1f6c5a14057800a1fec036815919be20146758053100604fc3ec80b52c061d8437d86b908be015a05ac7fb00da00140ac8cdf100a33ac2b98803027e026c99a87d918aa02cca4180b5007212b4058869520de269c245809d08be258427986fb2c72334a05ac36319d6014c09f93350c36312c37f847f0aa6395477d406d8ff6001466f809b0fb202d4074845f00d902d63ec8344815b06c46aa40319a72355460785730061029e3fd80a1800a016a04dc8050ff60f3204ac74b0c2d024617c873c80ff1d4c35c407d8082009203dc7f5076901e638981b706de30ca038c7130ec20d143f087d9201601c441a8429136225a478c80ff065d01de0028b53025901b6002904f002e003c01d8b870072315440f874927fe41bc67981eb0ae61dfc6758a39100a005c2c290cd035e07148eb8eef0f02095408a842f28ba07fc0d280e10e26292403682d480eb1d64580904f007601d400b800f1afa01e428793c500ee03140108b2f16ba2d0456d8567098a153438990be80f31824388407780ea01dc95287590e260684ac58a170a1e06bc0708257140220c203ac0750eb21c4c3de8d7d0076283c85040758e261d6458087591afa00ec03b8071018e1edc3bd88a1209e04fc002801700e901c63bf807080ef1c4c82787d910ee507440187fb100e04fc402803b000a01d602d8123024a001c0a74071ab521eda000c001240d01a646c893703be03d44344065881e0042031c1131a3d013e4cd8566808b1d241bd8154806f203c015c005029d009e3fd80050742571c07b402380765692008c5510e960c5c985845f0df649e413f91888017334c5ff808b18a9000600b801100020f74005401187ae0002005c005148900065a98000800f196486885790fea11fc2f394468003001c0058b630002284c03b807b002228fc06e802b119100460088b5b000e002c5b1807d00ee008c44a888f123a23640138abd0582003456c89b9167d008e00380010046284a008c00700162d8c0008a130822207c3a28011132200ae44b80238f62003459f401180162d8c03e807b0002284c208874500f201dc3f487c10fd62bdc3938a7b12d601a444c9424800f002c5b180011426104403c807d00f62cb40038a3f00222d6c3a28a08800f01dc03d80dd000e24dc46140118002284c03c8077165a1044008821704be27ac3d88b3f04b2008c0f08af6804700045098079082220840058b6300ea01f43f48549128224dc4718771004e2b640388abc8023002c5b1807900fa01dc03d8895111e231c49b80dd0a9218bc51f8af70af2006c587400b8002284c208807900762cfc3d88895111e22644b3893700162cb44108023225a28fc5878011100a24f45ad400b8002284c01d8b3f0f6222544b38899082201f403d8a8b15b21d640158b5b103e1d1c005402b95b2223c46c8027157a225448e8001142601f4035869d147e46c40b74007904201e403e80070f8618ba013c72d01f5008e03c807d225a1524587801b15ed00060008023009d001e207807700f6001a011c001079e03ea000c1030001001e3a6931a8003444c00280010ca60242000c5dd002e00140228007000201f401580230c221284013803714522b8457e8161158500de03c807d1042029c079893f0fd610344c880370e9e45445114037879e2a02013c07900fa2c4c0c39151158d008e03c807d137e0e8c4ec95f113a620842a484a1127e27343a78990802301f403d874900171c9c3e08828800f000410580ad017202d403a807900f600143fd800b288a008c97493d70186009c2868fbd002e019408080111f4e00dc00384e51f76189c33a866900a62a444a583d1019500de286807900f61cac3bc8f0111fe3eec7da8675145a0d8c59c40278e6a27b2011d2e9152e095400b842e801700140058023004e00043fd800500f201f403d8fb913da0d4401b846114e500de03e807900f63ee4000802721da0a643fd89ed001623043bc82d911fe3eb421d8fbe804f000403c807d00f645540138fb9178e230438a937c804f046c005402384460242005d2e900ee01f403d8f090b3e005c7bc400180fa01dc03d8001008a002c0118f090b3e4ba49eb8a972ae2018c016812711ea0c12011d445008a0004011850d0ff643f49748063004d008e00580451c8a4f5a005c4a1008a002ca7f86028017000403b807d00f63c242cf83f925d1)))) (q (q (ReplayFast.packedGroup 6 0xc03341838006060a0c7c0032ad502ce00180b2831b000c1d040f7800603da0c3c00308290616001933682ff000c227403d800600f20a0c003028105f6001948282e3000c80c416f80063baa0b5c00315b505a60018a7c82cb000c552416180062a7a0aac0031429053e0018b64829b000c6f34147800634e20a2c0031ae904de0018cea8267000c6cb41298006347a093c00319a504860018d9a823b000c6d9411b800630d208ac003187d041e0018cc28207000c65b41018006337a07dc003194503d60018a4081e7000c70140e98006352a072c0031ac503860018c7081b3000c6c640cd8006344a065c0031ad9031e0018c66818b000c6ab40c38006306205cc003191502de0018c54816b000c5ff40ab8006303a054c003000a074401c40a783ea00aa052c57f0055026e185802a8007005c001409781b200aa048c651285901fe25f806d8c7200aa031ca430055018600b941a80bb177450140598c1622b202bcb53000a048a028c00d0055009e0298bff19865704675400f8c8e00aa001c00f0006009a025c2bb01ad000e34e8002806f305c015400190b60002016c07114721d6402c846f249e055c223402b96a600aa00ec615158a1aac016801d0c9a1d54387809705de056c04880e0806b041c14140278d3a203c013904f000a00d402d812d032602a42fa86fd26ee00dc22f807e806f265c49285f5209e00144078193259a0a2c6888169037e0c2c0be40358d7e02aa018c38d116d00be0028192804f009c00b823c804f044c002819f262a003440787e7025a05a40b5803b03262aac49383bc804700d40cf8035000e00340178005004e008c03b8807100620143fd803b0ea6056419380a90dfa00c4002885f262900d63fd802f000a200c03b8007004e04fc4028ceb19a600ec0ac94890d0900c609181690bc60cea017c3dd00460c5c22f87fb000e0034013803b100a4f34401813f00ee001499a80311eca01ac0179019027216644918927006a35fc6b18aab1b1900d6034817e8063201c40180270046001c00683170ffa22c498586fb2916201489f845f0ff61d4c01d93cd027e01dc0029335007a520c42f802f02721664494892b109600c458384c313e620dc066804b062a0b2a018c7fb0eca26444108dfb1116368a017cc27187e30740c7877c8047201c0078007007601dc00680050ff6201c4018805027e4f34a3480231c1605646ab8de70d2a1fdc491802f274e36ca017c7fb000e00ec4028de7000a056403b8803027e201c6ab83790fb21d7c8d882ac8047001c00687fb28d200140178023006200d48738c54806b001c3fd8805001a4f34401813f100e001401a90e718cd00d634a93350fda0de44c4895921ce0a1c64540318ff600646504023800e201c0028023033a0f3c01c40238ff6001c006802f100a4f34401813f000a4cd440387ed00460034a348035006e350c68f840d006100de34a9469217100d63b3800d000a33cc62a8cd31eca017c80c883a805f001c00687fb28d2200c09f803b000a4cd4183802f19e602c401c811319a6017c4b094830ee100be003800d0ff651a4401813f000a4cd44038413005e06746a1806300631d9c02f89610ee100be2098007001a1fec40293cd100604fc03b8005266a0de401380611b6237940ee877c804f044c003c7fb008600143fd88030136001c018802f132e009c40387d9006a014c01b80510e96118c0a34051800a05aa01bc051006e4eda028c6fb0dfa580c57a4037933a212c21b810e806b0f740034031800e201c0184027800e201c0138031801e1fec002904f0325009e00287fb1006026c003802f132e2494403800f00da009c22f92cd02d100be9bb80a8804f029c4038007001e01b4002880500a205f401385530add009e01b8007800a1fec99a8803100a1fb43ec813f00ae001c01a806d00620de402e802f014a207c34a80271bba15cc47b895d050d009e3fd8803027e1d9c3a2881f0aa61bfc0139188814b04fc7008de50ebe07742a986ff236212e2017c05d000e00d403687fb100604fc4028187005e36fa02ec7fb0086001c01a80a500da1fec05a8e0b103e0174013c52f004d02d60038a8b0069029603687fb100604fc34a8a8b1c15017602b803106f2001c01a806d01361fec40287ed0fb202946f2805d1c15029602b803106f2001c01a87fb100604fc04d8005266a20143f687d9014a1d245458de71946239422f80ba814b0de480785731516379a02ec8e508be03a2018c007006a01b431380570ff6026c0029335100e34b405680311516355a018c7fb100604fc34a881f100a201c69c85730fda1d1401895c7248a344a01ac00700ae1fec401813f0136001499a8807100a1f6401a8d2d1a9634e468f805d1aae02d4b018c67014a1f3c34a80651aa902d637d8684814b15443a588050ff6201c69c85730fda009c9658c0f2b8e344c41185f680bb1fec40388051a721f6420680e9068a413c22f945b1aaa07046884035879e015a017c1db1b9d001e3fd8803027e026c40287d9279a0174003911f1b7e37646cd846328de16546f289290ea6413c48e884b1bce1d2c37f814c800f01743fd8803027e026c40387ed000e34b46a58d431a3e196401a4007816a01743fd8805279a026c0178dc51b2e19643fd8803027e20143f680a5000e45d462884bf1266) (q (ReplayFast.packedGroup 6 0xffc20083350fc2005439d87650f0a43ec06a92170df6016c0c981b5037d04d602b800502fa04d209ec007000a03ec2098158826b43ec42f845500ae008c01288310eca1ccc4108005266a001c35a86fb026a03ec0a09188826b001499a898d123a001c021809d01e604742a6846309ed04862ba8042821b019409440e1825204f409040718a7e06ca02bd4ff226201c4054876110be038487e805b032606fc009813f0d2a1d9ca37810d025a006c02b410f8be64ffa070c1991e390376063808b0251034e070808b01c902c60ac854f024d028e10495e2812703cc868814c807706540364039814a06542d6401d805602dc07b80b300720074093803b02b2028c41488f3012656ac12c80d703c2008c41887650a9e122a049c039014602d420c809304b2097c0d6883503c2008a051c82100a1024e20c803b02b200ac05b8363003a002c07b80b5016620a4874889905ae085c0ec83e9020e100c3ee8834807700ec01c401d8072007401d8158803b00e4326802b016e03dc059805110423ccc477801d09161514346868904b256ac20c80d7106a1854011401d8f1e05a43b292a3106204fc01180b1003a035a02ac68d03c215140119389091500e609a8053016a034c015826500aa041c08780a3016e05a4410881f001e00e400380dd034a1d540ac819f034601b41b187df033a120c39c835305f6056c48680330126146a087c0b500a600ac05b80f70166049c005843d112a22644258829000e05641b18551021e00d437d81751c39034e029802b016e07640698821103e00e4003815906c60374093800b0aa2049601a8e4923a2387206ec00f034a06c2069c0d3016a001c0ac80a38166014c2a980a31389034e01580b7016a014c13280b301ee20a444c898d123a231c0ec8055020e049c005821b01a6049416b80dd026b001c01f40d380a602cc03180d302be069c25f886c81a7014c01580f702a62a84069412580a600ac07b80b30016049c4c6891d0249034e00380d2824b076401580f7016a02cc43684bf098a18a401c8095007e1d444a1873e80ab02d401580b701ee02cc41188f1105223bc44c882307ca014c13280b3000e012c0ac81272b560d8c68e83e9087900ae05a800d020e001c4118159024a049c09a88d90372014c0a181bd030e01540ec802b032a500202ac00702b2049409380b5001a041c411813511b201520dcc00702b2208c09a88d9037201420c3c15f014a054a092c12521ce00340838823030e02cc003882911c6056405a88f100a609940de800f0382253c01580a502a64e4a0e0c15f005506f60068107016a06e60ef8054824b00340838823030e02cc41488e303b2015602a8124836f189c32b41b38c4e1382015c63b005506c631e802a835718fc01541a78c8200aa0d2c4d70055068e0fe802a834318cc015419f83fe00aa0cec58b00550666324802a832b1914015416d8c8600aa0afc585005504d62088770823f20ac08f40f188224d8a05fc8230935003600690e7017e500400690e700a6001c0ac80f10aa602d405f9335001a439c029800702b201ac25680b3138903c687e800c817f12ac006409584ca0252006c00d003f004c09f400d8ec2049c003815900d612b405480b3003e4cd4080800d00a651bc01580f116aa02fc25f82d7032a02d40b8821281e301ac0548127000e056400f8761266a0034029896312f605b2006c00702b201ac0548767095a003442f802b00be25840b88770803f001c0ac806b01521d8400f8f59026e076c02940b3800e05643a58127003202ca051c0530bba50042f380f1026d012e09a80a3060e02cc08384091046012c4c8815f125600ac18582e5026e054c08081991a21012e025933482bf0c1c0598159020e102441180530aa652241738137100a068a09ac30701460b1c37d880302b2041c204882300a6012c99a81a28147028c0ac80a90ece04fc183818f0166041c204882308464cd44d388d921aa0492051c307031e02a40598159020e10244118053026a4cd44d380a311b2258437b813e826b154c0af91890f361f0409a897a8337581c09f41818aa2049a0afc6fb09625222092c0170205033e11a80d6806b001c6588005016a002c1328a4b006a15ac77a40798fd6002c710407582720e4c096404f83b208b2022c3cf0301001e3898007002e0112003c03b000e013c9d8853906e606744188835085221ba027c0170336013a003c075000d013e038804f085201e43d6883680f319f402780790eb6036c067942102be0bfc0fc4079809e00eca4f404f809e1e042138836809f013c33e94a9021628d2027cd41009e01e408582d280f302a403c855900764a9409f800510de28d496a8ef11062001c3d3802b098a06fa027c03b00f215649528005020a21bc51a92d5009e20c49d8813f000e3bc43d3812480f359040028d4100f1067600288a100f3565c0b440459142011482780a8808b01e400280450e92054600180b6808b067403c92a5027e1a5438c8005030601d40119335008a040c05b818f02a1011603a8003254a04fc002933500461a54022419d800a067203cc71900f10676030810683374a943ac87132842271a030c3cf0199000e0018060804f000c01340ad800602b2005c0030015064600181d48293000c0a440b1800602c2097c003025d034e00180d280cf) (ReplayFast.packedGroup 6 0xae4108051006200340038005005602dc0ac800b00a604d41b18124806715440f1402b903e02a4410805100620034003800500f9004e0188051000a001c0ac80650152207c0be93b10206033c065400d80b201ac00680e5000a060c08387eb000e02a440f802b0052263442580d90aa2004c05e813e8057001408387eb000e036440f8051098a1dc44b08b55003d0036054802b0066005c006802f800e00ba006c005001a015c20687eb00b2207c9d2898d12ce0f3c0948039098a02045aa8765254604fa01cc00500a2016c11681d900c500ce01580a90256006c02b8005001a10343f5881f00b2001c4c8893f12a601cc62180390066048a01cc01b022a03cc02e8039098a024a019c057000a00342068059103e1fac4c88073188624fc0038033007a13142bc90d10112083408d403d9322247c09580a5032a16c422f817f00fe13da019c005001a103402c881f0fd626444a98073188604ac02d85510e3a05dc026402b802e015c002800d081a1fac02c80a9103e00ac02889911256008c0038073014200f49d4803300ee3d6c9d283cf018a051c0a1815f26c900ce02b80050066003201ec81f00ae01440508005001a10343f589911256225c01e8075008900f602b8005001a01dc7ad83cf0156051c995815f007900ae3b0802a80e700140df402ba76202a402c882d00560014006840d0fd6207c4c6896700e61d94040c05f003d01ce0118830805700ac094406b80d601b60028107002e018202cc007030101360528195282d00f60ec81a680670f3c0c84027800a0402012c02700ca009460680d6804f001c013811f0065009e00b8033000600cc0138393008a006c021874d007a0e4c07b804d1042048408c8aea809b0e4c3a6805b0036010c09c87eb02be070403681d9097e01340df809b0152207c4d3896116aa066a026c08b1ede289a013c033079e1e3c0268821103e003c01380a8809b00cc00d8023007a03a40558265018e0d8c3a6835d099100f63c787eb0036475c0d780510eca1064410804d00561934063803d06c6122c26480d70a8a0964155404d879e059464480d68067001400d802da66a007200dd107005a006c07680d68037441c01686531cd2035c3058179003608945f8401b800a00b4883901d1cd2001c32980d702f2117c0ca882100360132016d107005a00cc06b860b26fd01360df81930a9e056c0b8856500f2007493f80450116000a019d107005a035c3059125269500b68838017006600b4026801b22be0054032928f01aa0092026c033028a005c026815700b211b403992010d3a028a039c017006601340ab802d022e051488380a901221a840398081010502460a280170066013402c846d02ae024404080a3936e4d2a048d1070152051400b8033009a055c016811701060e349a54083903e016423691070afa2fac4f9808302d605540d584c5012203d43b08cec812304343f580c0809b045cab992a1251e4c1c06d80fd02c611d418b817b0fc202ec29e402d8066045c00b89c916761d7c23782bb01a230841b88317251e01cc016804d1af60242019c0171f52045c0a9847500e64d2c0a9846f002e3ea40a2847508da045c03980a3251e06ec01982952bba0b42051c7dd002e468c2be80c904a60624051801b2509054e0a2910700b2035a0a2c0170afa20ac32985a90b4a051462381d30fc21f64350869b02a63ea42a08aaf02cd054e00b8cad20160cfa0a2c5a52445047e1c981928227200c09f404b816e0f94089804a81f70404059940128cd03360c1805702f9032e05484c5020215d40a08169266a1dc404488d912c207645aa813f0046025408390d50026063a04ac057002a009408482dd147a1a1c08f407180e24a8a032c753002900ae002933502820f3c00e402780d200140a08095016a05640938053026a0994013890f016e002c01a83631c3638740324027800a014c006802b266a065400d8137004e196449c894f0cf502560a0800500d2025403ec90f0fd6005c0c9805b008a0f3c001826500fa03741b18e19153a387204ac7eb00d205040028171012a208c0c9805b002206fa04ac06b028201a404a81b700461a7441580c301ca032c06c802902ea1544965814502be20c40d3873502a502563f58069028200140b881950036208403580c301ca036401481450cb20252034c18700d203ec1e7801700d6033207dc1871056001434e81410c96008c22d890f02da047408a818510f603ea0b6c0050c964cd40b6882100461afc418813f0eca038c0014187800a192c99a8141003901a6002864b266a050400e80050282192c0b6812d037e15d4022813900d2248c2319580830300140ad4175834223ac41a415b83261d2c0df4153862e0cb4194836d05d504d609a80528283195400281bf000a001c0a0874b032505060028153028206640ad810f88c6043a0adc6530259054e327805a828320ac00a8005030504d60c08158821b3a640b440d5819209c40f79286806f015c00281508063005402b87530049005601b8057000e005487d803c802b015c42f80250062005425f8455000a001c58387650e664cd4410819300de054203ec0c7018a04340744031802a12fc02b885f00f9005602b800502fa04d402b84550242208497f885f000a4cd400b80250e32001c4c68991109624fc31781d90062))) (q (q (ReplayFast.packedGroup 5 0x1400483e50306208c02c87eb0262425c4bd893f0022027c3cf86fb0dfe1d9409f88030d361bbc37888b9160e02a4990801f002a1314868906d05be02e200fc01b1172004e052803a8023001400483e50306002c41180730fd6003400d802f04d6048a006c00500120f940c180591046002c3379335005e00340938035020203ec0a0810f08c615c403f9278801b0024002933500b20f940c1800b0cde00bc003817f001a02a40df812d1046269c46c89ad124e263448e810f0be6118c5508233055e2a3c93c84fd1a2241bc11f80e7027612fc260866d0ae225140d3885b03b20bb4046400d800a06fc0029335001600bc00483e50306208c008400b800e00140c9800d0016028400281bf1eca02a4009801e802b1a6c3b083e50306208c4c6891d0d72117c2a780de80270144262800500120f940c1882300b21d9c5aa8967264a263405a87c301dd0036005800500b600140a880130152014400482df00b20014992808712ce106400690eb037d004e028800907ca00140c680a900b202dc093818f098a28240ef80b50282035c0048005104609dc11a933500a900363b28767022620ca005c0a1000e01a4ad64009800a0024028805b005e00a4004805100da0164002800d006203dc005898d118e264444b803500e6000c022808b0055002e036800900a200c400680050fd6002c05a40098066001400480b500da0014093800d002500260198009000a0112004c06d00ca02a40068031002a035401b84130c9e1fac01c8025005201640118041027e200c16e82630e164a8c34d8071084e1d9401e8095147a2a9c084827907ee041407f8009162a17743f282b7045215c40a5812b01120124099404180da4ec403280a9006e104c3f58039001a009401480590ece1a544c689ad12ce017c070402380da00c40068041019e008a020c06d00ca0764018864f006e1fac01c8029000e20c441a8765084e00f404a878d0a760eb406b403d8042027201cc033001a01b40128059000e00140a7813d023a05640a681150fd615e403280310c9e4ec405480c501120de40ec900f027e200c04a4033802e00ca01ac0050039002e337820b000e00143f580b702b2002c09a836304ca00d404c4033800a00341058007006602dc0ac800b06c600e4058803d14964744723403d800e001470d807902160c540b9856880730014105801c80670014006816f0052016400387eb079e04a406380dd018a0d8c0238d1d123e0b5c01984bf098a010405440338a9e218a015c363283e03c2014c821103e02a401481992b5900a6006881f0152243c015800d0186034c00380d901ca208402880330051) (ReplayFast.packedGroup 4 0xa74874869d010a01bc075808f0a520002011c0030fd60e4c0668823132224ac4d389370016062c873811880430ce44b9812b1236031a00fc00b0eaa208cb0b813f0fd6248406387f90eca038a006c019001600341e780ac801b0144001801b104600641c980cd0fd625544bd800b001a04fc87e875f0d360f3c07480c70aa60212006c393019a1fac41189a712c2002c0a0824f0d2a01ec87e80c7029202e400680be8037018400cc019001311f40044019800a040c20d80cd266a208c00189a7017e23640ec90d505ae00640058a8924e609640884019800e012c005401582720112001c007000600fc08f800380b2006400a874d0005005600280b28027001408c40118016001c028864d0c1e475c4108c890d121d940108067232a053a006c1d90381002e005802f00e61544006801b0cde001400483e50306208c02c80070aca00440b481370bce00540528013097e22e400f894f0e3a1c9413280b500c6029c057845f24f2394c2de844d1c5e11d47c181fb032d007e2a8801b0cde24644aa89751cae394c22f84990c46025c0e48e0e80270034005800500120f940c1802f00e6006c0088137002600562f3855101f2517c32c857915d21efc0548725097e1d4c4a886ed126645cc09f4011801619bc0038565005e01cc2a8800d0036)) (q (ReplayFast.packedGroup 3 0x1601380050fd2000400e4007800200140168005025a00040029335001602a440f8003000e15cc2ba8051001e0024022812302ba013c0e040098002001400a40078002001400a8005266a000c054881f000205c423c80d7000e00440094007800a048c00280030152207c00081710351000600b800107ca0022000c019000e0d2c00c8393025a00643f58393019a000c00d8823134e2584005800d000200841e7801f018d008687e800a803f093c0cd400180321fac1c980cd0006208c41488d5131a231c4d388d912aa25ec00584e70282082c0548755079e058400f82d7110a4ad40ec8243083a008401180c706c6) (ReplayFast.packedGroup 1 0x2d4c0009251001500060218001000a1fac1c980070e32000c0058017079e011409780ad1042108449386e52b01)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43402 : (runProg 6 (evenMask 217) (s43402,get4 s43402 0) p43402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h64 h82 h84 h94 h96 h100 h111 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3048 121),Z7484,(R u1 Z4 1)⟩,⟨Z646,Z4092,Z646,Z646⟩,⟨(R (R Z1498 u94 94) u125 125),Z4952,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u36 Z2260 36),Z5848,(R u36 Z2260 36),(R u36 Z2260 36)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3430,Z7714,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z807 u96 96),Z4327,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1776,Z5268,Z1776,Z1776⟩,⟨Z2491,(R Z6800 u82 82),Z2491,Z2491⟩⟩,⟨⟨(R u71 Z365 71),Z3649,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1073,Z4594,Z1073,Z1073⟩,⟨Z1953,Z5410,Z1953,Z1953⟩,⟨(R u36 Z2674 36),Z6965,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z520,Z3830,Z520,Z520⟩,⟨(R u121 Z1268 121),Z4784,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z5567,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2860 127),Z7231,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u62 (R u57 Z3130 57) 62),(R Z7546 u82 82),(R u65 Z24 65)⟩,⟨Z683,Z4212,Z683,Z683⟩,⟨(R Z1579 u63 63),Z5017,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2292 u100 100),Z6081,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨Z293,Z3472,Z7792,Z293⟩,⟨(R (R Z886 u20 20) u50 50),Z4362,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u36 Z1826 36),Z5308,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6857,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3696,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,Z4636,Z1105,Z1105⟩,⟨Z1977,Z5464,Z1977,Z1977⟩,⟨Z2740,Z7018,Z2740,Z2740⟩⟩,⟨⟨Z551,Z3864,Z551,Z551⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z4806,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2171,Z5729,Z2171,Z2171⟩,⟨(R Z2903 u64 64),Z7281,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z7606,(R u1 Z41 1)⟩,⟨(R u7 Z716 7),Z4248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5193,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6449,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3524,Z7838,(R u7 Z316 7)⟩,⟨Z969,Z4516,Z969,Z969⟩,⟨Z1874,Z5337,Z1874,Z1874⟩,⟨Z2620,(R Z6887 u82 82),Z2620,Z2620⟩⟩,⟨⟨Z464,Z3741,Z464,Z464⟩,⟨(R u7 Z1146 7),Z4668,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5485,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2771 u125 125),Z7074,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z579,Z3984,Z579,Z579⟩,⟨Z1387,Z4864,Z1387,Z1387⟩,⟨Z2212,Z5764,Z2212,Z2212⟩,⟨(R u57 Z2935 57),Z7352,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,Z7654,(R u71 (R u65 Z125 65) 71)⟩,⟨Z771,Z4284,Z771,Z771⟩,⟨Z1717,Z5215,Z1717,Z1717⟩,⟨Z2408,Z6725,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z333 71),Z3595,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1038,Z4559,Z1038,Z1038⟩,⟨Z1921,Z5382,Z1921,Z1921⟩,⟨Z2651,Z6917,Z2651,Z2651⟩⟩,⟨⟨Z486,Z3801,Z486,Z486⟩,⟨(R u32 Z1196 32),Z4722,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2072,Z5539,Z2072,Z2072⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7156,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z611,Z4035,Z611,Z611⟩,⟨(R u32 (R u28 Z1413 28) 32),Z4898,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u36 Z2244 36),Z5809,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z2962 121),Z7430,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3058 121),(R Z7506 u82 82),(R u1 Z12 1)⟩,⟨Z651,Z4107,Z651,Z651⟩,⟨(R u62 Z1509 62),Z4961,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2271,Z5866,Z2271,Z2271⟩⟩,⟨⟨Z263,Z3446,(R Z7720 u111 111),Z263⟩,⟨Z811,Z4334,Z811,Z811⟩,⟨Z1805,Z5282,Z1805,Z1805⟩,⟨(R (R Z2501 u111 111) u128 128),Z6814,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z3656,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,Z4610,Z1077,Z1077⟩,⟨Z1961,Z5421,Z1961,Z1961⟩,⟨(R u114 Z2694 114),Z6976,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,⟨(R u121 Z1276 121),Z4790,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5581,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z2868 127),Z7247,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R Z7554 u82 82) u111 111),(R u65 Z29 65)⟩,⟨Z693,Z4223,Z693,Z693⟩,⟨(R u127 Z1595 127),Z5031,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2310,Z6151,Z2310,Z2310⟩⟩,⟨⟨Z297,Z3491,Z7818,Z297⟩,⟨Z917,Z4384,Z917,Z917⟩,⟨(R u36 Z1831 36),Z5317,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2550 121),Z6865,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z436,Z3712,Z436,Z436⟩,⟨(R (R Z1124 u82 82) u94 94),Z4640,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1987 7),Z5469,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2745,Z7025,Z2745,Z2745⟩⟩,⟨⟨(R u28 Z556 28),Z3874,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1341,Z4811,Z1341,Z1341⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨Z2910,Z7298,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z7618,(R u65 Z63 65)⟩,⟨(R u7 Z723 7),Z4258,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,Z5199,Z1680,Z1680⟩,⟨(R u126 Z2384 126),Z6515,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3533,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1015 84),Z4528,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1894,Z5365,Z1894,Z1894⟩,⟨Z2635,Z6892,Z2635,Z2635⟩⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,⟨(R u71 Z1161 71),Z4699,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,Z5491,Z2033,Z2033⟩,⟨(R u62 Z2781 62),(R Z7079 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z587,Z3992,Z587,Z587⟩,⟨(R Z1391 u92 92),Z4871,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2223,Z5780,Z2223,Z2223⟩,⟨(R u57 Z2939 57),Z7377,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3388,Z7669,(R u36 Z159 36)⟩,⟨(R u32 Z777 32),Z4296,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1743,Z5224,Z1743,Z1743⟩,⟨(R Z2425 u63 63),Z6749,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z3610,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1047,Z4571,Z1047,Z1047⟩,⟨Z1925,Z5387,Z1925,Z1925⟩,⟨Z2657,Z6926,Z2657,Z2657⟩⟩,⟨⟨Z490,Z3808,Z490,Z490⟩,⟨Z1212,Z4735,Z1212,Z1212⟩,⟨(R Z2079 u100 100),Z5547,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2831,Z7162,Z2831,Z2831⟩⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,⟨Z1461,Z4922,Z1461,Z1461⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7456,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u28 Z3080 28),(R Z7516 u82 82),(R u1 Z16 1)⟩,⟨Z657,Z4114,Z657,Z657⟩,⟨(R u62 (R u32 Z1516 32) 62),Z4969,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2278,Z6015,Z2278,Z2278⟩⟩,⟨⟨Z270,Z3452,Z7776,Z270⟩,⟨(R u1 Z830 1),Z4343,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u100 100),Z5290,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2506 u128 128),Z6823,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z4616,Z1082,Z1082⟩,⟨Z1966,Z5428,Z1966,Z1966⟩,⟨(R u114 Z2703 114),Z6986,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z540,Z3841,Z540,Z540⟩,⟨Z1282,Z4795,Z1282,Z1282⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨Z2881,Z7263,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7569,(R u65 Z33 65)⟩,⟨(R Z702 u94 94),Z4235,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5037,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2326,Z6265,Z2326,Z2326⟩⟩,⟨⟨(R u7 Z305 7),Z3501,Z7823,(R u7 Z305 7)⟩,⟨(R Z942 u20 20),Z4403,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1835 36),Z5322,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u114 Z2598 114),(R Z6871 u111 111),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z452,Z3718,Z452,Z452⟩,⟨Z1129,Z4655,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5474,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z7056,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z562 28),Z3878,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1350 28),Z4824,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2187 u122 122),Z5748,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2917,(R Z7314 u82 82),Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,Z7622,(R u65 Z70 65)⟩,⟨(R u71 Z739 71),Z4272,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5204,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),Z6611,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3547,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4540,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1900,Z5370,Z1900,Z1900⟩,⟨Z2640,Z6896,Z2640,Z2640⟩⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,⟨(R u71 Z1169 71),Z4704,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z5501,Z2044,Z2044⟩,⟨(R u126 Z2800 126),Z7111,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z595 u92 92),Z4010,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1397 28),Z4879,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2236 u111 111),Z5786,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2943 57),(R Z7385 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3415,(R Z7675 u111 111),(R u84 Z184 84)⟩,⟨Z788,Z4300,Z788,Z788⟩,⟨Z1756,Z5233,Z1756,Z1756⟩,⟨Z2459,Z6759,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z341 7),Z3616,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,Z4578,Z1054,Z1054⟩,⟨Z1934,Z5394,Z1934,Z1934⟩,⟨Z2661,Z6938,Z2661,Z2661⟩⟩,⟨⟨Z499,Z3822,Z499,Z499⟩,⟨Z1224,Z4749,Z1224,Z1224⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨(R Z2849 u63 63),Z7197,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z629,Z4056,Z629,Z629⟩,⟨Z1471,Z4937,Z1471,Z1471⟩,⟨Z2252,Z5828,Z2252,Z2252⟩,⟨(R u57 Z3021 57),Z7470,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7533 u82 82),(R u65 Z20 65)⟩,⟨(R Z677 u46 46),Z4196,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1553,Z4977,Z1553,Z1553⟩,⟨Z2287,Z6043,Z2287,Z2287⟩⟩,⟨⟨Z289,Z3458,(R Z7784 u111 111),Z289⟩,⟨(R u65 Z856 65),Z4356,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z5303,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2522 57),Z6833,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3672,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1089,Z4631,Z1089,Z1089⟩,⟨Z1973,Z5459,Z1973,Z1973⟩,⟨Z2719,Z7003,Z2719,Z2719⟩⟩,⟨⟨Z545,Z3860,Z545,Z545⟩,⟨(R u28 Z1299 28),Z4802,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2161 u46 46),Z5722,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2897,Z7276,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7598,(R u1 Z37 1)⟩,⟨(R u7 Z707 7),Z4243,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1620 32),Z5049,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6307,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3517,(R Z7830 u111 111),(R u7 Z310 7)⟩,⟨(R u84 Z948 84),Z4412,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1839 36),Z5330,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R u114 (R Z2611 u82 82) 114) u122 122),Z6879,(R (R u114 (R Z2611 u82 82) 114) u122 122),(R (R u114 (R Z2611 u82 82) 114) u122 122)⟩⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,⟨(R u7 Z1139 7),Z4663,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z5479,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),Z7063,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z573,Z3955,Z573,Z573⟩,⟨Z1381,Z4857,Z1381,Z1381⟩,⟨Z2196,Z5756,Z2196,Z2196⟩,⟨(R Z2926 u128 128),Z7337,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,Z7637,(R u7 (R u1 Z99 1) 7)⟩,⟨Z758,Z4278,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5211,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z6675,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z329 71),Z3589,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1025,Z4547,Z1025,Z1025⟩,⟨Z1909,Z5377,Z1909,Z1909⟩,⟨Z2645,Z6900,Z2645,Z2645⟩⟩,⟨⟨Z482,Z3786,Z482,Z482⟩,⟨(R u71 Z1175 71),Z4714,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,Z5532,Z2059,Z2059⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7139,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,⟨(R u28 Z1404 28),Z4886,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2240 u111 111),Z5794,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2955 121),(R Z7405 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3424,Z7683,(R u7 (R u1 Z205 1) 7)⟩,⟨Z799,Z4306,Z799,Z799⟩,⟨Z1765,Z5263,Z1765,Z1765⟩,⟨(R (R Z2477 u46 46) u64 64),Z6773,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3642,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1062,Z4584,Z1062,Z1062⟩,⟨(R Z1948 u46 46),Z5400,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2665,(R Z6950 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z515,Z3826,Z515,Z515⟩,⟨(R u57 Z1239 57),Z4775,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5561,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2853 127),Z7221,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z637,Z4068,Z637,Z637⟩,⟨Z1487,Z4947,Z1487,Z1487⟩,⟨(R u36 Z2256 36),Z5833,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u57 Z3034 57),(R Z7476 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u121 Z3055 121) 127),(R Z7495 u82 82),(R u1 Z5 1)⟩,⟨Z647,Z4096,Z647,Z647⟩,⟨(R Z1499 u125 125),Z4956,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2261,Z5850,Z2261,Z2261⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3441,Z7717,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z808 u96 96),Z4328,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1777,Z5270,Z1777,Z1777⟩,⟨Z2493,(R Z6802 u82 82),Z2493,Z2493⟩⟩,⟨⟨(R u71 Z366 71),Z3651,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1074,Z4596,Z1074,Z1074⟩,⟨Z1954,Z5412,Z1954,Z1954⟩,⟨(R u36 Z2683 36),Z6971,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z522,Z3831,Z522,Z522⟩,⟨(R u121 Z1270 121),Z4785,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z5570,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2862 127),Z7232,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 (R u57 Z3131 57) 62),(R Z7548 u82 82),(R u65 Z25 65)⟩,⟨Z687,Z4215,Z687,Z687⟩,⟨Z1591,Z5019,Z1591,Z1591⟩,⟨(R Z2293 u100 100),Z6083,(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩,⟨⟨Z294,Z3475,Z7798,Z294⟩,⟨(R (R Z887 u20 20) u50 50),Z4363,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1827 36),Z5310,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2544 121),Z6858,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3707,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1112,Z4637,Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z5465,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2741,Z7022,Z2741,Z2741⟩⟩,⟨⟨(R u28 Z552 28),Z3866,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4808,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2173,Z5730,Z2173,Z2173⟩,⟨(R Z2904 u64 64),Z7282,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,Z7608,(R u1 Z42 1)⟩,⟨(R u7 Z719 7),Z4254,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5194,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),Z6469,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3527,Z7842,(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),Z4523,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1877,Z5338,Z1877,Z1877⟩,⟨Z2623,Z6888,Z2623,Z2623⟩⟩,⟨⟨Z467,Z3750,Z467,Z467⟩,⟨(R u7 Z1148 7),Z4695,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u111 111),Z5486,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2772,Z7076,Z2772,Z2772⟩⟩,⟨⟨Z581,Z3986,Z581,Z581⟩,⟨(R Z1388 u92 92),Z4866,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2213,Z5765,Z2213,Z2213⟩,⟨(R u57 Z2936 57),Z7364,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,Z7658,(R u71 (R u65 Z126 65) 71)⟩,⟨Z773,Z4286,Z773,Z773⟩,⟨(R u36 Z1723 36),Z5218,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2412,Z6726,Z2412,Z2412⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨Z1041,Z4560,Z1041,Z1041⟩,⟨Z1922,Z5383,Z1922,Z1922⟩,⟨Z2652,Z6920,Z2652,Z2652⟩⟩,⟨⟨Z487,Z3803,Z487,Z487⟩,⟨(R u32 Z1197 32),Z4723,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2076,Z5540,Z2076,Z2076⟩,⟨(R u126 Z2818 126),Z7158,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z615,Z4036,Z615,Z615⟩,⟨(R u28 (R Z1418 u20 20) 28),Z4899,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2245,Z5811,Z2245,Z2245⟩,⟨(R u121 Z2963 121),Z7438,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3059 121),(R Z7508 u82 82),(R u1 Z13 1)⟩,⟨Z652,Z4108,Z652,Z652⟩,⟨(R u62 Z1510 62),Z4962,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2272,Z5869,Z2272,Z2272⟩⟩,⟨⟨Z267,Z3447,Z7722,Z267⟩,⟨(R u1 Z814 1),Z4338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),Z5283,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6818,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z3658,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1079,Z4612,Z1079,Z1079⟩,⟨Z1962,Z5423,Z1962,Z1962⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6978,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z529,Z3837,Z529,Z529⟩,⟨(R u121 Z1277 121),Z4791,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5582,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2869 127),Z7258,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3207 126),(R Z7555 u82 82),(R u65 Z30 65)⟩,⟨Z696,Z4224,Z696,Z696⟩,⟨(R u127 Z1597 127),Z5032,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2316 u46 46),Z6155,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z298,Z3495,Z7819,Z298⟩,⟨(R Z938 u20 20),Z4390,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1832 36),Z5318,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u121 Z2551 121),Z6867,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨(R Z1126 u94 94),Z4642,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z5470,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2748,Z7027,Z2748,Z2748⟩⟩,⟨⟨(R u28 Z558 28),Z3875,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1346 28),Z4818,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2183 u122 122),Z5744,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2911,Z7299,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,Z7619,(R u65 Z65 65)⟩,⟨(R u7 Z725 7),Z4260,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),Z6577,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3534,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z4535,(R (R u84 (R Z1017 u82 82) 84) u92 92),(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩,⟨Z1895,Z5366,Z1895,Z1895⟩,⟨Z2637,Z6893,Z2637,Z2637⟩⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,⟨(R u71 Z1163 71),Z4700,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R u62 Z2786 62),(R Z7089 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z590,Z3996,Z590,Z590⟩,⟨(R Z1392 u92 92),Z4873,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2224,Z5781,Z2224,Z2224⟩,⟨(R u57 Z2940 57),Z7381,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3390,Z7671,(R Z162 u20 20)⟩,⟨(R u32 Z778 32),Z4297,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u114 Z1744 114),Z5225,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2426 u63 63),Z6752,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z3611,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1048,Z4572,Z1048,Z1048⟩,⟨Z1928,Z5388,Z1928,Z1928⟩,⟨Z2658,Z6928,Z2658,Z2658⟩⟩,⟨⟨Z491,Z3809,Z491,Z491⟩,⟨(R u84 Z1215 84),Z4736,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2080,Z5548,Z2080,Z2080⟩,⟨Z2832,Z7163,Z2832,Z2832⟩⟩,⟨⟨Z623,Z4043,Z623,Z623⟩,⟨Z1464,Z4923,Z1464,Z1464⟩,⟨Z2249,Z5819,Z2249,Z2249⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7462,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u28 Z3091 28),(R Z7518 u82 82),(R u1 Z17 1)⟩,⟨Z663,Z4115,Z663,Z663⟩,⟨(R u62 Z1518 62),Z4971,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2280,Z6029,Z2280,Z2280⟩⟩,⟨⟨Z286,Z3454,Z7778,Z286⟩,⟨(R u65 Z849 65),Z4350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5294,Z1817,Z1817⟩,⟨Z2507,Z6824,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z3668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1083,Z4623,Z1083,Z1083⟩,⟨Z1968,Z5429,Z1968,Z1968⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6988,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨Z541,Z3854,Z541,Z541⟩,⟨Z1288,Z4796,Z1288,Z1288⟩,⟨Z2151,Z5710,Z2151,Z2151⟩,⟨Z2884,Z7266,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7572,(R u65 Z34 65)⟩,⟨(R Z703 u94 94),Z4236,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5039,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2328,Z6269,Z2328,Z2328⟩⟩,⟨⟨(R u7 Z306 7),Z3503,Z7825,(R u7 Z306 7)⟩,⟨Z943,Z4407,Z943,Z943⟩,⟨(R u36 Z1836 36),Z5323,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6873,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z453,Z3719,Z453,Z453⟩,⟨(R u7 Z1132 7),Z4656,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5476,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z7059,Z2758,Z2758⟩⟩,⟨⟨(R u28 Z563 28),Z3879,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1358,Z4850,Z1358,Z1358⟩,⟨(R Z2188 u122 122),Z5750,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2920,Z7326,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3353,Z7623,(R Z87 u82 82)⟩,⟨(R u71 Z742 71),Z4274,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5205,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),Z6633,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3566,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4542,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1902,Z5371,Z1902,Z1902⟩,⟨Z2642,Z6897,Z2642,Z2642⟩⟩,⟨⟨Z479,Z3762,Z479,Z479⟩,⟨(R u71 Z1171 71),Z4710,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2047 36),Z5503,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7112,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4011,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1398 28),Z4880,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2237 u111 111),Z5791,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2945 57),Z7386,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3417,Z7676,(R Z189 u100 100)⟩,⟨Z791,Z4302,Z791,Z791⟩,⟨(R u114 Z1757 114),Z5258,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2461,Z6760,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z342 7),Z3619,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1056,Z4580,Z1056,Z1056⟩,⟨Z1936,Z5395,Z1936,Z1936⟩,⟨Z2662,Z6940,Z2662,Z2662⟩⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,⟨(R u84 Z1227 84),Z4768,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2086 57),Z5556,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2850 u63 63),Z7198,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z631,Z4058,Z631,Z631⟩,⟨Z1472,Z4938,Z1472,Z1472⟩,⟨(R u36 Z2253 36),Z5829,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u57 Z3022 57),Z7472,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3121 u92 92) u122 122),(R Z7535 u82 82),(R u65 Z21 65)⟩,⟨(R Z678 u46 46),Z4199,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 Z1554 32),Z5009,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2289 u100 100),Z6057,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨Z290,Z3469,Z7785,Z290⟩,⟨(R Z859 u82 82),Z4358,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u36 Z1823 36),Z5304,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6835,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3674,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1098,Z4632,Z1098,Z1098⟩,⟨Z1974,Z5460,Z1974,Z1974⟩,⟨Z2722,Z7007,Z2722,Z2722⟩⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨(R u28 Z1300 28),Z4803,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2162 u46 46),Z5723,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2899 u64 64),Z7278,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z7599,(R u1 Z38 1)⟩,⟨(R u7 Z710 7),Z4244,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5051,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6333,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3519,Z7832,(R u7 Z312 7)⟩,⟨(R u84 Z950 84),Z4414,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1843 36),Z5333,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R u114 (R Z2612 u82 82) 114) u122 122),Z6884,(R (R u114 (R Z2612 u82 82) 114) u122 122),(R (R u114 (R Z2612 u82 82) 114) u122 122)⟩⟩,⟨⟨Z460,Z3737,Z460,Z460⟩,⟨(R u7 Z1141 7),Z4664,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5481,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2767 u125 125),Z7064,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z574,Z3966,Z574,Z574⟩,⟨Z1384,Z4859,Z1384,Z1384⟩,⟨Z2204,Z5757,Z2204,Z2204⟩,⟨(R Z2928 u128 128),Z7338,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,Z7639,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z768 32),Z4279,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1704 65),Z5212,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2403,Z6695,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z330 71),Z3591,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1027,Z4548,Z1027,Z1027⟩,⟨Z1914,Z5378,Z1914,Z1914⟩,⟨Z2646,Z6909,Z2646,Z2646⟩⟩,⟨⟨Z483,Z3787,Z483,Z483⟩,⟨Z1182,Z4715,Z1182,Z1182⟩,⟨Z2064,Z5533,Z2064,Z2064⟩,⟨(R u126 Z2812 126),Z7146,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z602,Z4020,Z602,Z602⟩,⟨(R u32 (R u28 Z1406 28) 32),Z4887,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2241 u111 111),Z5799,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2956 121),Z7417,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3425,Z7699,(R u7 (R u1 Z206 1) 7)⟩,⟨Z802,Z4307,Z802,Z802⟩,⟨(R u36 Z1768 36),Z5264,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6787,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3644,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,Z4590,Z1067,Z1067⟩,⟨(R Z1949 u46 46),Z5401,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2666,(R Z6953 u82 82),Z2666,Z2666⟩⟩,⟨⟨Z517,Z3827,Z517,Z517⟩,⟨(R u57 Z1242 57),Z4780,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z5562,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z2856 127),Z7223,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z638,Z4080,Z638,Z638⟩,⟨(R (R Z1495 u94 94) u125 125),Z4948,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u36 Z2257 36),Z5835,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7478,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u121 Z3056 121) 127),(R Z7503 u82 82),(R u1 Z6 1)⟩,⟨Z649,Z4103,Z649,Z649⟩,⟨(R u62 (R u32 Z1504 32) 62),Z4958,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u36 Z2262 36),Z5863,(R u36 Z2262 36),(R u36 Z2262 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3443,Z7718,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z809 u96 96),Z4330,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1782,Z5274,Z1782,Z1782⟩,⟨Z2495,Z6809,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z367 71),Z3653,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1075,Z4603,Z1075,Z1075⟩,⟨Z1955,Z5413,Z1955,Z1955⟩,⟨(R (R Z2688 u20 20) u50 50),Z6973,(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨Z523,Z3832,Z523,Z523⟩,⟨(R u121 Z1271 121),Z4788,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z5578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z2865 127),Z7242,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u62 Z3181 62),(R Z7552 u82 82),(R u65 Z26 65)⟩,⟨Z689,Z4216,Z689,Z689⟩,⟨(R u127 Z1592 127),Z5026,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2294 u100 100),Z6087,(R Z2294 u100 100),(R Z2294 u100 100)⟩⟩,⟨⟨Z295,Z3488,Z7803,Z295⟩,⟨(R (R Z888 u20 20) u50 50),Z4364,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u36 Z1828 36),Z5313,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3708,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1118,Z4638,Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2743,Z7023,Z2743,Z2743⟩⟩,⟨⟨(R u28 Z554 28),Z3868,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z4809,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2175,Z5734,Z2175,Z2175⟩,⟨Z2907,Z7283,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3323,Z7612,(R u1 Z43 1)⟩,⟨(R u7 Z720 7),Z4255,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),Z5197,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2380 126),Z6471,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3528,Z7844,(R u71 Z318 71)⟩,⟨(R u84 Z1003 84),Z4524,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1879,Z5363,Z1879,Z1879⟩,⟨Z2632,Z6889,Z2632,Z2632⟩⟩,⟨⟨Z469,Z3752,Z469,Z469⟩,⟨(R u7 Z1149 7),Z4696,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5489,Z2030,Z2030⟩,⟨(R u62 Z2774 62),Z7077,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z583,Z3988,Z583,Z583⟩,⟨(R Z1389 u92 92),Z4868,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2217,Z5766,Z2217,Z2217⟩,⟨(R u57 Z2937 57),Z7366,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,Z7661,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u32 Z774 32),Z4288,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1727 36),Z5219,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2414,Z6727,Z2414,Z2414⟩⟩,⟨⟨(R u7 Z335 7),Z3608,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1044,Z4562,Z1044,Z1044⟩,⟨Z1923,Z5385,Z1923,Z1923⟩,⟨Z2655,Z6923,Z2655,Z2655⟩⟩,⟨⟨Z488,Z3805,Z488,Z488⟩,⟨(R Z1205 u20 20),Z4724,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u100 100),Z5542,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2825,Z7159,Z2825,Z2825⟩⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,⟨Z1447,Z4901,Z1447,Z1447⟩,⟨Z2246,Z5812,Z2246,Z2246⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7443,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3060 121),(R Z7510 u82 82),(R u1 Z14 1)⟩,⟨Z653,Z4110,Z653,Z653⟩,⟨(R u62 (R u32 Z1513 32) 62),Z4963,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2274,Z5999,Z2274,Z2274⟩⟩,⟨⟨Z268,Z3449,Z7723,Z268⟩,⟨(R u1 Z817 1),Z4340,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),Z5287,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6820,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨Z386,Z3663,Z386,Z386⟩,⟨Z1080,Z4614,Z1080,Z1080⟩,⟨Z1963,Z5424,Z1963,Z1963⟩,⟨(R u84 Z2699 84),Z6980,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z535,Z3839,Z535,Z535⟩,⟨(R u121 Z1279 121),Z4792,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5584,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2874,Z7259,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7557 u82 82),(R u65 Z31 65)⟩,⟨(R Z699 u94 94),Z4227,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1598 127),Z5033,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2318 u46 46),Z6209,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u7 Z302 7),Z3498,Z7821,(R u7 Z302 7)⟩,⟨(R Z940 u20 20),Z4392,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1833 36),Z5319,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u114 Z2587 114),Z6869,(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨Z441,Z3715,Z441,Z441⟩,⟨(R (R Z1127 u82 82) u94 94),Z4643,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),Z5471,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2749,Z7047,Z2749,Z2749⟩⟩,⟨⟨(R u28 Z560 28),Z3876,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1347 28),Z4822,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2185 u122 122),Z5745,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2914,Z7301,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R Z7620 u111 111),(R u65 Z66 65)⟩,⟨(R u71 Z733 71),Z4270,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5201,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),Z6579,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3545,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z4536,(R (R u84 (R Z1018 u82 82) 84) u92 92),(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩,⟨Z1897,Z5368,Z1897,Z1897⟩,⟨Z2638,Z6894,Z2638,Z2638⟩⟩,⟨⟨Z476,Z3758,Z476,Z476⟩,⟨(R u71 Z1165 71),Z4702,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2041 36),Z5499,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 Z2787 62),Z7101,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z593 u92 92),Z4007,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1393,Z4874,Z1393,Z1393⟩,⟨Z2225,Z5783,Z2225,Z2225⟩,⟨(R u57 Z2941 57),Z7383,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3412,Z7673,(R u84 Z179 84)⟩,⟨Z780,Z4298,Z780,Z780⟩,⟨(R u114 Z1746 114),Z5231,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2427 u63 63),Z6755,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z3613,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1049,Z4575,Z1049,Z1049⟩,⟨Z1930,Z5390,Z1930,Z1930⟩,⟨Z2659,Z6934,Z2659,Z2659⟩⟩,⟨⟨Z492,Z3818,Z492,Z492⟩,⟨(R u84 Z1220 84),Z4746,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2081 u100 100),Z5549,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2838,Z7182,Z2838,Z2838⟩⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,⟨Z1469,Z4927,Z1469,Z1469⟩,⟨(R u36 Z2250 36),Z5820,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3018,Z7464,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3092 u64 64),(R Z7520 u82 82),(R u1 Z18 1)⟩,⟨(R Z675 u46 46),Z4116,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1519 62),Z4975,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2281,Z6031,Z2281,Z2281⟩⟩,⟨⟨Z287,Z3455,Z7782,Z287⟩,⟨(R u65 Z851 65),Z4351,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1819 36),Z5295,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2518 57),(R Z6826 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3670,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1086,Z4624,Z1086,Z1086⟩,⟨Z1971,Z5456,Z1971,Z1971⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6990,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z543,Z3858,Z543,Z543⟩,⟨(R u28 Z1290 28),Z4797,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2157 u46 46),Z5714,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2885,Z7267,Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z35,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7582,Z35⟩,⟨(R Z704 u94 94),Z4240,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 Z1614 32),Z5040,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2330,Z6271,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z308 7),Z3505,(R Z7827 u111 111),(R u7 Z308 7)⟩,⟨(R u84 Z945 84),Z4408,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1837 36),Z5324,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R u114 (R Z2608 u82 82) 114) u122 122),Z6874,(R (R u114 (R Z2608 u82 82) 114) u122 122),(R (R u114 (R Z2608 u82 82) 114) u122 122)⟩⟩,⟨⟨Z456,Z3722,Z456,Z456⟩,⟨(R u7 Z1135 7),Z4659,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5477,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z7060,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z565 28),Z3881,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1378,Z4852,Z1378,Z1378⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨Z2923,Z7332,Z2923,Z2923⟩⟩⟩,⟨⟨⟨Z88,Z3355,Z7634,Z88⟩,⟨(R u71 Z745 71),Z4275,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),Z6639,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3570,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z4543,(R (R u84 (R Z1022 u82 82) 84) u92 92),(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩,⟨Z1903,Z5373,Z1903,Z1903⟩,⟨Z2643,(R Z6898 u111 111),Z2643,Z2643⟩⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,⟨(R u71 Z1172 71),Z4711,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z5504,Z2054,Z2054⟩,⟨(R u126 Z2806 126),Z7122,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z597 u92 92),Z4014,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z4881,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2238 u111 111),Z5792,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2946 57),Z7387,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨Z194,Z3418,Z7677,Z194⟩,⟨Z795,Z4303,Z795,Z795⟩,⟨(R u114 Z1758 114),Z5259,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2463,Z6762,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z343 7),Z3620,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1058,Z4582,Z1058,Z1058⟩,⟨Z1937,Z5398,Z1937,Z1937⟩,⟨Z2663,Z6941,Z2663,Z2663⟩⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,⟨(R Z1232 u96 96),Z4769,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2089 57),Z5557,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2851 u63 63),Z7200,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z632,Z4060,Z632,Z632⟩,⟨Z1484,Z4942,Z1484,Z1484⟩,⟨Z2254,Z5830,Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z7474,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7537 u82 82),(R u65 Z22 65)⟩,⟨Z679,Z4200,Z679,Z679⟩,⟨(R u32 Z1555 32),Z5010,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2290 u100 100),Z6059,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨Z291,Z3470,Z7786,Z291⟩,⟨Z881,Z4360,Z881,Z881⟩,⟨(R u36 Z1824 36),Z5305,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6850,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3675,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1100,Z4634,Z1100,Z1100⟩,⟨Z1975,Z5461,Z1975,Z1975⟩,⟨Z2729,Z7010,Z2729,Z2729⟩⟩,⟨⟨Z547,Z3862,Z547,Z547⟩,⟨(R u28 Z1302 28),Z4804,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2164,Z5727,Z2164,Z2164⟩,⟨(R Z2900 u64 64),Z7279,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z7601,(R u1 Z39 1)⟩,⟨(R u7 Z713 7),Z4246,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5052,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6335,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3521,Z7833,(R u7 Z314 7)⟩,⟨(R u84 Z952 84),Z4415,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1844 36),Z5335,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩⟩,⟨⟨Z461,Z3738,Z461,Z461⟩,⟨(R u7 Z1143 7),Z4666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z5483,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2769 u125 125),Z7070,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z576,Z3976,Z576,Z576⟩,⟨Z1385,Z4861,Z1385,Z1385⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,⟨(R Z2930 u128 128),(R Z7340 u111 111),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,Z7641,(R u7 (R u1 Z101 1) 7)⟩,⟨Z769,Z4280,Z769,Z769⟩,⟨Z1706,Z5213,Z1706,Z1706⟩,⟨Z2405,Z6713,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z331 71),Z3593,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1030,Z4555,Z1030,Z1030⟩,⟨Z1919,Z5379,Z1919,Z1919⟩,⟨Z2647,Z6911,Z2647,Z2647⟩⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,⟨(R u32 Z1184 32),Z4716,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2070,Z5535,Z2070,Z2070⟩,⟨(R u126 Z2813 126),Z7152,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z605,Z4022,Z605,Z605⟩,⟨(R u32 (R u28 Z1407 28) 32),Z4895,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨(R u121 Z2957 121),Z7423,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3427,Z7706,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z805 u96 96),Z4308,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1771 36),Z5265,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2479 u64 64),Z6788,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z3645,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,Z4591,Z1070,Z1070⟩,⟨(R Z1950 u46 46),Z5408,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2671,(R Z6955 u82 82),Z2671,Z2671⟩⟩,⟨⟨Z518,Z3828,Z518,Z518⟩,⟨(R u57 Z1248 57),Z4781,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),Z5563,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2858,Z7227,Z2858,Z2858⟩⟩,⟨⟨Z641,Z4084,Z641,Z641⟩,⟨(R (R Z1496 u94 94) u125 125),Z4949,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2258,Z5845,Z2258,Z2258⟩,⟨(R u121 Z3046 121),Z7479,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R u121 Z3057 121) 127),(R Z7505 u82 82),(R u1 Z7 1)⟩,⟨Z650,Z4104,Z650,Z650⟩,⟨(R u62 Z1507 62),Z4959,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2269,Z5864,Z2269,Z2269⟩⟩,⟨⟨Z247,Z3445,Z7719,Z247⟩,⟨(R Z810 u96 96),Z4332,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1791,Z5275,Z1791,Z1791⟩,⟨Z2498,Z6812,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z368 71),Z3654,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z4607,Z1076,Z1076⟩,⟨Z1957,Z5415,Z1957,Z1957⟩,⟨(R u114 Z2693 114),Z6975,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,⟨(R u121 Z1274 121),Z4789,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z5579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2866 127),Z7246,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z3192 62),(R Z7553 u82 82),(R u65 Z28 65)⟩,⟨Z691,Z4220,Z691,Z691⟩,⟨(R u127 Z1594 127),Z5027,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2295,Z6095,Z2295,Z2295⟩⟩,⟨⟨Z296,Z3489,Z7808,Z296⟩,⟨(R (R Z890 u20 20) u50 50),Z4380,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u36 Z1830 36),Z5316,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u121 Z2548 121),Z6864,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3710,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4639,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1986 7),Z5468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2744,(R Z7024 u111 111),Z2744,Z2744⟩⟩,⟨⟨Z555,Z3873,Z555,Z555⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z4810,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2177,Z5735,Z2177,Z2177⟩,⟨Z2908,Z7295,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,Z7614,(R u65 Z62 65)⟩,⟨(R u7 Z722 7),Z4256,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5198,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z6513,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1006 84),Z4527,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1893,Z5364,Z1893,Z1893⟩,⟨Z2634,Z6890,Z2634,Z2634⟩⟩,⟨⟨Z470,Z3754,Z470,Z470⟩,⟨(R u71 Z1158 71),Z4698,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,Z5490,Z2032,Z2032⟩,⟨(R u62 Z2780 62),Z7078,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z585,Z3990,Z585,Z585⟩,⟨(R Z1390 u92 92),Z4869,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2219,Z5772,Z2219,Z2219⟩,⟨(R u57 Z2938 57),Z7371,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨Z141,Z3386,Z7667,Z141⟩,⟨Z776,Z4294,Z776,Z776⟩,⟨Z1730,Z5220,Z1730,Z1730⟩,⟨Z2423,Z6742,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z336 7),Z3609,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1046,Z4564,Z1046,Z1046⟩,⟨Z1924,Z5386,Z1924,Z1924⟩,⟨Z2656,Z6924,Z2656,Z2656⟩⟩,⟨⟨Z489,Z3806,Z489,Z489⟩,⟨(R u84 Z1209 84),Z4734,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2078 u100 100),Z5544,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2826,(R Z7160 u111 111),Z2826,Z2826⟩⟩,⟨⟨Z620,Z4040,Z620,Z620⟩,⟨Z1455,Z4921,Z1455,Z1455⟩,⟨(R u36 Z2247 36),Z5814,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7455,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3071,(R Z7513 u82 82),(R u1 Z15 1)⟩,⟨Z654,Z4112,Z654,Z654⟩,⟨(R u62 (R u32 Z1515 32) 62),Z4964,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2275,Z6009,Z2275,Z2275⟩⟩,⟨⟨Z269,Z3451,Z7770,Z269⟩,⟨(R u1 Z823 1),Z4342,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),Z5289,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6822,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z387,Z3665,Z387,Z387⟩,⟨Z1081,Z4615,Z1081,Z1081⟩,⟨Z1965,Z5427,Z1965,Z1965⟩,⟨(R u84 Z2701 84),Z6983,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z538,Z3840,Z538,Z538⟩,⟨(R u121 Z1280 121),Z4794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2131,Z5708,Z2131,Z2131⟩,⟨Z2878,Z7261,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3255 127),(R Z7562 u82 82),(R u65 Z32 65)⟩,⟨(R Z701 u94 94),Z4228,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1600 u96 96),Z5034,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2320 u46 46),Z6213,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u7 Z304 7),Z3500,Z7822,(R u7 Z304 7)⟩,⟨(R Z941 u20 20),Z4396,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z1834 36),Z5320,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u114 Z2589 114),Z6870,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z450,Z3716,Z450,Z450⟩,⟨(R (R Z1128 u82 82) u94 94),Z4644,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1993 7),Z5473,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2755,Z7053,Z2755,Z2755⟩⟩,⟨⟨Z561,Z3877,Z561,Z561⟩,⟨(R u28 Z1349 28),Z4823,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2186 u122 122),Z5747,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2916,Z7303,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,Z7621,(R u65 Z68 65)⟩,⟨(R u71 Z736 71),Z4271,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5203,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2390 126),Z6603,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3546,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 (R Z1019 u82 82) 84),Z4539,(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨Z1899,Z5369,Z1899,Z1899⟩,⟨Z2639,Z6895,Z2639,Z2639⟩⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,⟨(R u71 Z1167 71),Z4703,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2042 36),Z5500,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 Z2792 62),Z7106,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z594,Z4008,Z594,Z594⟩,⟨(R u32 (R u28 Z1395 28) 32),Z4878,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2235,Z5784,Z2235,Z2235⟩,⟨(R u57 Z2942 57),Z7384,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3413,Z7674,(R u84 Z181 84)⟩,⟨Z785,Z4299,Z785,Z785⟩,⟨(R u114 Z1755 114),Z5232,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2454,Z6758,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z340 7),Z3615,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,Z4576,Z1053,Z1053⟩,⟨Z1931,Z5393,Z1931,Z1931⟩,⟨Z2660,Z6937,Z2660,Z2660⟩⟩,⟨⟨Z493,Z3821,Z493,Z493⟩,⟨(R u84 Z1221 84),Z4747,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2082 u100 100),Z5551,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2848,Z7196,Z2848,Z2848⟩⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,⟨Z1470,Z4935,Z1470,Z1470⟩,⟨(R u36 Z2251 36),Z5821,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u57 Z3020 57),Z7468,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z7521 u82 82),(R u65 Z19 65)⟩,⟨(R Z676 u46 46),Z4192,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1520 62),Z4976,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2284,Z6041,Z2284,Z2284⟩⟩,⟨⟨Z288,Z3456,Z7783,Z288⟩,⟨(R u65 Z854 65),Z4354,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1821 36),Z5296,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u57 Z2521 57),Z6828,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3671,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,Z4630,Z1088,Z1088⟩,⟨Z1972,Z5457,Z1972,Z1972⟩,⟨(R u84 Z2710 84),Z6991,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z544,Z3859,Z544,Z544⟩,⟨(R u28 Z1291 28),Z4799,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2159 u46 46),Z5715,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2888,Z7272,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7587,(R u1 Z36 1)⟩,⟨Z705,Z4242,Z705,Z705⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5048,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2339,Z6305,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z309 7),Z3506,Z7828,(R u7 Z309 7)⟩,⟨(R u84 Z947 84),Z4410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1838 36),Z5325,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R u114 (R Z2610 u82 82) 114) u122 122),Z6876,(R (R u114 (R Z2610 u82 82) 114) u122 122),(R (R u114 (R Z2610 u82 82) 114) u122 122)⟩⟩,⟨⟨Z458,Z3733,Z458,Z458⟩,⟨(R u7 Z1137 7),Z4660,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5478,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z7062,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z566 28),Z3911,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1379,Z4856,Z1379,Z1379⟩,⟨Z2194,Z5754,Z2194,Z2194⟩,⟨(R Z2925 u128 128),Z7336,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3357,Z7636,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z748 71),Z4276,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5208,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2396,Z6673,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z328 71),Z3585,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z4544,Z1023,Z1023⟩,⟨Z1905,Z5375,Z1905,Z1905⟩,⟨Z2644,Z6899,Z2644,Z2644⟩⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,⟨(R u71 Z1174 71),Z4712,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5506,Z2058,Z2058⟩,⟨(R u126 Z2807 126),Z7123,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4018,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z4885,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2239,Z5793,Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z7393,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3422,Z7678,(R u7 (R u1 Z195 1) 7)⟩,⟨Z797,Z4304,Z797,Z797⟩,⟨(R Z1760 u100 100),Z5261,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6767,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3627,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1060,Z4583,Z1060,Z1060⟩,⟨(R Z1945 u46 46),Z5399,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2664,Z6942,Z2664,Z2664⟩⟩,⟨⟨Z514,Z3825,Z514,Z514⟩,⟨Z1235,Z4774,Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z5559,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2852,(R Z7209 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z635,Z4064,Z635,Z635⟩,⟨Z1485,Z4945,Z1485,Z1485⟩,⟨Z2255,Z5832,Z2255,Z2255⟩,⟨(R u57 Z3033 57),Z7475,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R u57 Z3129 57) 62),(R Z7540 u82 82),(R u65 Z23 65)⟩,⟨Z680,Z4211,Z680,Z680⟩,⟨(R u32 Z1559 32),Z5016,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2291,Z6077,Z2291,Z2291⟩⟩,⟨⟨Z292,Z3471,Z7787,Z292⟩,⟨(R Z885 u20 20),Z4361,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1825 36),Z5307,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6852,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3677,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1102,Z4635,Z1102,Z1102⟩,⟨Z1976,Z5462,Z1976,Z1976⟩,⟨Z2735,Z7016,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z549 28),Z3863,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1313,Z4805,Z1313,Z1313⟩,⟨Z2166,Z5728,Z2166,Z2166⟩,⟨(R Z2902 u64 64),(R Z7280 u111 111),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z7603,(R u1 Z40 1)⟩,⟨(R u7 Z714 7),Z4247,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5054,Z1659,Z1659⟩,⟨(R Z2346 u125 125),(R Z6387 u82 82),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3522,Z7835,(R u7 Z315 7)⟩,⟨Z958,Z4416,Z958,Z958⟩,⟨Z1871,Z5336,Z1871,Z1871⟩,⟨Z2619,Z6886,Z2619,Z2619⟩⟩,⟨⟨Z462,Z3739,Z462,Z462⟩,⟨(R u7 Z1145 7),Z4667,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2770 u125 125),Z7073,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z577,Z3983,Z577,Z577⟩,⟨Z1386,Z4863,Z1386,Z1386⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨(R u57 Z2933 57),Z7347,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,Z7642,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u32 Z770 32),Z4282,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z5214,Z1712,Z1712⟩,⟨Z2406,Z6723,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z332 71),Z3594,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z4556,Z1032,Z1032⟩,⟨Z1920,Z5380,Z1920,Z1920⟩,⟨Z2649,Z6912,Z2649,Z2649⟩⟩,⟨⟨Z485,Z3800,Z485,Z485⟩,⟨(R u32 Z1191 32),Z4721,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2071,Z5538,Z2071,Z2071⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7154,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z609,Z4024,Z609,Z609⟩,⟨(R u28 Z1410 28),Z4896,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2243,Z5808,Z2243,Z2243⟩,⟨(R u121 Z2961 121),Z7428,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3428,Z7712,(R u71 (R u65 Z221 65) 71)⟩,⟨Z806,Z4316,Z806,Z806⟩,⟨(R u36 Z1773 36),Z5266,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6789,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3647,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1072,Z4592,Z1072,Z1072⟩,⟨Z1951,Z5409,Z1951,Z1951⟩,⟨(R u36 Z2672 36),(R Z6957 u82 82),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z519,Z3829,Z519,Z519⟩,⟨(R u121 Z1265 121),Z4782,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),Z5564,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z2859 127),Z7229,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),Z4950,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u36 Z2259 36),Z5847,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 Z3047 121),(R Z7480 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43402 ok43402)
