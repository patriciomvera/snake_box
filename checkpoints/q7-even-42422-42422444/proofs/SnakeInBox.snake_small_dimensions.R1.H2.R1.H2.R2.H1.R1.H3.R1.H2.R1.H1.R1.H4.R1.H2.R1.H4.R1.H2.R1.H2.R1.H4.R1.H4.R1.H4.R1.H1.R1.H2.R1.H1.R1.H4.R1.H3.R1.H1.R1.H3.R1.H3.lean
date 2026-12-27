import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s39539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080989262411497483) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 8412679160297501147176) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 123158993305676) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856716849) (lf 5903633724897170210836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 119856968712216) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833321) (lf 8043744281021662281772) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043033) (lf 8634085144969901506636) (lf 136903762043033) (lf 136903762043033)) (node (lf 210014640652382) (lf 8560289131788860375062) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88520954929301) (lf 8633850931400998748188) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911309487) (lf 8486457135990288580660) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517712) (lf 8634085152666482901082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 7969876238833885413418) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 8486511165991677591580) (lf 14966595743) (lf 14966595743)) (node (lf 12249052440094493458500) (lf 8634040096878999814198) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66527500754985) (lf 7969786148149640167432) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 8560289168072744091736) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 7822176175558769311768) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 8634112146776456478760) (lf 129205167038635) (lf 129205167038635)) (node (lf 117112082825364) (lf 125358687682646) (lf 117112082825364) (lf 117112082825364)) (node (lf 974965) (lf 7674638249566820237332) (lf 974965) (lf 974965))) (node (node (lf 7674638256168252833928) (lf 8265096191712208519192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (node (lf 12765570287955624935450) (lf 8486466160781729382484) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 8781695098869074690074) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 7822239228152575868956) (lf 1269787) (lf 1269787)) (node (lf 1859781) (lf 9150566944242804670516) (lf 1859781) (lf 1859781)) (node (lf 6913040483) (lf 9150612004428334268512) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 8191246178216592326704) (lf 3408193) (lf 3408193))) (node (node (lf 88521223381137) (lf 9150359772062875484200) (lf 88521223381137) (lf 88521223381137)) (node (lf 6376005711) (lf 8855464076158700388406) (lf 6376005711) (lf 6376005711)) (node (lf 132506789388457) (lf 5534689831825006821388) (lf 132506789388457) (lf 132506789388457)) (lf 3244399))) (node (node (node (lf 1155085) (lf 8633850929201975492632) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 100067101294636) (lf 96768634470540) (lf 96768634470540)) (node (lf 122610110881943) (lf 126459138850916) (lf 122610110881943) (lf 122610110881943)) (node (lf 958549) (lf 8191075027137100775446) (lf 958549) (lf 958549))) (node (node (lf 116558702772373) (lf 8855419023669752184856) (lf 116558702772373) (lf 116558702772373)) (node (lf 8120623157) (lf 8412535051706494795828) (lf 8120623157) (lf 8120623157)) (node (lf 6510321741) (lf 8634103163766457532500) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 8191237162221244547104) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 117658213859356) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 15638241507) (lf 9150666053121420951658) (lf 15638241507) (lf 15638241507)) (node (lf 3293515) (lf 8191291221909447508030) (lf 3293515) (lf 3293515))) (node (node (lf 12081004712) (lf 8486322021404397453352) (lf 12081004712) (lf 12081004712)) (node (lf 16040714439) (lf 8412634134196832010298) (lf 16040714439) (lf 16040714439)) (node (lf 13355938164155175485482) (lf 6493929530858903093260) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408249))) (node (node (node (lf 385055) (lf 7822239225953552613400) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 131952938975276) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 9150539935839179931724) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 7453367393773962166294) (lf 16577781943) (lf 16577781943))) (node (node (lf 117659959230615) (lf 6641584557038233780252) (lf 117659959230615) (lf 117659959230615)) (node (lf 1414164371814629418) (lf 128654940913716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162911) (lf 8486511197877514797142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162407) (lf 8781650066171335786528) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 7896161312436369653788) (lf 86321998758028) (lf 86321998758028)) (node (lf 120410416455883) (lf 8265060179407863906358) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 7453115184498247565320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 8191264204709729747014) (lf 3277145) (lf 3277145))) (node (node (lf 100067236446375) (lf 7822338313941447966760) (lf 100067236446375) (lf 100067236446375)) (node (lf 1008921229322190992) (lf 8634058113476532584506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192090855) (lf 8191102043237306908684) (lf 132507192090855) (lf 132507192090855)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 85772107743256) (lf 286731) (lf 286731)) (node (lf 11879653513) (lf 8265123222106065813544) (lf 11879653513) (lf 11879653513)) (node (lf 51132995510293) (lf 131955086458956) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657386792661942320) (lf 7010483405318030360596) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 128653061865496) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328744) (lf 8634040091381441675308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867454570708) (lf 8634103159368411021388) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2040049) (lf 7305631313796454940698) (lf 2040049) (lf 2040049))) (node (node (lf 119307817394327) (lf 7527082315773431414812) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015844192414) (lf 8043744285419708792884) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944727638820388896) (lf 8634103167064992415834) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522869) (lf 8560262121186212380714) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082885) (lf 8412697182392592056374) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 7969849198544423469064) (lf 66528037642281) (lf 66528037642281)) (lf 3359079))) (node (node (node (lf 9740061028098481635332) (lf 8486258962213521129496) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944579064430763) (lf 9150666016837537234984) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 52232775720983) (lf 136353804124246) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 8781541973183208931348) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 8855392002071987912728) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 8855464070661142249516) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 8265123246295321624660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7231916398394055458848) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 8412535038512355262492) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728715) (lf 8855446060660679245876) (lf 1728715) (lf 1728715)) (node (lf 15504023779) (lf 8855491120846208843872) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 8781587024572645507120) (lf 3178821) (lf 3178821))) (node (node (lf 8264866511433774596240) (lf 7896017203845363302440) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449731147) (lf 9150639002936354357302) (lf 7449731147) (lf 7449731147)) (node (lf 9150666052579048063144) (lf 6272559594774731063308) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473))) (node (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 4228259887) (lf 4228259887)) (node (lf 118211661586583) (lf 128658296356966) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 6494019608349008805910) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 8634085116382599184408) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120623145) (lf 102266661453876) (lf 8120623145) (lf 8120623145)) (node (lf 6241755165) (lf 8855473099850629562452) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 7969885240535582031904) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511622) (lf 116560447045686) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 855777395541000234) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 8560289153779092930622) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 7822257249148155150376) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 8265096210403906191418) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857656139946) (lf 7674521151578461880332) (lf 130857656139946) (lf 130857656139946)) (lf 3506553))) (node (node (node (lf 1302673) (lf 8412535036313332006936) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8265060173910305767468) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 8486466156383682871372) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147481) (lf 7453376400973216923670) (lf 8121147481) (lf 8121147481))) (node (node (lf 1677910037) (lf 7895963154052764991516) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 7896125296833490157620) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 8486529212276024311894) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309863) (lf 7969849215037097885734) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 8486457122796149047324) (lf 2214846487) (lf 2214846487)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266394310) (lf 7010438362724686807048) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 8191327255104513048646) (lf 3473755) (lf 3473755))) (node (node (lf 1384489) (lf 8633995053186144632872) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 7305703363693911605260) (lf 132507192058031) (lf 132507192058031)) (lf 3506559)))) (node (node (node (node (lf 4630585349) (lf 8486204919017992585240) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8412724196293774934056) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 123159530176596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194321) (lf 8191075026037589147668) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879456909) (lf 8043699234030272217112) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 8412697176895033917484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1117015867454570648) (lf 8855473095452583051340) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162371) (lf 7969786158045244817434) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 8264952078723155656732) (lf 119307280490633) (lf 119307280490633)) (node (lf 516145) (lf 8634040095779488186420) (lf 516145) (lf 516145)) (node (lf 15101321425) (lf 8855473103149164445786) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 7969849220534656024624) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 8634112140179386712092) (lf 1318945) (lf 1318945)) (node (lf 936861435992506508) (lf 9150566945342316298294) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282196226605860044840) (lf 7674728314962298044424) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342697))) (node (node (node (lf 10201727113) (lf 6641602569237720039448) (lf 10201727113) (lf 10201727113)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 128657491050586) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 8412679151501408124952) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 9150620983040286703660) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 8855419056655101018196) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293453) (lf 8191147090228696973344) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 7822257242551085383708) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 8855464075059188760628) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 8855473108646722584676) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 8560289146082511536176) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837687255184) (lf 9150395800859894513704) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027448523) (lf 117660227125306) (lf 14027448523) (lf 14027448523)) (node (lf 1117024664621449384) (lf 7305577262904345001996) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 9150422824656682041388) (lf 7449468971) (lf 7449468971)) (node (lf 135804116066455) (lf 136355146301546) (lf 135804116066455) (lf 135804116066455)) (node (lf 974935) (lf 7305703369191469744150) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279848181766) (lf 8634103130781108699160) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120606761) (lf 9150422829054728552500) (lf 8120606761) (lf 8120606761)) (node (lf 6510338135) (lf 9150666041026793046100) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 8560199065293870940192) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875768844) (lf 7822338307344378200092) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127008023109831) (lf 125356540198966) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 1071953476190060592) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 7969930296323065118788) (lf 3375445) (lf 3375445))) (node (node (lf 88859811084653856798556166) (lf 117659019165736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716473473078771728) (lf 8855392020763685584954) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 8781343810401557757964) (lf 62129856929895) (lf 62129856929895)) (lf 3375485))) (node (node (node (lf 1695903) (lf 9150404799263056248856) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 7896161321232462676012) (lf 3288703017) (lf 3288703017)) (node (lf 66526426865689) (lf 8265123241897275113548) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130777) (lf 8781541974282720559126) (lf 16712130777) (lf 16712130777))) (node (node (lf 1677910025) (lf 8855193845887406506012) (lf 1677910025) (lf 1677910025)) (node (lf 12550750362) (lf 8486421107193269551156) (lf 12550750362) (lf 12550750362)) (node (lf 1004422578034032798) (lf 8634112172065223917654) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309867) (lf 8781650069469870669862) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8265105201110486532124) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173398221003) (lf 8486457137089800208438) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9076870068535266164902) (lf 7010483398720960593928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 8191327257303536304202) (lf 3318163) (lf 3318163))) (node (node (lf 2751782921) (lf 8265096200508301541416) (lf 2751782921) (lf 2751782921)) (node (lf 5839151123) (lf 8855464078357723643962) (lf 5839151123) (lf 5839151123)) (node (lf 1080995317913796782) (lf 8781505939988143390732) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 819754091852234759)))) (node (node (node (node (lf 73735) (lf 6641584554839210524696) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8486529186987256873000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 131955623329876) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145137) (lf 8781415872393642328084) (lf 16175145137) (lf 16175145137))) (node (node (lf 14026940553) (lf 8633995044390051610648) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 51133398212635) (lf 9150666036628746534988) (lf 51133398212635) (lf 51133398212635)) (node (lf 3482023) (lf 7674737332057157451802) (lf 3482023) (lf 3482023))) (node (node (lf 972865490711134356) (lf 8855247889082935050268) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 175926021586976) (lf 8412697181293080428596) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101272225) (lf 9150666044325327929434) (lf 15101272225) (lf 15101272225)) (node (lf 3506491) (lf 7969876242132420296752) (lf 3506491) (lf 3506491))) (node (node (lf 6509830169) (lf 9150638988642703196188) (lf 6509830169) (lf 6509830169)) (node (lf 114362968211596) (lf 8855446061760190873654) (lf 114362968211596) (lf 114362968211596)) (node (lf 136905372803303) (lf 8560262102494514708488) (lf 136905372803303) (lf 136905372803303)) (lf 3457387))) (node (node (node (lf 106507) (lf 7822194189957278826520) (lf 106507) (lf 106507)) (node (lf 164929965760524) (lf 8412526040109193527340) (lf 164929965760524) (lf 164929965760524)) (node (lf 119311441748167) (lf 126458870415456) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7231844335302459260950) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 9150548914451132366872) (lf 117108525703317) (lf 117108525703317)) (node (lf 135252682399894) (lf 7527091336166825705524) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869909) (lf 8634085149367948017748) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8560145022098342395936) (lf 3260687) (lf 3260687))) (node (node (lf 119857371906203) (lf 8855274910680699322396) (lf 119857371906203) (lf 119857371906203)) (node (lf 15369609413) (lf 9150620987438333214772) (lf 15369609413) (lf 15369609413)) (node (lf 13134604255219359170628) (lf 9150666049822886068324) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342663) (lf 7969885257028256448574) (lf 3342663) (lf 3342663))) (node (node (lf 12148121769) (lf 7896026211044618059816) (lf 12148121769) (lf 12148121769)) (node (lf 13893198023) (lf 126456320278586) (lf 13893198023) (lf 13893198023)) (node (lf 1630363545429098570) (lf 8191020978444014092300) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859))) (node (node (node (lf 112161730035853) (lf 9150395792063801491480) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 9076770979996205891734) (lf 8412670172889455689804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 7969849206241004863510) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782161559) (lf 9150620972045170425880) (lf 118209782161559) (lf 118209782161559)) (node (lf 991257) (lf 119858847760436) (lf 991257) (lf 991257)) (node (lf 105784551419033653416149022) (lf 8634058128869695373398) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 8191327234213792120864) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 8486421093999130017820) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175256455500821782538) (lf 136351656640566) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407277777095) (lf 1071978764957499486) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 8560262135479863541828) (lf 3490133) (lf 3490133))) (node (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (node (lf 123709085556881) (lf 9150548933142830039098) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449960527) (lf 7674566187574735667212) (lf 7449960527) (lf 7449960527)) (lf 3473789))) (node (node (node (lf 1140957193) (lf 9150422813661565763608) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526761) (lf 8486457131592242069548) (lf 97318524526761) (lf 97318524526761)) (node (lf 136903762043093) (lf 8855419052257054507084) (lf 136903762043093) (lf 136903762043093)) (node (lf 958557) (lf 8191291199919214952470) (lf 958557) (lf 958557))) (node (node (lf 1677893641) (lf 94568469331996) (lf 1677893641) (lf 1677893641)) (node (lf 516155) (lf 7896161325630509187124) (lf 516155) (lf 516155)) (node (lf 53332690018337) (lf 9150639020528540401750) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 7305703380186586021930) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 8043744286519220420662) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 6494001586253917896712) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 8560262142076933308496) (lf 3490145) (lf 3490145))) (node (node (lf 7046832169) (lf 8855392010868080934952) (lf 7046832169) (lf 7046832169)) (node (lf 14698602707) (lf 9150666026733141884986) (lf 14698602707) (lf 14698602707)) (node (lf 1076488969238724782) (lf 8191291194421656813580) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15033171975))))) (node (node (node (node (node (lf 155653) (lf 1117024657037197323) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 8486466136592473571368) (lf 15637749927) (lf 15637749927)) (node (lf 46734814781461) (lf 125358016593996) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 6493929535256949604372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 8265105209906579554348) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 8855446073854818779212) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640652350) (lf 8781695096670051434518) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122774184073) (lf 9150359765465805717532) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 8634031088580233429044) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517664) (lf 8855446081551400173658) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375413) (lf 7674737340853250474026) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 8634085118581622439964) (lf 10671579287) (lf 10671579287)) (node (lf 12249052440094493458444) (lf 8855401025763917086774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642341) (lf 8191147077034557440008) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457381) (lf 8781650096957661364312) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79790579942186610048679940) (lf 7895963151853741735960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 8855473075661373751336) (lf 129205167055019) (lf 129205167055019)) (node (lf 118761551593620) (lf 126458199326806) (lf 118761551593620) (lf 118761551593620)) (node (lf 958563) (lf 8781442893991406600212) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 8412670144302153367576) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 9150593961442522431532) (lf 4228309031) (lf 4228309031)) (node (lf 12765561280206010400794) (lf 8634040113371674230868) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 6494019613846566944800) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 7896026204447548293148) (lf 32437673631771) (lf 32437673631771)) (node (lf 1663175) (lf 8412724202890844700724) (lf 1663175) (lf 1663175)) (node (lf 7181475939) (lf 8634112177562782056544) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 8781541988576371720240) (lf 3440961) (lf 3440961))) (node (node (lf 123705863938201) (lf 6715425583125804515368) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449747535) (lf 9150611981338590085174) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899561) (lf 5682263784414951669772) (lf 136904835899561) (lf 136904835899561)) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 8855211858086892765208) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 128658162139236) (lf 135804250415303) (lf 135804250415303)) (node (lf 958517) (lf 8560009908611962896406) (lf 958517) (lf 958517))) (node (node (lf 116560313385109) (lf 9150566928849641881624) (lf 116560313385109) (lf 116560313385109)) (node (lf 450601) (lf 8486322028001467220020) (lf 450601) (lf 450601)) (node (lf 6510321693) (lf 8855464092651374805076) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 8560172043696106668064) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 119857237147676) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468220762757849094) (lf 8412553067204515938358) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15369789637) (lf 666609718516678668) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 8781587032269226901566) (lf 3457357) (lf 3457357))) (node (node (lf 15302230184) (lf 8633895973994342301736) (lf 15302230184) (lf 15302230184)) (node (lf 16040845519) (lf 9150503897146556252218) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962027) (lf 7231799293808627335180) (lf 131407411962027) (lf 131407411962027)) (lf 3424633))) (node (node (node (lf 647199) (lf 7896026202248525037592) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 8043744298613848326220) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 7674728322658879438870) (lf 16577650871) (lf 16577650871))) (node (node (lf 117659959279767) (lf 92369446043676) (lf 117659959279767) (lf 117659959279767)) (node (lf 1414164371814629402) (lf 131953475846196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099727) (lf 8634085150467459645526) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211559) (lf 8781695102167609573408) (lf 3211559) (lf 3211559))) (node (node (lf 87971467526284) (lf 8043735265026314502172) (lf 87971467526284) (lf 87971467526284)) (node (lf 129206509478091) (lf 8412634131997808754742) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 7674476113383164837896) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7969930297422576746566) (lf 3359067) (lf 3359067))) (node (node (lf 126455515512999) (lf 7896125290236420390952) (lf 126455515512999) (lf 126455515512999)) (node (lf 1080978823360118928) (lf 8855419042361449857082) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192090831) (lf 6494019602851450667020) (lf 132507192090831) (lf 132507192090831)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 7822122132363240767512) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 8486484150990983086120) (lf 15637815465) (lf 15637815465)) (node (lf 102762974726248130400632900) (lf 136353133035596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792259289136) (lf 7231844334202947633172) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 131951596797976) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 8855401020266358947884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1008925627905638552) (lf 8855464088253328293964) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2040033) (lf 6494019610548032061466) (lf 2040033) (lf 2040033))) (node (node (lf 119307280507017) (lf 7822230220953321111580) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015844126878) (lf 8265105214304626065460) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025179345) (lf 8855464095949909688410) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 8781623050071129653290) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 8634103132980131954716) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082829) (lf 8486484158687564480566) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044900) (lf 8191210127429340741640) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457383))) (node (node (node (lf 9740061028098951421958) (lf 8633832914803465977880) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128655344107691) (lf 6715425585324827770924) (lf 128655344107691) (lf 128655344107691)) (node (lf 48934106488855) (lf 123159932829786) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 46732801122323) (lf 9150539907251877609496) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730988573316399126) (lf 9150611975841031946284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 8412697198885266473044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 7305703374689027883040) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 8855256896282189807644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1859787) (lf 9150593965840568942644) (lf 1859787) (lf 1859787)) (node (lf 15772459235) (lf 9150639026026098540640) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 8191327243009885143088) (lf 3195205) (lf 3195205))) (node (node (lf 1008894837821505688) (lf 8043591156435308150824) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6375989319) (lf 9150666024534118629430) (lf 6375989319) (lf 6375989319)) (node (lf 1080992019110461608) (lf 6493920523659648335884) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408241))) (node (node (node (lf 95118293082253) (lf 7527082313574408159256) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 8633895976193365557292) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 131956831289446) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 8781415873493153955862) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 8855446045267516456984) (lf 47832447000599) (lf 47832447000599)) (node (lf 434217) (lf 7822257255745224917044) (lf 434217) (lf 434217)) (node (lf 1826911) (lf 9150621005030519259220) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 8191246169420499304480) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875818004) (lf 128653330300956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14430101703) (lf 117659958689846) (lf 14430101703) (lf 14430101703)) (node (lf 61029942616135) (lf 1071950177655177258) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 8781650082664010203198) (lf 3244369) (lf 3244369))) (node (node (lf 56628003282983) (lf 9150422822457658785832) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750395921) (lf 8412670162993851039802) (lf 53331750395921) (lf 53331750395921)) (node (lf 129207784521898) (lf 8191029985643268849676) (lf 129207784521898) (lf 129207784521898)) (lf 3539321))) (node (node (node (lf 1433745) (lf 8486322012608304431128) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 8634040108973627719756) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121032793) (lf 7674737329858134196246) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143619768329) (lf 8043537106642709839900) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752216234) (lf 8043699249423435006004) (lf 12752216234) (lf 12752216234)) (node (lf 1008928926708973726) (lf 8634103164865969160278) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326247) (lf 8191210143922015158310) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 8634031075386093895708) (lf 4228128799) (lf 4228128799)) (node (lf 14698537163) (lf 8043735279319965663286) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394278) (lf 7969669054559328321544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 8560262136579375169606) (lf 3490139) (lf 3490139))) (node (node (lf 3288670247) (lf 9150503887250951602216) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 7674638245168773726220) (lf 131407411994831) (lf 131407411994831)) (lf 3539327)))) (node (node (node (node (lf 1409392645) (lf 8633778871607937433624) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 8634085125178692206632) (lf 58827026571307) (lf 58827026571307)) (node (lf 102762974726248130400518164) (lf 125358553464916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194289) (lf 8781370836397368541204) (lf 16175194289) (lf 16175194289))) (node (node (lf 14026940557) (lf 8265060162915189489688) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554264) (lf 9150621000632472748108) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3187075) (lf 8191210137324945391642) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394313) (lf 8412526031313100505116) (lf 119307817394313) (lf 119307817394313)) (node (lf 516129) (lf 8855401024664405458996) (lf 516129) (lf 516129)) (node (lf 123710025113761) (lf 9150621008329054142554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 8191210149419573297200) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 8855473069064303984668) (lf 2214830105) (lf 2214830105)) (node (lf 936861435992506508) (lf 8412724203990356328502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789404901) (lf 7969876220142187741192) (lf 132506789404901) (lf 132506789404901)) (lf 3359083))) (node (node (node (lf 11275468937) (lf 6715389545532692463640) (lf 11275468937) (lf 11275468937)) (node (lf 164929965760554) (lf 7896017206044386557996) (lf 164929965760554) (lf 164929965760554)) (node (lf 103367511432038939215151174) (lf 131956025983066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13651122103079349665842) (lf 8191048005539336503318) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46732801187861) (lf 8486466127796380549144) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 9150638997438796218412) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410617757850) (lf 9150566961834990714964) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326221) (lf 8781442900588476366880) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 8043618171436002656284) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459212463857246212) (lf 9150611980239078457396) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1925347) (lf 9150621013826612281444) (lf 1925347) (lf 1925347)) (node (lf 3227975) (lf 8781650074967428808752) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 6863008542915004121128) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 119859250413626) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (lf 3506545))) (node (node (node (lf 94568470151309) (lf 8486313005409049673752) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228243495) (lf 112161729380396) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 136355548954736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974903) (lf 7674638250666331865110) (lf 974903) (lf 974903))) (node (node (lf 84023517546408279781031942) (lf 8855464059666025971736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120606745) (lf 112162266251316) (lf 8120606745) (lf 8120606745)) (node (lf 6510338127) (lf 8265123247394833252438) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 7969930276531855818784) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397525) (lf 8043699236229295472668) (lf 88521223397525) (lf 88521223397525)) (node (lf 126458200178887) (lf 126456051843126) (lf 126458200178887) (lf 126458200178887)) (node (lf 108203214782563847118798918) (lf 936853183950094398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 8560226106682844512324) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120682653817520134) (lf 119858042454056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573325) (lf 9150539925943575281722) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211051) (lf 6493974566855176880140) (lf 7584211051) (lf 7584211051)) (lf 3391869))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (node (lf 7583703085) (lf 8043735273822407524396) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769369) (lf 8412697194487219961932) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456473) (lf 7674755344256643710998) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48929945346057) (lf 9150341751067296202780) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155389082) (lf 8633995059783214399540) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 8855473100950141190230) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8781695105466144456742) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 8412679153700431380508) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 8634031089679745056822) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 7969714090555602108424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 8560262138778398425162) (lf 3375457) (lf 3375457))) (node (node (lf 7046766631) (lf 8412670153098246389800) (lf 7046766631) (lf 7046766631)) (node (lf 14430150867) (lf 9150611983537613340730) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 7674737324360576057356) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 819754091852234763)))) (node (node (node (node (lf 188423) (lf 6715371531134182948888) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8634103139577201721384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118761551708356) (lf 136353669906516) (lf 118761551708356) (lf 118761551708356)) (node (lf 132506789224625) (lf 7010555462912068419604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 8855355973274968883224) (lf 11879587985) (lf 11879587985)) (node (lf 3557187605) (lf 8412724198492798189612) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 8043744303011894837332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 8781541976481743814682) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 9150395794262824747036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630405) (lf 8486484157588052852788) (lf 1630405) (lf 1630405)) (node (lf 15101206689) (lf 8486529217773582450784) (lf 15101206689) (lf 15101206689)) (node (lf 3522875) (lf 7453376415266868084784) (lf 3522875) (lf 3522875))) (node (node (lf 87046200935750735069642768) (lf 9150666010240467468316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 132506789404841) (lf 8781623031379431981064) (lf 132506789404841) (lf 132506789404841)) (lf 3506539))) (node (node (node (lf 221195) (lf 7895981166252251250712) (lf 221195) (lf 221195)) (node (lf 11879686315) (lf 8633886968994110799916) (lf 11879686315) (lf 11879686315)) (node (lf 119311441748119) (lf 128657893703776) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510632146) (lf 7305631311597431685142) (lf 16510632146) (lf 16510632146))) (node (node (lf 117110136316053) (lf 8265123213309972791320) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252212498582) (lf 7822239241346715402292) (lf 135252212498582) (lf 135252212498582)) (node (lf 6241869901) (lf 8855446078252865290324) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 8781505950983259668512) (lf 3293455) (lf 3293455))) (node (node (lf 119859250954395) (lf 9150422815860589019164) (lf 119859250954395) (lf 119859250954395)) (node (lf 15369674949) (lf 8855491096656953032756) (lf 15369674949) (lf 15369674949)) (node (lf 1603345245998456930) (lf 8855491124144743727206) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3162443) (lf 8191246185913173721150) (lf 3162443) (lf 3162443))) (node (node (lf 15369347241) (lf 8043600163634562908200) (lf 15369347241) (lf 15369347241)) (node (lf 14966972619) (lf 128655343566906) (lf 14966972619) (lf 14966972619)) (node (lf 1630363545429098538) (lf 8559955859918876213260) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424627))) (node (node (node (lf 385041) (lf 6863008534118911098904) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061472918) (lf 8486457149184428113996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 8191210135125922136086) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782210711) (lf 8855491081263790243864) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308763640348606488) (lf 123157382692916) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 123710025195735) (lf 8855419057754612645974) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 8560262115688654241824) (lf 3178785) (lf 3178785))) (node (node (lf 720662262378037388) (lf 8633995046589074866204) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094859710474) (lf 7822338321638029361206) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407277777063) (lf 1071984262515638376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 8781650085962545086532) (lf 3359063) (lf 3359063))) (node (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (node (lf 132505178579089) (lf 8265123232001670463546) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449960495) (lf 7969714092754625363980) (lf 7449960495) (lf 7449960495)) (lf 3506557))) (node (node (node (lf 2214731789) (lf 112160387203096) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 8634031084182186917932) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441764505) (lf 9150566957436944203852) (lf 119311441764505) (lf 119311441764505)) (node (lf 25502318684) (lf 8781587010278994346006) (lf 25502318684) (lf 25502318684))) (node (node (lf 2214797321) (lf 7527046286976412385308) (lf 2214797321) (lf 2214797321)) (node (lf 516151) (lf 8043735278220454035508) (lf 516151) (lf 516151)) (node (lf 53332689952801) (lf 9150666042126304673878) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7674638261661448142890) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 8855419025868775440412) (lf 10805829787) (lf 10805829787)) (node (lf 51132727140421) (lf 8265105215404137693238) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273498665) (lf 7969741112153366380552) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 8781623070961850581072) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128457) (lf 9150539916047970631720) (lf 57727649128457) (lf 57727649128457)) (node (lf 1761491) (lf 116561923440716) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 8781587004781436207116) (lf 1974385) (lf 1974385)) (lf 15301640199))))) (node (node (node (node (node (lf 286725) (lf 6198808653873847435288) (lf 286725) (lf 286725)) (node (lf 97318121824393) (lf 8634040089182418419752) (lf 97318121824393) (lf 97318121824393)) (node (lf 51133264076869) (lf 126457528238156) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657386792662138960) (lf 7010456383720266088468) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (node (lf 132503030800529) (lf 8412679162496524402732) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709622493337) (lf 9150593979034708475980) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640521278) (lf 6493974574551758274586) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119307280507029) (lf 6715425576528734748700) (lf 119307280507029) (lf 119307280507029)) (node (lf 860289795624386718) (lf 8855392017465150701620) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944728738600452128) (lf 9150593986731289870426) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391797) (lf 8781541985277836836906) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 8855446047466539712540) (lf 12819095707) (lf 12819095707)) (node (lf 12249052438445024641036) (lf 9150548930943806783542) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129454227497) (lf 8560081958509419560968) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506533) (lf 8781695132953935151192) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9739988966106397196292) (lf 8264898033328603856920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102266259734699) (lf 9150620980841263448104) (lf 102266259734699) (lf 102266259734699)) (node (lf 1761367) (lf 128657222615126) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 7305793440084505690132) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 8486457120597125791768) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 8486529189186280128556) (lf 4228309015) (lf 4228309015)) (node (lf 12765570287405265141786) (lf 8855401042256591503444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 8781415878990712094752) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 8043600157037493141532) (lf 32437539397651) (lf 32437539397651)) (node (lf 1728711) (lf 8486511179185817124916) (lf 1728711) (lf 1728711)) (node (lf 7181492323) (lf 8855473106447699329120) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 7969903263730184568880) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 98967321215016) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302214727) (lf 9150620988537844842550) (lf 5302214727) (lf 5302214727)) (node (lf 136905372803241) (lf 5903624713299868942348) (lf 136905372803241) (lf 136905372803241)) (lf 3309935))) (node (node (node (lf 80999653353768227677749252) (lf 9150359763266782461976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 7896026213243641315372) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 131956697071716) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8781370837496880168982) (lf 2023543) (lf 2023543))) (node (node (lf 116560313417877) (lf 8412724187497681911832) (lf 116560313417877) (lf 116560313417877)) (node (lf 450585) (lf 8633895980591412068404) (lf 450585) (lf 450585)) (node (lf 6241820749) (lf 9150611997831264501844) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 8781532972581023940640) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521691) (lf 123155772080156) (lf 51129505521691) (lf 51129505521691)) (node (lf 1468229558850871302) (lf 9150422830154240180278) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15638241477) (lf 720652914045222924) (lf 15638241477) (lf 15638241477)) (node (lf 3490125) (lf 8191327250706466537534) (lf 3490125) (lf 3490125))) (node (node (lf 15302295720) (lf 9150404808059149271080) (lf 15302295720) (lf 15302295720)) (node (lf 8781650092566125297862) (lf 7896161328929044070458) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411765419) (lf 7305586270103599759372) (lf 131407411765419) (lf 131407411765419)) (lf 3449251))) (node (node (node (lf 647215) (lf 8043600154838469885976) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 7896125292435443646508) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 8265105227498765598796) (lf 48934106603545) (lf 48934106603545)) (node (lf 1117028512710705334) (lf 8191237156723686408214) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1253401) (lf 7527028272577902870556) (lf 1253401) (lf 1253401)) (node (lf 1414164371814563866) (lf 136351522422836) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099679) (lf 8855446079352376918102) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 8265096193911231774748) (lf 1302559) (lf 1302559)) (node (lf 14698520779) (lf 8633995060882726027318) (lf 14698520779) (lf 14698520779)) (node (lf 131407143297191) (lf 7969660047360073564168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 8191291226307494019142) (lf 3391835) (lf 3391835))) (node (node (lf 126456052383911) (lf 8043699242826365239336) (lf 126456052383911) (lf 126456052383911)) (node (lf 1080987069898670224) (lf 9150566947541339553850) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090799) (lf 8781415867995595816972) (lf 132507192090799) (lf 132507192090799)) (lf 3441023)))) (node (node (node (node (lf 9518673074317735018500) (lf 8264843990133075312664) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15637749897) (lf 8634058103580927934504) (lf 15637749897) (lf 15637749897)) (node (lf 102762974726248130400632852) (lf 117661971955796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 7305631310497920057364) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 9150548925446248644652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9150593986187843240088) (lf 9150611993433217990732) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1974497) (lf 7305676349792728727578) (lf 1974497) (lf 1974497))) (node (node (lf 88520954912905) (lf 7896017197248293535772) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015575691422) (lf 8412679166894570913844) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321433) (lf 9150612001129799385178) (lf 15101321433) (lf 15101321433)) (node (lf 3277113) (lf 8781695107665167712298) (lf 3277113) (lf 3277113))) (node (node (lf 14966841503) (lf 8855464061865049227292) (lf 14966841503) (lf 14966841503)) (node (lf 114912724033677) (lf 8634058111277509328950) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040680) (lf 8781505937789120135176) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178857))) (node (node (node (lf 92919001391241) (lf 8855193843688383250456) (lf 92919001391241) (lf 92919001391241)) (node (lf 128655344124075) (lf 98967589650476) (lf 128655344124075) (lf 128655344124075)) (node (lf 52232641470535) (lf 125358956118106) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 8781587009179482718228) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 8043744270026546003992) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 8634112148975479734316) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 8486484175180238897236) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244301) (lf 7674638256163890004000) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 9150404801462079504412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1017928978064261316) (lf 8486529193584326639668) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 1876195) (lf 9150666047623862812768) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 8560262124484747264048) (lf 3227973) (lf 3227973))) (node (node (lf 1008894837821505680) (lf 8264952085320225423400) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731143) (lf 112162668904506) (lf 7449731143) (lf 7449731143)) (node (lf 1117020816129425576) (lf 7010429357724455305228) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 8043591147639215128600) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 7822257251347178405932) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 136354877866086) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 7010555464011580047382) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 9150593950447406153752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434201) (lf 8412553066105004310580) (lf 434201) (lf 434201)) (node (lf 53332690034775) (lf 8855491114249139077204) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 8560181050895361425440) (lf 3277083) (lf 3277083))) (node (node (lf 10478164982626875817996) (lf 131951865233436) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15503843527) (lf 119858981978166) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 999895882152001584) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260753) (lf 8781695118660283990078) (lf 3260753) (lf 3260753))) (node (node (lf 56628540203047) (lf 112161460944936) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632502292496) (lf 8486457139288823463994) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1071985919098699946) (lf 8781325796003048243212) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3187075))) (node (node (node (lf 1695889) (lf 8633895965198249279512) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 8486421102795223040044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 8855401037858544992332) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 7969885235038023893014) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797335) (lf 8264898035527627112476) (lf 2214797335) (lf 2214797335)) (node (lf 12752216218) (lf 8265060178308352278580) (lf 12752216218) (lf 12752216218)) (node (lf 1008928926708908190) (lf 8855464093750886432854) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 8191327237512327004198) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 8855392004271011168284) (lf 6375612447) (lf 6375612447)) (node (lf 15772278987) (lf 8265096208204882935862) (lf 15772278987) (lf 15772278987)) (node (lf 8781695141208057757862) (lf 8191029983444245594120) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 8781623065464292442182) (lf 3539291) (lf 3539291))) (node (node (lf 26940786663433) (lf 7896161319033439420456) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 8486529196882861523002) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 7969786150348663422988) (lf 131407411994799) (lf 131407411994799)) (lf 756688302966505483)))) (node (node (node (node (lf 4630618117) (lf 8855139800492854706200) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 8855446054063609479208) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 126458065109076) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715081) (lf 8412634115505134338072) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 8634058105779951190060) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 8855491109851092566092) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 8781532969282489057306) (lf 3252619) (lf 3252619))) (node (node (lf 720660063086346376) (lf 8486313007608072929308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228259873) (lf 9150548929844295155764) (lf 4228259873) (lf 4228259873)) (node (lf 15101272273) (lf 8855491117547673960538) (lf 15101272273) (lf 15101272273)) (node (lf 3440955) (lf 8781505959779352690736) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777241) (lf 9150620974244193681436) (lf 53328528777241) (lf 53328528777241)) (node (lf 114362968260748) (lf 8486511180285328752694) (lf 114362968260748) (lf 114362968260748)) (node (lf 136904835916005) (lf 7674755336560062316552) (lf 136904835916005) (lf 136904835916005)) (lf 3391851))) (node (node (node (lf 11275534473) (lf 94568200896536) (lf 11275534473) (lf 11275534473)) (node (lf 1351106279510458380) (lf 8043591158634331406380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 103367511432038939215151126) (lf 136354072559706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 6493974572352735019030) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 8634040080386325397528) (lf 46732801122309) (lf 46732801122309)) (node (lf 104465886920854) (lf 9150666019036560490540) (lf 104465886920854) (lf 104465886920854)) (node (lf 999919527894007962) (lf 8412724220483030745172) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 8412553052910864777244) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459221259950268420) (lf 8634112153373526245428) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1876069) (lf 8855491123045232099428) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 8781695110963702595632) (lf 3260743) (lf 3260743))) (node (node (lf 3422871587) (lf 100066832859176) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 123157785346106) (lf 14966989007) (lf 14966989007)) (node (lf 61030076801099) (lf 7674512144379207122956) (lf 61030076801099) (lf 61030076801099)) (lf 3539313))) (node (node (node (lf 112160656195725) (lf 8633886957998994522136) (lf 112160656195725) (lf 112160656195725)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 8043735291414593568844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7969786155846221561878) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985504407) (lf 9150611964845915668504) (lf 100615985504407) (lf 100615985504407)) (node (lf 335897) (lf 116560312827956) (lf 335897) (lf 335897)) (node (lf 6510338079) (lf 8412697199984778100822) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 8191291205416773091360) (lf 3473693) (lf 3473693))) (node (node (lf 88521223397517) (lf 8265060165114212745244) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 128655075131446) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 999903578733396030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 8781587035567761784900) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952419553286) (lf 123156577386536) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132505178595533) (lf 8265105217603160948794) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 7010483400919983849484) (lf 7584211047) (lf 7584211047)) (lf 3416479))) (node (node (node (lf 113261375897744) (lf 7822257240352062128152) (lf 113261375897744) (lf 113261375897744)) (node (lf 7583703081) (lf 8265096202707324796972) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449987498008) (lf 8486484170782192386124) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712016089) (lf 8781559988681230073878) (lf 16712016089) (lf 16712016089))) (node (node (lf 5972893719) (lf 6715389547731715719196) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 8855355988668131672116) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 9150621006130030886998) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391789) (lf 7010555475006696325162) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 9150548916650155622428) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 8191075019440519381000) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 8781650089261079969866) (lf 3408225) (lf 3408225))) (node (node (lf 57727112241161) (lf 8486457129393218813992) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698586323) (lf 9150620990736868098106) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913600174) (lf 8781541968785162420236) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 918833285130780679)))) (node (node (node (node (lf 319495) (lf 92369177608216) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 8855464068462118993960) (lf 102816082665643) (lf 102816082665643)) (node (lf 118761551708308) (lf 119861129461846) (lf 118761551708308) (lf 118761551708308)) (node (lf 16174948529) (lf 7231916391796985692180) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027071633) (lf 9150503878454858579992) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703188) (lf 8486511174787770613804) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765570287955625001034) (lf 8265105231896812109908) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 8191327230915257237530) (lf 3178761) (lf 3178761))) (node (node (lf 972865490711134344) (lf 100066027552796) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663173) (lf 8634058110177997701172) (lf 1663173) (lf 1663173)) (node (lf 1013431976446263456) (lf 8634103170363527299168) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935))) (node (node (lf 88521357631641) (lf 94569274638376) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465227) (lf 8486529194683838267446) (lf 5436465227) (lf 5436465227)) (node (lf 136904835915945) (lf 8781650052977196253192) (lf 136904835915945) (lf 136904835915945)) (lf 3539307))) (node (node (node (lf 352267) (lf 8043555118842196099096) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 8855247897879028072492) (lf 11611234445) (lf 11611234445)) (node (lf 122610110881991) (lf 131956428636256) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 7674566193072293806102) (lf 991349) (lf 991349))) (node (node (lf 117110136348821) (lf 8412697165899917639704) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 8043600170231632674868) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869853) (lf 9150593983432754987092) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 7305793446681575456800) (lf 3162391) (lf 3162391))) (node (node (lf 119859250970779) (lf 112160655638556) (lf 119859250970779) (lf 119859250970779)) (node (lf 125908377247941) (lf 9150639001836842729524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345245797105732) (lf 9150639029324633423974) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3195211) (lf 8781541996272953114686) (lf 3195211) (lf 3195211))) (node (node (lf 15369412777) (lf 8264961092519480180776) (lf 15369412777) (lf 15369412777)) (node (lf 16040714443) (lf 131953878499386) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545428901930) (lf 8781316788803793485836) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3252619))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 8634031101774372962380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 8560145016600784257046) (lf 16712130743) (lf 16712130743))) (node (node (lf 100066162573463) (lf 9150638986443679940632) (lf 100066162573463) (lf 100066162573463)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 9150566962934502342742) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 8781623044573571514400) (lf 3211553) (lf 3211553))) (node (node (lf 87971467575444) (lf 8855355975473992138780) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291233317385855918090) (lf 7896125297933001785398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 5460866824533992112136) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 8781695121958818873412) (lf 3424599) (lf 3424599))) (node (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (node (lf 132506252353681) (lf 8412697184591615311930) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 8191075021639542636556) (lf 7449927727) (lf 7449927727)) (lf 3539325))) (node (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849705) (lf 8855392013067104190508) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930391) (lf 8412724216084984234060) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986864223) (lf 8191327228716233981974) (lf 7986864223) (lf 7986864223))) (node (node (lf 5972959257) (lf 7822194192156302082076) (lf 5972959257) (lf 5972959257)) (node (lf 516127) (lf 8265096207105371308084) (lf 516127) (lf 516127)) (node (lf 53332555735073) (lf 8412724223781565628506) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178801) (lf 7969786166841337839658) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 44535388872717) (lf 8412679167994082541622) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375461) (lf 8781650092559614853200) (lf 3375461) (lf 3375461))) (node (node (lf 7046766601) (lf 8043744278822639026216) (lf 7046766601) (lf 7046766601)) (node (lf 1794259) (lf 117661435084876) (lf 1794259) (lf 1794259)) (node (lf 62129856913489) (lf 8191327223218675843084) (lf 62129856913489) (lf 62129856913489)) (lf 15301640203))))) (node (node (node (node (node (lf 155659) (lf 6715317487938654404632) (lf 155659) (lf 155659)) (node (lf 128104984289447) (lf 9150548923247225389096) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933972254741) (lf 128656551526476) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662138928) (lf 6493974571253223391252) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 8486466138791496826924) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136903762026649) (lf 8486529206778466173004) (lf 136903762026649) (lf 136903762026649)) (node (lf 210014103650366) (lf 7010483408616565243930) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88520954929289) (lf 98966515908636) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015844192430) (lf 9150539922645040398388) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738332016672) (lf 8486529214475047567450) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424565) (lf 8191327239711350259754) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 12249052440094493409292) (lf 8265123229802647207990) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500738601) (lf 8781442887394336833544) (lf 66527500738601) (lf 66527500738601)) (lf 3539301))) (node (node (node (lf 9740061023700435124228) (lf 8412471985918548705304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128654538801323) (lf 9150638995239772962856) (lf 128654538801323) (lf 128654538801323)) (node (lf 52232775721031) (lf 131955757547606) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 8634031073187070640152) (lf 5570224147) (lf 5570224147)) (node (lf 3691307031) (lf 8634103141776224976940) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066907) (lf 9150548947436481200212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7010555469509138186272) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859783) (lf 8634085131775761973300) (lf 1859783) (lf 1859783)) (node (lf 6913024035) (lf 9150621011627589025888) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567))) (node (node (lf 123705863905425) (lf 7822230227550390878248) (lf 123705863905425) (lf 123705863905425)) (node (lf 6375989323) (lf 8855491097756464660534) (lf 6375989323) (lf 6375989323)) (node (lf 1117024664621465828) (lf 6124985642184786214924) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342703))) (node (node (node (lf 81000833945388945089052676) (lf 6715425574329711493144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 136354743648356) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 7969741119849947774998) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 8486511163792654336024) (lf 1237015) (lf 1237015)) (node (lf 991287) (lf 9150404814656219037748) (lf 991287) (lf 991287)) (node (lf 6241820701) (lf 8634112170965712289876) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 7674737335355692335136) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229559387742214) (lf 112162400469046) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 127558718603460) (lf 792710508083281932) (lf 127558718603460) (lf 127558718603460)) (node (lf 3178833) (lf 8560262132181328658494) (lf 3178833) (lf 3178833))) (node (node (lf 15302295724) (lf 102265856147496) (lf 15302295724) (lf 15302295724)) (node (lf 1712209) (lf 8043735281518988918842) (lf 1712209) (lf 1712209)) (node (lf 130857656139978) (lf 7453160222693544607756) (lf 130857656139978) (lf 130857656139978)) (lf 3473785))) (node (node (node (lf 81605370723245044590002182) (lf 8264961083723387158552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 8412679180088710447180) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 8781532967083465801750) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 7822176177757792567324) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 7822338320538517733428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973774) (lf 9150593984532266614870) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 8412670146501176623132) (lf 2214846491) (lf 2214846491)) (node (lf 15772262603) (lf 8855355989767643299894) (lf 15772262603) (lf 15772262603)) (node (lf 135805189808295) (lf 5903633718300100444168) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 8781587036667273412678) (lf 3440987) (lf 3440987))) (node (node (lf 126456052433063) (lf 8265060171711282511912) (lf 126456052433063) (lf 126456052433063)) (node (lf 1080987069898653840) (lf 8412724206189379584058) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192058063) (lf 7010555458514021908492) (lf 132507192058063) (lf 132507192058063)) (lf 3473791)))) (node (node (node (node (lf 872488965) (lf 8412417942723020161048) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 9150566937645734903848) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 102762974708232082422267924) (lf 119860995244116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074417) (lf 7674566191972782178324) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 7896125281440327368728) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026295952) (lf 8265123224305089069100) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117012018962530456) (lf 8634112166567665778764) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16644964576) (lf 7305703371390492999706) (lf 16644964576) (lf 16644964576))) (node (node (lf 119307817394325) (lf 8043591149838238384156) (lf 119307817394325) (lf 119307817394325)) (node (lf 860289795624386718) (lf 8486466143189543338036) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 8634112174264247173210) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309881) (lf 7674701315354766327856) (lf 3309881) (lf 3309881))) (node (node (lf 8191210140627843104918) (lf 9150611967044938924060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114362968260804) (lf 8855419040162426601526) (lf 114362968260804) (lf 114362968260804)) (node (lf 13282196222757368004648) (lf 7453367386077380771848) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309929))) (node (node (node (lf 92369178460297) (lf 9150341748868272947224) (lf 92369178460297) (lf 92369178460297)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 65427317907527) (lf 126458467762266) (lf 65427317907527) (lf 65427317907527)) (node (lf 811059) (lf 8781650059574266019860) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 8265105198911463276568) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 8855473077860397006892) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244826) (lf 8634058127770183745620) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260685) (lf 7969786161343779700768) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 102265050841116) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 8634103146174271488052) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 8634112179761805312100) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 8781623053369664536624) (lf 3162439) (lf 3162439))) (node (node (lf 1008894837821472912) (lf 8633886966795087544360) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449862223) (lf 116560715481146) (lf 7449862223) (lf 7449862223)) (node (lf 1117024664621465768) (lf 7231790286609372577804) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457393))) (node (node (node (lf 112711552868493) (lf 8264952076524132401176) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 8412553061706957799468) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068439) (lf 131957099724906) (lf 135804653068439) (lf 135804653068439)) (node (lf 974951) (lf 7231916392896497319958) (lf 974951) (lf 974951))) (node (node (lf 84023517438318590189256710) (lf 8486529178191163850776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991285) (lf 8633913994989921583156) (lf 991285) (lf 991285)) (node (lf 6510338139) (lf 9150639019429028773972) (lf 6510338139) (lf 6510338139)) (node (lf 3293467) (lf 8781541979780278698016) (lf 3293467) (lf 3293467))) (node (node (lf 10478164980977407000588) (lf 136349911810076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503909063) (lf 123157516910646) (lf 15503909063) (lf 15503909063)) (node (lf 57731273252903) (lf 1044931878425788464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 8781541999571487998020) (lf 3342673) (lf 3342673))) (node (node (lf 88858040197222780681601030) (lf 116559507521576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716465226540220432) (lf 8634031091878768312378) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 7010456379322219577356) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1433759) (lf 8855256894083166552088) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8633995055385167888428) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 9150548943038434689100) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130793) (lf 8191246163922941165590) (lf 16712130793) (lf 16712130793))) (node (node (lf 48930482233367) (lf 8412471988117571960860) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155389082) (lf 8412634130898297126964) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926440472734) (lf 9150611998930776129622) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244331) (lf 8560289140584953397286) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 15772377291) (lf 8412670160794827784246) (lf 15772377291) (lf 15772377291)) (node (lf 9076843046387410583718) (lf 8559964864919107715080) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244383) (lf 8191291228506517274698) (lf 3244383) (lf 3244383))) (node (node (lf 57727649128487) (lf 8043735271623384268840) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 8634103149472806371386) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796814) (lf 8781442889593360089100) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080956277062172683)))) (node (node (node (node (lf 4630683653) (lf 9150287705672744402968) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 9150593959243499175976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530389) (lf 128657088397396) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175145169) (lf 7305676346494193844244) (lf 16175145169) (lf 16175145169))) (node (node (lf 11879456905) (lf 8486421091800106762264) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 8855419034664868462636) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189259) (lf 9150639015030982262860) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))) (node (node (lf 7969714099905612644488) (lf 8633886960198017777692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 401441) (lf 8265123228703135580212) (lf 401441) (lf 401441)) (node (lf 123709622460577) (lf 9150639022727563657306) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 7305793455477668479024) (lf 3473723) (lf 3473723))) (node (node (lf 6509830173) (lf 8855491083462813499420) (lf 6509830173) (lf 6509830173)) (node (lf 112713499443340) (lf 8634085132875273601078) (lf 112713499443340) (lf 112713499443340)) (node (lf 128108608659625) (lf 8191327221019652587528) (lf 128108608659625) (lf 128108608659625)) (lf 3441003))) (node (node (node (lf 92369178460297) (lf 7527046284777389129752) (lf 92369178460297) (lf 92369178460297)) (node (lf 164929764409356) (lf 8264952087519248678956) (lf 164929764409356) (lf 164929764409356)) (node (lf 122610110882003) (lf 125359358771296) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 7010483406417541988374) (lf 2023635) (lf 2023635))) (node (node (lf 99516339658901) (lf 8855401009271242670104) (lf 99516339658901) (lf 99516339658901)) (node (lf 135252682399910) (lf 100067638165556) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510321755) (lf 8486511196778003169364) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303))) (node (node (lf 102265185861787) (lf 8486340029205837201436) (lf 102265185861787) (lf 102265185861787)) (node (lf 14295867589) (lf 8855473082258443518004) (lf 14295867589) (lf 14295867589)) (node (lf 57731139264581) (lf 9150639028225121796196) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293511) (lf 8781532989073698357310) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 7822239234749645635624) (lf 6644097059) (lf 6644097059)) (node (lf 16040730831) (lf 125356808634426) (lf 16040730831) (lf 16040730831)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 112161729937549) (lf 8855247886883911794712) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449600047) (lf 117659287601196) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 8265096220299510841420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8781442895090918227990) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 8634112137980363456536) (lf 118208171548823) (lf 118208171548823)) (node (lf 991273) (lf 117659824472116) (lf 991273) (lf 991273)) (node (lf 6376087639) (lf 8486484176279750525014) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 8781587015776552484896) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 8412634117704157593628) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 131953610063926) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643239) (lf 999910175803162698) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473749) (lf 8191327254005001420868) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120685952352403462) (lf 125355600674856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353741) (lf 8486466146488078221370) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960551) (lf 7305631306099873546252) (lf 7449960551) (lf 7449960551)) (lf 3441021))) (node (node (node (lf 1187857) (lf 7896044216647034552344) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 8634058123372137234508) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905708339416) (lf 7969930271034297679894) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 2214797333) (lf 6862963500321660567580) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 9150503893848021368884) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 8855491115348650704982) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 7231916403891613597738) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 8560009900915381501960) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440993) (lf 8191327260602071187536) (lf 3440993) (lf 3440993))) (node (node (lf 3288670217) (lf 8634031081983163662376) (lf 3288670217) (lf 3288670217)) (node (lf 1745107) (lf 9150639005135377612858) (lf 1745107) (lf 1745107)) (node (lf 1080995317645164718) (lf 8191264172823892541452) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963869282075574279)))) (node (node (node (node (lf 581639) (lf 7527028270378879615000) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 9150611973642008690728) (lf 129204361732267) (lf 129204361732267)) (node (lf 972894631594852500) (lf 123159664394326) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367650955440) (lf 7305703368091958116372) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027202705) (lf 8043735262827291246616) (lf 14027202705) (lf 14027202705)) (node (lf 1482900) (lf 8634085127377715462188) (lf 1482900) (lf 1482900)) (node (lf 12765570287955625000986) (lf 8412679184486756958292) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 8781650062872800903194) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711117960) (lf 7527091322972686172188) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1728709) (lf 8855419039062914973748) (lf 1728709) (lf 1728709)) (node (lf 1859683) (lf 8855464099248444571744) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7969885249331675054128) (lf 3375425) (lf 3375425))) (node (node (lf 123705863954589) (lf 7822194198753371848744) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 8634103147273783115830) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803301) (lf 8781695088973470040072) (lf 136905372803301) (lf 136905372803301)) (lf 3162479))) (node (node (node (lf 614411) (lf 8264916047727113371672) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 9150395803058917769260) (lf 11879686285) (lf 11879686285)) (node (lf 135804653084887) (lf 136354475212896) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 7969714098252183502870) (lf 958565) (lf 958565))) (node (node (lf 98966516727957) (lf 8634058094784834912280) (lf 98966516727957) (lf 98966516727957)) (node (lf 450613) (lf 8264961099116549947444) (lf 450613) (lf 450613)) (node (lf 6510321749) (lf 8486529211176512684116) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7969876233336327274528) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 125358554316997) (lf 9150666023434607001652) (lf 125358554316997) (lf 125358554316997)) (node (lf 1603345245998456900) (lf 9150666050922397696102) (lf 1603345245998456900) (lf 1603345245998456900)) (node (lf 3244363) (lf 8781560010671462629438) (lf 3244363) (lf 3244363))) (node (node (lf 15369412781) (lf 8412535045109425029160) (lf 15369412781) (lf 15369412781)) (node (lf 14966972615) (lf 136351925076026) (lf 14966972615) (lf 14966972615)) (node (lf 1630361895557480490) (lf 5903633720499123699724) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375481))) (node (node (node (lf 253963) (lf 7527091320773662916632) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7305793441184017317910) (lf 16577781975) (lf 16577781975))) (node (node (lf 117658348617879) (lf 9150666008041444212760) (lf 117658348617879) (lf 117658348617879)) (node (lf 34638576050203) (lf 126455917625396) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 8412724221582542372950) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 8560289137286418513952) (lf 3277089) (lf 3277089))) (node (node (lf 87971467575436) (lf 9150503880653881835548) (lf 87971467575436) (lf 87971467575436)) (node (lf 13893214411) (lf 8043699250522946633782) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 7231754255613330292744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 7674755370644922777670) (lf 3490135) (lf 3490135))) (node (node (lf 127005875364007) (lf 136350717116456) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670284) (lf 8486484160886587736122) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110620845065368920025317422) (lf 8781370831999322030092) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103))) (node (node (node (lf 5435957261) (lf 117657945423896) (lf 5435957261) (lf 5435957261)) (node (lf 97318390276241) (lf 9150539918246993887276) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709622509721) (lf 8486511192379956658252) (lf 123709622509721) (lf 123709622509721)) (node (lf 7449862207) (lf 8560262110191096102934) (lf 7449862207) (lf 7449862207))) (node (node (lf 5972893705) (lf 8043555121041219354652) (lf 5972893705) (lf 5972893705)) (node (lf 4228341815) (lf 8412670159695316156468) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 8486511200076538052698) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 8781505956480817807402) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 51132458639373) (lf 8486466144289054965814) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243881) (lf 8781415865796572561416) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391845) (lf 8781695128555888640080) (lf 3391845) (lf 3391845))) (node (node (lf 11879653543) (lf 8265105207707556298792) (lf 11879653543) (lf 11879653543)) (node (lf 1744981) (lf 119860458373196) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 8781623033578455236620) (lf 62129856913457) (lf 62129856913457)) (lf 16107044871))))))
set_option maxRecDepth 524288 in
private def p39539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4242006c7cd00191cee3e6879e8e4f1f3439d47258e4e1c9238dc7270e351c2639387088df71c9c37d46d98e4e1b623bcc77b0ef11dae3bd876a8eb31dec3ac47458ef61d1236bc77b0dad1e663d887988f171ec43c547438f621d0a3c1c7b10f0518ce3f086328f271f843c947898fc21e2238ec71d0f4d1e4638e87908e9f1c743a747718ee21e923c7c7710f1d1c3e3b8870e8ec31e8c3b0470d8f461c3236fc7a30dbd1cae3e7872a8cf71f7433d47d78fb619ea3e9c7d30cf51f463e8867a8f6f1f6433d46918fae19ea319c7b70c650036348800ca033007480c5029814a006c81450d181323ee2867c08d0061433613590568df31ec437c50cb8a56172a864c17d020e037283ec171003a0aa483e50c789da13bc862c3f90965430e15386e8a183134454046c98f9a1b22073c0a301ce033251aca35059e2a6285fc17d00e942f613285f88d73025401840678d72019a85dc09f216f0ecc03a5043813e1ef61da80748d8310c463146b7a086012235ac01900ce006435a86b70f9a1ef434e86c1004642dc06650b98c020f3a85bc1e90542078285ac72f0d3940ae8158066a033093480c50b3813e42ba858c7310e7b1f3c39e50af84b201d2856c1f12157006403386b50f9a1a74013800520350a0e1418074a05b019c81680ce8e67019c35b87bd0e660d0a854c25b00e941460b8803b20a1429e15486e8a0a302941549050a14b01b414750a3801e0122850c083074a424a84fc39d213b00641a25099a132019a84dc747079d426635b86a1004d425e00c80eb019d3ede27d8fb6a12b1a843a55093803240fa848c6b500cd406e80d81d08f731f543dc8632a11f186c147508d81d602040f682470dd1422e00c80110049409627d83d08dd3006481a87710dd2073c0058005204940d600c86a50d8a40d2815d02b03a9422630d828aa10f08bc14346cba05e1b2a378c7710de142160c5844101bd1cb63de872c8e731c7439c5043a086019a841c23d03813ede03383d11f6e1ad2840c01900f20114012907f8d421ab283ec0a50199085e16f8216a0f712dc1f784cd093d41e612e830aa0ef341c1ab8c86a0eb00f410b507382f6058a389c7d50e251ac637887710d6141c6048823f050d41be048823f00a541b683680ad016225aa836c8a70166204a835c67b0f821f543e9402f80d200ba34dc69b0eb141a612d81e0a0cf1f8c3b2c7d50ec941962e7856aa0c740bc37747c38f8a1f0a35dc6bb00cd1d7e3af877b0fd11d4e3ea8752a0c30b3c5fb505f83120aea82ec65109a21a1282dc185061d416614b82ff05c51f7e3f087df2009415e1db8074a0ab0234029505380d2014a372c7bd0dc91a863de86a0a0a3006c033902d01a51c463f08710a09f027428b81aea09b0c741cc46ab8f9e1aaa37ec6fd04ed3eb6319867b1f5a1eda825d0470d09412631e9005208f19ec7d687dea08b3e543be46ed8f9e1bb2815d02b0dc940de00e9036a0871ad43e686a88d2f1ba434b87370689410635b8066a07f019c1a286b7207b1ef4399503b89da114a81cc6e90ee21cda81bc1b303a11a5605290208d27006c04181f701e2019c35a86b70d261a5434e86c1206b008c00180cca0670ec403a5031a05a019a810d02100cd40be3de86c0a05b1b04815c7bd0d6d408635c8fd101991c0634b87008d7b1f3435e50178046019c80b869c8d9b1e8c36646e1a0421b82814c16f0199409e3e686e08e5f1f3439746c38d861e8c3735025819a008c811c6bd20431f3434e501f8d2e1ba280ec7e30f2b1f543ca501b8dd2019c34b86ba8453098c11450198366073a37ec0670dfa405e3e686b4a02b099c0f0501384ce078a808c7e70f5f181c34cc6990f5d403e3238683201b3e5c3364309899e1402183c30900de0c1a34dc69b0f91402e26181950a05402606c82baa00f049c0a550058c8e1a12382c7d50e093fee04e81ac8a0b19ec2828ffb0fa53ffe1f984791ffd400e3298684a00302dc14f4fff817a10727fec7531ff71f543ba4ff987e611ec7fbc0b908393fd605d829e8f771eec31946d38da61d563e287549fe71dac3bd87189fe31d443b1c7e10ec53fbe3b187e10f7d3fb604d82868eb71f843ad47078f8a1c1a7f5c265044d3fa613182249fcf09841134fe5867a0e3a7f1c369071d3f8634086051fbf1f7c3f087a89fbb14041f3c7c30f8a1dda1efc3df00da0f9a7edc2ed05e23f6613182269faf025c104802e9fab025408680309fa71cd47e8c7a30d853f3e31f853f1f9b19ec3c087c50fad3f2e04e81b09f930f0c03a4fc78cb219da7e2c31f064218ea7e1c4cf0a0906a604a817d020e06a20d8c113006106ae0d8806903553f061da83e49f7f0a3c7dec06f03593eee04b820900653ee610680329f6f1f343a3445b84be17da22ac45b0c6e1152275c3b507ca01a427644e789d601c42734fb5813200ca7d9c09900613ec625d8357093a3ebe33d87631f5b1f843e84fab86ae16f27d4c7c10eff1f543bf4fa789763e961198fa38cf61be43d887d89f4318dc0ee82ba9f3f18dc0c1818505713e7625d835709453e6e2b28f8e9f3312dc24f4f978f7e3e563f087de9f273e4c65d846319c93e4e233846d19493e46139860a85ef0a5c17b82e09f1f09840f34f8d896e13341f7849c9f1713041c04f899696119c5a74f8784e608ca336c63d0cd9) (ReplayFast.packedGroup 6 0x854170c7d10e220b8290bcf8d08ce133490ac7650eea140a909c20303c5484628784eea41f15441a4520d814a40b2905c25302f24102904d20909ee13fc76052099eae13ec75f5207830a0ba409b52058c9e1a0a901c09b240305fc03a51ff8136060403a51fd87820d4a8fdc61b07660f8a8fcc25904760892773d1dd1b0b0fdc0604d7d9afa36140f88ee6a3ef025401b4d7d83f207ac0fb8d7ca3eb160c62551f38afa15e462251f18fbe1efa225c3fb08960c9c31d51ef87f2459a8f6c5230a7947ae1bb83751b5d47a630386990f8d44ce899834281e736dc0798da0a3cf419c24f5075813a023c6da46b1846201143589074a3cb15940f351e38ef21f5a8f0c26300e9477e05180a51b4540b600d902ca3bb14c48edc6610c754766036806b0be9475e1d6854b0689475622291d38306038a8e8c3bf06a540c60b4903101a1473e1748fe8a39b16ec8e5c2f52393084417551c78ed61fa43b487990ba616e48e2c6270d010a46048805685130a440358288a38708542e98efea38301440b151bf9f2a1a02723c2a51c8d46f6290853aa3770fac230840c8aab15543c4877ca36b0fac8da51b98a0646de3bc87e8a36b118482e840d0eaa1f928d9c2fb200546c61fc84aea35f174c34151ad85ea41728d5c6d10ee946a6299836f0b95469e197840aa34b18e42a351a38f3245c28d0c2630619467e1fa841aa33b11e48c7519b8f021e5a8ccd1910825465e3db86990c1546563ce86fb1f0d464e0498056a3231d643eb518f87ea10728c6c7530efe14e4316840a894b135c252518b87ea10828acc05122b1462631e879ea30f0cf421045bd8fa21e4c2de518581b2460e331845ca303198c15c441f87e6107a8bfc7b70f3216fa8bec63922f70c7c2a3517987e610728bbc369096545d633180d9057145ce11082f0a2e3174c2de516f8a56171a8b6c2f905c945ae1b484aca2d31b5c3eb5167826612ba8b2c4cf0941458e3b391618eaa10328afc263061545763c987d0a2b711b4206840b01520cbc8acc163073206441e3850885070fd4256427b84f60a0a8a0c4b92281455e0d2819f00e945562c1866ca2a708842e451518fa20a5438882e6a0d741ac336514f84420baa8a6c29505cd452e01f803d228545263e18796a28f0f241c1414d832e05328a2c3b507ba01d28a1c5230b7d45061f684a2a0b7098c174905aa09b007439b903d203e410400481d09c67023c03a4e31a09a0dc20b8c17102de45020b8c1711c6205dc749417182ea05c40bc8e32a2070274881514182e605c472d513f8d561cc2896c345216a009a6f3c24b04ae379a253c3bf02f6111c89684a7034a13a289ec181013a1ef289cc013003601ec89c80e722771af435451398292011289bc52f0b8d012603e8379002a012289ac011068a44ce85a802489c7138c898c3f9095944be0c18136a25b129c09c512b8bfa152c2ef508984164222894c2a501991b7602286dd0335449e34581ac88770374071911f023e10ec25651258a5a071a891c17505520332890c3f909b612b288fc0dd01c6110408f511d82f6054c09b511b80fe00541be80489edf19ac2c846ef849a06cc16f82a90ddd3d867b083a107563d7a7b0cf6f073e3d8288cc25d0519445e19383250c751b8637081d0a0fb0aa483e86c3039d44560f89018a2270fcc20d511182fe0c2a377c6ef0435423e04f908ea21f062403a510d8d4e1d3c1e8510b83160372884c52b0a8d441e12f8286a20b148429e51038a2606b2880c2f106153f260c68fc8a1ff178c03a50fd8ef61a7401550cd8312433287dc19b008e1b7635586dca1f30f0c86e50f78542075287ac2b10c7543ce123854d0bfe177a7e4c26b1f91425684a83cca1e30ed427750ef854e40a2876c29505c143ae2fd85aaa1d30df402350e789fe066a872c3b307c1438e38887d0a1c31ce41a150df8862034a84dc77b2135437613585f6860b0a8418250258d4200aa352d01f0d4a00aa377d0250ddd436e0c480dca1b31c9433d50d7878201d286ac26b0615434e7e6853ca1470a9c80c86c32051428604680328d9302940b386ad0d5240bc36480cd02560a8416e8304871b024c1c68056a13b0a8418650978d42009a848c023204640a2846c26b061942063eb87790a01414604e83e0a0571d143eb50258dca406280dc0eb20513efe072802a9f17037c33182b68fc31a5c0ea46b780721ada3eec01d20351f6e00e902a8fb300fc8504697803e1a5a10bc03d042d1f561d090248fa7094c82847cf807242023e6c09b1f7d039e0b480e68f8b05a484b47bb82d242323d8c39f21391e9e01c90a2804f006401340238032008a014c0190051009600c802480570064015453d8c7e14f2095c03b0255073e00e81ce809300e40244219807a0862096c03b02590d1e00f8346868b007c1a24045807201121adc03f06b50d0e00f83428693007c1a441d3803a074a0ebc01d03ad074600e81d083ab00740ea40d38036034a067c01b019d034600d80d0819b006c0664359807e0d621aec03f06b9011e01c80468f4b0f247c5429d8c860a72207c641081d104e320841288231904208440d8c82103210dc03d0435102e320840a8a7f18fc29f45398c7e14e229dc63f0a751e8e3e287ba8ebb1f143ae47818f8a1e023cfc7d50fa51bd63ea86f48da31f54368477b8f9a)) (q (ReplayFast.packedGroup 6 0x4cf4623535da6ba4d7e2368c50a6bb38244a5535b8a8a187a9acc7c10cd94d5e164892a8da702cc9aa86d308254d560cb814a9c1302cc704535392364d461638904a69f118456b4e09832e14248d5814a84c309841164e079c0e0c44704534d88da1184614534b88c221fa9a4c2c715894d1e5919341164d4d16167896ea6872bfc58193418c7e4cf2423c859058e211a99fc5d7166d4cf6291917ea6770b3c4c75339859e266291cc641016648e299bc2650be94cd68b68ace95872b042bc8ac2a6670b5c4d7533188da2b92997cb3f167a4cb68ae9170a6572adc1638ae4a65305ec0d64045849201121c3c4c9070d1b7603d86dca23f062c88f45558aee155287dc07b21f54876327921ca18707c4861520b803a482a6cac47b1b2944ae1d6912aa0fb094c83e5235897248d28e3c5d3238d4a0616c9280a41f0eb490751f58af247d2874c07f21d147ee04f91faa4070974901521183024842844c09f211144a60ba9128894b0fbc2525165896e459210bc24f042d1f5604487d48f9f003c3e74fc3896e3f0a993c20103814b461ce92d0a64b044c8fb44a9830e12a295fc013257d4a1e0be9286a64715dc8de51e584d247928ddc18d2119440e25f91ba9fd7060488140e78036039a2e1c5c31fd54c861308224a63f4c4402b531d863a108298dc3710652459c11553198aa2425a98bc62d09454c5609984b0a62704cc178531180d6089a987c3c3261b099403a530b82664b52984c7b70e860e0a11acfa304694c1e32886808f671d143d953058e660004899512da25a074a981c0eb0ae1408e8118024a60307fc83452ff877a09942e285f2a12f44b484b5285878606342764d6583664a1207cc33123d903a607c8d6b01d2359297ec09f0136147297dc091047e0a3297cc5d50ba6312297bc6610a5215a297ad2f50afa16244ec52f593be15fc62652f385624bc6296863aa5df025c14752ed85e208ec7ed52eb859e0b6442452e9816646d2973cc470b12275a972c33113994b8e665833119254b862bb8583189947ce62391f318814b7e29f92dd8f5a181a96dc08d00a94b6608180c0a5af082c11d854503854b561fa84aea5a7061c09b5007897a401a806c647201a1a02968c37506b112a61dd84a909d94b3e29983670b8d1b2e15992888be3062418645ef8bde01cc2f845558a4246f42ea8554825b1b2c09652cd88ca11a42358cbca5970a4c7d646cf8aa21b3a964c15500a94b1e25c83ed08154b163a987750a1143ee00990faa3c7478c284505b8542416a961c177258310c406752bf829201ec02350fb829243ea95ec2a90f754aee2948546a573085417b521d8baa154a34dc69b0cd940b604181ed048e1dec816869d0006008a81bc24d206d3656331921c9ac736541bc8d62a56f04cc17641b7897248ca0dac1b7036a18ca95ac735207a3f448208007019d4ace31c863508b14ac629085388ae3094c853456d8ae218d42b652af9b4a05a46d052ad8d7a03328c3c3f3230d4aae3238680a5530da42e352a78552094c81852a580a20e62951c2f9200948360b7920ca5431d4c3ba929f897e140a896c00522594a760c881148d3f004401283350e561a7a94dc4b720954a6634e872f068538061f5840a9acf03d46b340f981f603e40788e00a52f46fc3b94de185f6378294ac7250fd54a4e099815ca52314a42b7528f8e6a0d0a861c0f12185425e34b81d08e5b0bb411646cf84aa0742366d0970e951ac61ce837506b20ccc357c72d0e7d0b7e2ae9212825701b403585f8808b0b7c11880450256000c00586b0808b1b3c36686f10d5e085c00280448d630914358528d82de0294069528b87f64a26195863aa50f040406f5285849a075a941c36109c54a0616a82cd136149fe09e815ea4fb08441aa85cca4f71edc3cc85b8a4f31e643b4527781be0af293ad27524ee203c0588966a4ef02b405988a2a4eb214448980af15fd49ce435857910d149c6324866ca4df0fcc936c6630c7549ae2918538a23b036433183f9095a0c8c22e451787ea144c28b84af223a463a934c17f23c1471e26791c70c5a18a4933c5b924cb407434051c7899e471c92c44038c5a100c29e51b5897e46d2931c369072d498618e8546a4bf14ac10f85c8870f010c3db8743070d4976331845286c70d8c1ca525b8732145420d5259896e133c24e52578ba647b492ac5230efa1e4c2dc502b898240ac3d252538ba214942dc525180a20902927c485231d491629a85aa8f5b1e043d646e18dc2009a775c75b0869398e25f8641248937267318dc906ea370a731c37706f2398a6f0ce5b054e3baa6e5cdcb054e3782840c3c9210149368f18502a4973e54341524985fe470a923c7590815491614b82ff2431490e2e78682a4831e7c3e0923f8c8e19b291ec0a902c148ee23b9178a47319ec36c814ea46f148c29d523588de48ce1f6840ca4631edc34c860485cf085417385bb245f1e6438b522d8f5e1eda743c7b70f0614e26ead15d0b75373e82386828283373c0a08e09028e37526e7cdcf1d0d48ae09390e305c541fe267849e8f4f003c012907f0f4d48a634c87b6a44f0fb4912d1610d2141ae8c8840a9c0b18f48354dcf9c0a05246e741418282050c6d6522384c2078a910d0230199487e12d81ff03c5487606c83f308360c6c22c521b8bae1e7c3f19204a433) (q (ReplayFast.packedGroup 6 0xd947048acb04222f8432182e085a3190c5668261064608441aa8e1120c24cf498b82d11796259c093914d0e2e1e642e08cbf0ada166c2cc936885a3384483083550422190c99e9317159a098419183ed276224d414a93b3131215b42cd859911de0b444c753b38a4a193c9d953b186aa0844321933d280a1a249da53178d124f0a830c21106aa4c5c8308bcf12d6049c8a687190ed645949d85061a62e0844344933906aa4184a02c12722823fcc8a653f78eb21e1298bc68927b12b36132822c959738241b2821106aa2b345658afb12162c0c0939279a62e188c31285bf24f2128a98bc7d122fe1d8c98b4acd86ca38245668e1104220d543208ae1159e241c32087d10ec645040938ac89c234e1c18e8e10a70f0cac9304acfa65a2c7a566c26104220d549a18641159e4cf45668b191226049c8a087690eda1e6438d85c105ca416459682f515824cd633082b6959f2b3c58e8917270e049c3b6871b26694e1e5678b1d122e049c8a0515595f650145814e099c124fdc10883552886190c8aa9387059e51069968ccea2ab510c704836527ee45541679440a897036422a544988da30f2a20c643043a50c4108835528824cb4628544785ea1cb2a22c6390c6a114aa20c32306aa350468c938b1a7e0b2c15f8a2928822eaa9c5c64f0bae1704a22879905ea4e2aa22c5c10f361daca109140a8870d541088e0927ee4dfc9d48ae0a883165c97b543f8baa15f4807543d830604e2a1dc631081950e6317829ca86f02741f25433858e2afa8aad3f71c120c8c108835522aa50cc9bd937f271d50d62c18606a8674e149bf9424a2ab4e649bf9343167a1e7c32387c1273e455422f8471058e115442a80d9158945868bf91610d2150c61de85f4a85f117c22951618c5a45829c1d3831a11458e9f283ed08da458aa16d1c7163150ae8e38b20a853190c99e933aa84f04849aa5425a67a2cc29fbc35f27ed508e17a942182420bb2a0fc5950a524fe2a0ec19702a1506e8b48150a8331d6420854178a4215dc74354159862504e321940ea577165495d5191a3221042a08c641281f3ebc9f25265a7d63324658864f0b82133c932540d98664f943b487990b82312aa05c7ab0c095026292917ea0cf419c8e38ad8a0cf2c7ca018b36966b2c9c59d8b03163a2cd426793e520ce501e32785d50d01501658291c715f9500e9f292790b814ffe9f28c30a7eb4fd466653f786ca38249fb93fea7f74fec2a353f78d160cac194821d07ca01a409c93f6a803027c14753ff863a4f729fec30305714fee337863aa7f319642b453f78c760bb432e830ca7eb175466353f3932e02cc66653f18ba6175c62553ef84a6430a9f6c5d30bae34929f5c5d30bae33229f4c4cf09a2326a9a5c46f26954cfe2e9933e9c130d7c70453e788ce30329f2c3ed24b13fbe1f6925908da3fbc91f53e187da4f848a053e3963a2c9c59e83ed08da49649f0cff108154f7e108937f15c24cf456e53dd847a0e629edc4d719c126b64d682d716554f661678d169c130c741958e0927a7151c708c23d279938261b28e09047a384418e9353a7b64f62708c23d1c621a24062831d043a4f6c03a93531c220d541088643267a4f061678c469c234ddc17683031c220afc5b94e11a672065c05982cf1c22133c68b53538d122b841aa821126fe38c49e0937f043a01d4195832906aa4f4c18193530c754f6e1ed8398a7b349a41765353a6a608449e48197267a197c58c90bd165a133c2eb8ee0a7af133c9eac19724994f4e10e872ca7a32c745938b3d242e2c429e2c08b21354d7616582cf144d238616b88e09c130d94090831d065608f49e2935d279e190c718831d04220d54344933d07320f1c9b78c3726c638229aed3c502424d729e7c547279b185c1cc535d9c620c741cc83c70d12305c9ae9376a78b38c409c817b05d2048418e832b065208441aa93c507321a249e686170a8d4f369bf863b120e4f2e9e4933d0cc62c645918ac1099e065c17d8eb6a7934cf458c8b2316662c340cb9216a78f0b5c4d653c59c620c741aa8b03163a245c59391410eca1dd49e24e3187ae38c29e2c19707320f1c7e153c3859e34329e0d33d16454efe2368412a77b0be43415333a6662cf29ddc0e30239438e581864121c64cd286cd0d906314ee616589f6a76f01bc0d753b5859e2fca9d9d3810b814ec63468cb8a75f0b3c5fc45c18a4a175c2e053ad8ba6160c80653ab85f22fca9d4d32d15c54e3e99e938f0b794e9e82e91b7253d0b8617c82e0a74b1d643e4923ea7474be462753a18ea23e5482e52c588c202cc0cb92c522050b8614a82e0a73f2cec597879f0b064d629cec5d3201d4e163219384a7374cf49968d38a7330b3c6285397a67a4cb46765395857e2e8a974c98f25d233ba9c9c99925d233e29c8c2bb0619455659d8b11165e191c2319154a71f174c598538d8f324e2e3f38682a7130b1c5605387859e33429c2d33d265a0b3c69c53838b0649028a8c64322a22f3a9c0c7a30f2d4dfe31e8641160d4df62ea9204a6f7190c99653798d124dda8d1d33d0f6e468c68f5377859e34aa9bac2cf1a414dce99e8d1ea063006c818537188be19da9b7c2cf19894db61678ccea6d74524938536993e60b446625367a67a1edc8d18cc2a6cb253c2c1894ca6c711b46234e099c124cea9b0c64108da) (ReplayFast.packedGroup 6 0x4d0409c8183063a106c22f8ff326ea4cec1679066a1c7134466a50679a1a4594267819724293fce3cd891327924f2c22e4e09867a0cac9e94be38d1a1a240908355063a106c210845f017e11ec7048b2717c6245a718c2cf1a6d38269bb894b032e0b3c68b9165099e48525f1c19727a12cfe4bc898d238e25fa567c58318a1269e18e89a6959b2b849a08adc941b4e3c9a0863d1665269e20d8421090e02fa3cdc63d0c7e2cca38ac2cf27291706167944288fb2cfc59d863d28490b8606b845485a30d94191821106aa0b44028847d159a17043cd813d02c2057c0c880c30346043c080845505c21c544d38643159e2f8c9968a0c97c72f8c9bd8cd11976507c9324be38c864d9a567d37b1961283665292171975269e1aa91548e2b08441aa8b03179e32e46578ca3134e3e32170c32300a21e6c09e816102be030c080810f08aa068c38a82e10e5a1904028879b027a05840548acd064608441aa8acf141a4cb41f68641177a0a549d98c53283e312a506c641265a340c5f18a0d19b52f86320869122fe2cd63839438959f19049968641267a468c9cb8bf1141b0be48da42e1859e0b823cdc06f04590b863cd864104221a2c1708bf690ab0614185479b8422190442a879a934f0be4506485586aa504ca15479b85c22f8238ac64104220d5438a89a710aa2b3c9d7805106aa1e6c8ad876b00de450493f81210346030c0b0485580a2438c0908854934f1c54320821106aa1a2c99747158e2a1cb6333868e8e2b1904566832304220d5438a8b352752507c833932d16511c56320821106aa4e3c57045c188fa0b442e0872d059e2b3438a864304220d54344942d199d1cb6108835526864e1c34485a1160e0b5c4d345c186ca0b4423e872d059e2b342e08715a70e382430b861926b517061aa82110d1a1c54320872d0b824cf434493611a41170610883551c624e1c344859317ca344c17c85c1245e43b2718c211279924e62eb8d068e5b0144346871504220d543968ad912723fcc59193870b424f1a396c68d0e2a08441aa872d1fe638c49c386890b262caca018b389fe7190499e4e318d122cca396c68916411c5638a82cf0e5a08441aa868917ee34ac17c93e5141b3fcc876472d8d12345a38bc2cb14191c5602883550d121c5c59e8e3110aa01c409e447d85a20d9423e93b1059e1cb423e864304220d5438a936727f6510466847158e5a11f410e821106aa4dcca2693fb0e2a4f0c8ad9171059a237a9e1c643265a34629b9c72d08fa190c10e832304220d54a2983ed22b645c4a28868b26e64cf426793e50ece1dac3b287550fd21dd49e191b308be11bc2308ba111a6512c9cb54538c863842a28c643267a34e2396c72d059e11f238ac05103461c5428a944f863a4a9238ac15f0e2a1472a26c68f27f70ce4194832b27f51cb623e8643043a0d54618944d199e1a2c65c84cf0f3e1f443f1876324b2459431481210e5a0bd4342544d8c8601441aa941328561a2c3e88763228204840af81a328870b3446e542b87da190c028832306aa34ac34887d10eaa1d8c8a0849d0242135c0b08ce30152196c206845f07f6114aa02c4130806102a9d8c36505a211f410e8211229a4ec4a0282cf0d12190c1aa942b285b4cf4662542b86aa456c8a1868906aa4d84a06c68d1a414d861f684cf27ca1d9c3b287550eea4d849e15405a29a084416793cd8d12190c1aa933d1a194ec61b282d10d1211f49d8936d06461a349e653e3824245029e6c68900a20d549e6893926ed4f361f6868906aa34ac26792590ece1dac3b287550fd21dd48d98ba9276a4f0e281840d032202a48e053b588be11bc23088dd289633e29d8c68927b211f29d7d17115c54ea659f942b16551c561d883d90e294e2ea168b30a2b70fb402883550f2e1e6c3aa876b228204840b080a908220cbc95283b122b54d5e32982fb0d05215642a815ea62f0b1c55d5163858e2af28adc16102be030c04e9159833a01d28a8c68d15f92cde0ee856c88fb0874191821106aa11f48a6943115c22cdc345937f27512cde8aa8641159e2cdca0f868e966f1904996938b166d2cd638b941f1669453619c8e0980a24f345ddc32b0a8d1c5e58e871716052b2e3e087c90ea61de48ad48f187ca02740af447d80a208441aa93430c8211f4478933d271e1a24599893913271a34591485185b2214249cc3ed27ca1d9c3b287550eea456a478c3550422190423e83ed043a014434887d10eaa1d8c8a093e502422c9c0b0815f0152455c20883b1065e4a9242ac1a30e330b6442a4717967a2c9c9f1846d27ca458c197876501521dd48ac4715825e01d223ecb1d267a2c62168c3651c122b34130832304220d54565864305a22eec23e9151270e1c54996864312da24e41f682952766264c294941f0b2e15cc4cd88f10cc24d5a38ac643265a15d498b93af024e453438a87170e321f0c3cc876b2282128c66883e907de48fc2e08ca508be33249b4c65f08a54c5ea0f8bbd024e453438b87190f321dac8a085c119914546321933d265a330c4c6940517e111f6566832304220d5423e937b059e346223ec6431c22507c996864317c632c4688940d052a4ecc68183e907d611f466d4e11a67a4cb46854bbb9c122b2c708894b04220d545dd447d88fa418632d845297772eec093914d0e321dac8a091509c23)))) (q (q (ReplayFast.packedGroup 6 0x1d143ac8f950702104c9da84f723662ea2950c2cf15c1134e32085f105a24ea426992a1131e41b44af52a18c82065c950867b01661c9436c935502a2048402082ef04820bd44d752a18c822ccc57b906d8f6e2f861988ac38f0647b24d7c26f0631134e2f882d127520bc425582cf09a51fce29c8fa9247d1fc63ac841289a711b419185fb09a61fc4489935105d60bd43fb93c9274224323f8c5fb09a611b4320822f0bf60d540cb91dd058e2b0455c87f30fe24d04917867b249a478c12883a305ae1c9426a867f07961bf418c47f78cc2114c836845c89a711b432083550656134c48989150af24902269c4d308da19041638ac32481134e11782eb0c760bd4331846d0c82065c9e1803d135e19ec92691e305ae1c9426a84d109a60f2c18c87f7048a1bf24d7caef15e2175c91745f18be21a244d7821122c2305c1aa8be10c860b3ca048cca97c34dfca048b00935f2f844d78c50a307460c92e906d81b2124a4d7c5f117c20b3c59e82d7037626ba5f0c5f117c241b293ac2cf12bd2f86320821127520d548b08be1059e50244ca4be181662f828d3c12123614586294859324c141b62f88323043a08441aa868d0c8250242de916120da173c2c9856d037607828b0c641281216f42e7906d0b264bda836c6410fae1d648bf862d16722c9423691a70e291b4e5979409165917c6108832306aa4db495086d307f24db4321821d04220b4419193a906aa45849a0906d08be114c22a925d0cb617c417681210d1a49d4198867b0fae1b643a2838125d226642368982a5d302cc0a584ff26ed49d664b846d190141b69a086432796196c229848120da4ba460351618da60fe49b6821106464ea41aa916108be114c32d865f0d1a49d469b846d1a3949d63219409059e34ca8b0c64327a2196c229848124ea458462153d19c62190c8bf87d70c5a1d6420680b328511b4e9b6821106460d5436992a1a5424d049b7c2cf0d12333a950c6431982502465f917f0b7a147c2e7936f0b3316649fc46d38d121b4a8c8c4d12542440a369d36d0c86084416893a906aa1b4c9a093cb279a266464b8cf901660cc41f59190a79b118c61253cba682190c99c80b3059e325c974c33123311b4e9b6821d05a24ea41aa868d0da54b161f592248da738c432182110da64e4c690846119dd1b4e10894290da60484167944725d11b4e1678c8d1a4233bc96286d306fa48e29b6c68926d94f26484890d066238029d9c64127662c9c48b8b11032e11849d853b38c824cf45918b0d08c24eca9e3d3c70aea49029e3c5bd22fe4cf42e7851f0a4a2cb432f8568a78719049c993b3a67a244c5918b0d032e4ec6268924ca6db0d549ef52e9a5d233149a0936ca72711b42318ce3267a337a974d2e9272634aa974c643267a4ba469053af96664d0459e53a982664e7e19484ae85a30b449899366a7370b3c5bb5397857e2dda9c7c2cb142d4e2e15f8b90936326c41618ac6a70f04e417844a1824212829c2c2cf1a094e0e2318970a6f70c0c1755367a6ce0b449bac2eb030a0bc29b3c2d126ce0bc29b9c6470c9e34ca9b3c36502714d6e16588f2a6a7246c9eb8b20a68f0bc4175818502714cfe14081c4a6770e2c30e8240a65f148c93dcfcd0a7548be291927aa42f01a409c43898712468e1fb841aa33719642b9515b832e064c4624e1196a20b1c623410f821e0144566831d06560fdc21080b924b6384424886710c75419e34484909c23043c0288acd063a0fdc92d8479032a1a3a704d19b26450656028821d063a4a941d883db00ea04bc9a9815e821f0fdc087833d032a08f492d4b3fa67e403a0cac10f032a382434747158c7a45fc348851f0c4e1f0c2a385750cd906561fb833d167e106a087c21106aa0654087868d0d16419a13dc4d70939043e1fb810f04f61a3a23ec58315c509ee1b283f7021e06541088355159a19c431d851f04f6190c8bf427ba68e4d049c54195832a11f41b2821106aa1c54708868b159a117c13d864305da0bd41678d1719f2402e32884d72095384638a868f159a0fdc59fc48726752b361fb85c0941b167433b471587ee1a34566419588fa0d941fb82110b82117c23d847908ee043c17682f506aa06549a08a0d167e190c9cd8e1123464cb426788d3200a46dc805419586aa09ec321819522b6190c90b82ed05ea1c528adcd2922b6347238ac4cf209106564cc8d171a5623742678195249909ee3cd932f0c8e4e7a087c36508fa1a2456685c126b60d541089341245e0874248831d06be10840878105022209ec0c783030e294d862398884a45f1e6c9e48912959b0d94344847d043a08441aa8acd0b82117c167922e84f701d413d804f07b602829adc47b267702fc98e526580e20c32917c9991a2e34ac0cb9447099e140c3ba87730eca3e5492c86290d092f8e0cb8812934f0b6445f43e78a060f9c336447d87ee0d945f185c108fa0cf42108139017e01a4038848507ca4f7223ec3650b823fcc5f1821106aa11f44d3848320cf4e1450649a797c6269c34745c1863a106a23ec9a717c60d94090832304220d54347847d20ce12142e05217a70634528adcacf2481419e20d83890a3911f623e879b265e2c7459787d7159e1dac92084a508be2c44163925d15892f8e1b282e9042238245f18ff382f604e25f1c68d0d120484191835517c6) (q (ReplayFast.packedGroup 6 0x3fbc91f8b1b26221f029b3c3ed20d545368a69366a6df0cc48c64b3783ba4cd255ec0af06460d5455e8b3726dd4e7e25c9410966f12e432082cf166e4e7a9b7c32306aa4dbc25f9384a6df1904167939f245e4cbc9d985cf0bae15d468982bf0ada07745c84abda75e2af4320941116462cde291917f0fa208443b1936e957b4ebc3208b19162e2c842369241245e15d42bc8587058e173c58d89ab166e2af29d9c2cb141d4ebe25c84bf162d4ea625c84c5097e31c25f0cbe10ead4e9e09082eea74311b45c9539f8c823484a078d0ca72f023c029539385e24dec09c53918cb618ea9c7c0431b954dbe9f182f0a68708448a147f18fe21e1299cc4d10d0145268a485b8a63f12fc493492d859e24b298dc2cd114d4c5e16688a2935f173c3eb87790cf61c942849241249a0f1c2ba867f135e187a988c7950bb14b1633082baa51319049628b7aa47313449d3509b8c620a72836c3f924b902be1b280aea0d719048354bbb808208e257bc7930bb12ae617a904a947f04cc9898fd905d928e6a1d829c9457198c06c845687b70f6c03a4917a3961a0a418c2f505d51d16142827d00e90e0e7f382b686ff175c59242d181b2077433182ba815f0dfc98980af05a20e0c057837f05a2132457382cf15710b4698984c5098e242498984c7098a0b3c48b40af86fe4c4c05782d10707242c167868912dd0b4605782d126de2c0a168c2d126da02bc16889511456190c1aa8a390fae1d1433d86fb147e48bc99785cf0aea2ae4021838304720f1c4184ab98d12318251fc689198928e63448a7e94571a245834951859e2b52418c26f0c3d02be1bf931305a202bc41889510d124ce24a8c2d126da25424c9c4ab13292546168837f262602bc41882cf122e084c344898e922f1a244af4831a6da245c4848213122502be0578ae1059e1a2462847f586524a223cecc9309571edc1c2c7990bb10e062c9856d0c3e4bdc98040af815e0dfc16882cf0702190433d86d901661a3434482f1024248e4021935519090e06320867b0db202cc346868905e2509c551414d88c611b466f40af8c820dfc168814d015e19ec34486d90d1a2bdc51f82f11656010c3ce40af8c820c8c057867b0fae1b643a2864106aa0bc409084ab0d1a0e040218385029e0cbc20392410aea2eea1c0caed08da0b1c1c08ab8815f1904191867b0fae1b643bc80ae8bb314942eb85b8815f0bc409084ab0d1a28dc23681970a064d5416384d1015e28ac5199185106105360a682d10c820d543eb87450d122ccc57b8a3f0662010c1c2414d86fe0b440a645bd8d0640742dc414d92a20534109c64120d905364a88355064616f401e8641145e084c91785d90c8219ec36c87f50bf61a341788aed024211b40cb924d23c613540a6807f213525463208aef1472010c33d86d90d1a0bc4591879d824205322dec641262e264a1bfc2d106aa08449b685bd26224d0c3ce837f12d51e7698f8fe726350dfe47e895112ce450c3cb879d0f021bec8f6837f046d4d0e2648bfaa62316f434484c5097e4c443468c84a6230b442de931f098a12fc26382cf26214c6e98d813323de057c0398071095e05841768637250e4e42988c909272e2bb22dec2d126da4c449a18ad526de0b3c3218fe704220c8c1aa86890b794d0e98882d126da08449a186432726190c1088355271d4d0e1aa82d104224db49889342a72729ec9d08c5ca71f4d0462c93a114ed4c46168936d263e3f9c108832306aa1a2498893930c8216f44cc8c971a6e04cc0b08331095e02a43eb83e9283116f699e917f0b7a263c28f85250b9e04cc9c78d32a72f04cc0b0815f0346030a9c9d31105a24db498f8fe704220b3c320832306aa4e5c48b813302c21f5c257939301521d641f4840ca72f19042de917f267a173c28f89130da604cc9c7c5730c6e12ba988c2d1272e1a2409f80c50c824db4108832306aa4e3c9888ab32742325a988d31104220d543448641267a5032988c19709e60d541088641267a02cc09f931f26224e7c99486891b4a2aac0218c8ca71f19049d7938f267a16f48bf86d30b9e147c2cc53a180863e8e7d18236a72f0b449b682cf272d4e4e320835523621a349c9539786aa0c8c10893170c82264c9c7c641271d264e99e8992a62f04fc1678641262e4e3e51d8b2f15e60cc402187d70e8a0e129b6c32b063a4d6e2a385a103814c5e167846d0c824f1c27982cf27650b461b282d0a4eb49d498b89510982259298bc4c30992315a93ac4c5097e131c4aa42d1a7520b443449275262e4d164b784c918c14c5e98b82cf12154c5e26482cf15cd49d634484c5098e49d448442d18d120b428a8c5f1272e2c1a2f8c2cf262d0b469d482d10be24d1448545f185a217c48a88643059e19ec269868d19794d4617d8b6ca2a34dfc33d84d322a12cf659e829ca5d30afc5cd484b8af249c2168c68d10960b440dd8ae9935a0b3c9c748e1861a0baa425d3a909e60b4442581bb11c24d6c48d48e183760b3c470484b8be2190433d84d38db21c940cb82f105d6048417a814d0632010413782408703065c36b877926aa140c05784d11096461457442d185a20e042698d2b059e2c9a59ec6310821134e32084d31a4241b464244d3859e1904591906d15d90e0632082d106464ea41aa84d3254234dc59e8c97133202cc19887d70fa2) (ReplayFast.packedGroup 6 0x12dc191835526da1e6c9a9879f0fa2117c3f1876323663e3424e8ac7162a0fa492e4195861206549ca545b817212429cac309015e1b4c1c283f72729512e17d8b9087070e0c17548319062485a9cac64306aa419c9b693950a464f5434887d10ec64e2c974944b0da9515626791b2a7ab4e2c25b92e8a72b343469088531746133c99ec65328d5485e90b84b7281a349a90bd40d1a250bce6868d2105e634ca429cd0d096e3482184c0af0da60e141aa942f10a60c240879393285e190c3e8876327164ba4267925922ca18a409089af20950c261fb942f0c861e7c3ba933d063a50bc20d938b25d20c241cc905300a601ac90b94548613117c1e38308a67b0d54a17945a90a70e14369942f015e214c08783f727264e5418e84212726106c22f942f06aa4cf405f847b2716190ca2893fb132a4f54693545189ae133c673542fa85e341425e8986a85f12dc261897c90a7190c369838506460d549b68d0d1a42263c25b84cf032e1e7c3e8924d0fc61d8c22f91b324b23e345d183e924ba33ba38acaed09762c5a369c68d059e0e14a2e831d06560ca41b883bd00e60c8c05783550da61c54566842108be02e42508853270f47749e591618cbe124238ac52306e201c431e835528b24c72369c2cf070a517418e832b06520dc41de83b1064602bc3698acd0842117c05c88510c8e0d541c085470aea19b43e087950bb2214a369c0af070a0b3ca2e837106520c74a288071270e0c74194832306aa1b4c8b0942e8da7084431e83550da608441aa841b08be1c52a28d4250836108405c94510921214e16c8852a8bf3ebc92c545da8ba517c0cac051063a0e640ca933aa8bf02bc1c2945d059e1a34a2c810f2726517a4d4c2d713515176057946928b92b0631e8b1916462b04267864728d70bec8255469863a0ca421080b925d5519e210946582ae3f6a833d0671fb60fdc18e839902ae1082833c31d07120ca4195842124de02e48335463963212dc591545d859e5174a2f5461858e3e22a2fc2c7156d51761aa82cf070a1a34a2c832326da50bca2dd34104224e4aa17c63d28b21f443b18b1912262c8c26792591f1a4e240cb83e9161a198ca17924ca8b3516448884bd162d516625b84c3121d515e5c984b71711515618682eca89718c492c54479f5219b2a20c6310da94c769c3821122fd337e09089af85ea0bba4c9c37100e6089c0389386922b135c66f46d58e0e1e0414e94470a7917061fa85c0870b02bc1fa84af02424c2c1aa89af122a0d9434694410daa246c5959161263a0e1459c46d586aa190c8b0899322c2190c1aa8af722d24c721c2c3850da924560578915059e512aa29cadb0986241aa16c5290b26151a48ac9af285a0b3c05783f526161a34488832306aa458448a93fb281a134417d890d120a514492e542d859e02bc1fa84af0d1a18f44d781212859514623d92eaa85b1f5c3e886d70f260d5498e85d922c22c9298ed35501524c724d7c0af261626bca16894ea8831a34a1d542d935e50b434684c3187d50b6057930b135e253c05783f5261612bc34689af288230fc1fa84af024250b2a20c1210d1a510448d8b330f362cac34887d7032e1e0436b814b01521084a26c32f23d926be4d782cf015e512e98589070986512a4d7c2cf015e4c2c48380af135e512e3468ada935f18f43eb86d707ea12bc0908355032e4d54054841d08be2b744d7922ea88f0cbc0548420a8832cac261891aa857117ca15543ba876257c2608986a87713242618c84a85b190c3eb87790dae1a443c0819726aa02a4056841d0842117c197850309a247b446a847b19dd50a6a1484c10986255aa15c0a9231d50a663e84c912fd509e3308fc4a84b509457684c91221509626084c3121126b6a119004815f1a244d680af199e26b40579419859e2c0aa09ccad0976316aa06c5d70bb2407490240af8d1202baa04c4d727f5500e32e863aa6d729cc25b8a7492c7258c25b84bd12c9258e65484c312c54cf629485930fef0ce42a342f3899e4fea057c68d135a0bcc05787f69fbb3f7491f47f78c860c8c1aa82cf196632f426784b727f61f5c3e88ccb0ed63e547c692592366329c1f487f716ed453615f8b6c85e71a3417944a18bb215e49b542f3815e26b457d8afd096e133c17984a1229a4db2250c32306aa0dc41d883bd07024fec58042f3935a2bf40578afb099e2c1c32384b726fe0d5457f904b267a1f5c17a82110ed6128417953fb8bb240747f753e3857e2e32923d2470f094f7e1f693dd87d633729e1c4c727854f6625c84c518e54f5e25c84c515d54f4e1608b5e91c3477447053cb8ad215cc2cd81e0935b1a244d6535d8662301a4d6c68d135a02bc9ae539f8a3e151a9aec35526b914de29b8faca6bb4f449ae93cb273e4dda9aed3d916394cce9ae9332a7a312e425f8d00a797504459353c9866241aa9e3c2cf165d26b634489aca78712e425f8976a76b1f8c7f749ad8d1a26b255ec2d9109926b655e89ad26d94ece10882f0a6230c4c28149ad957a1904057832306aa26b416793111a0a12e48a6837107620ef41c08af78fa22bdc69353118c8202bc1918355097e45341b883b1077a0e0461a83ed27ca133c3b587e91fde3ec46494fef8bae193c34049ad957a02bc1918355275e45341b883b1077a0cac1c092610aea168457289ad08da))) (q (ReplayFast.packedGroup 6 0x2d8224ed30b0646190c1aa849d151e2a8438f8a6906520cac25d8acd0f6e1f4434784790f323e543b194030b791c7e19e868f22864aec5419409153916f68b8876904220bd49d3871e893b0d54985849d0b7a190c3e8876306460afc3479143132e2e1c5bd827b87de09ea4cbc6430f6e1f447ca879906aa49e4480c2f50ed116f632187d10ec61edc3cc8d030bb2349429485bd057e2e622dec66124de18ec67283e904f512761918355093a16f434746f78ba6194434145bda61616f437b80b911c30afc16688668e3f0bec5c384a516f51bde1aa82bf170e12ec5b0833d230e4aec5bd9409172916f632e871f07060c8c1aa82f5060250c4a0f86f70e0e0a74317862b0ba616f23cbc48711c11bde3cb86f724a602e4391c2cd118d1c7e32e838304e60c8c1aa82f5060250c4a0f872306321c8438f87951f2a1da62e985b90c4e1a0a391c0a904e606440ae81630242010411c86f30ec61e4c9298cff01ee12944638ff919c11bde13986f70e463e1c11c821100820bac0b182f503220c6224ed30b1a0612ec641833d0d1e4aec69293fb09ae450c67240ad893a1e6c3b480ad21b246b44cb8355097e190c3e8876327ca2a5448080b30d221d548818a890fae1b5c90b49978f3602b43b4849d21b246b41aa89970c8612fc3db86f91f0e08441788643097e1f5c36b8121129602cc3ce51ad8c8634a44c18d1d235a131c0598d2b0d221c1c3c08755053a4c8c31786311a4614ec20693098aea4c2286cc643199a32e453d896b1982130c34887812646331c2618643032e09cc15f90d916e64ee498ec2f5166d48f632186910f6e1c1c37c829d046e010491e5313890246fe2ce8fc6893b28fc0568769187612741aa91be9f1b15d433b449d8f36190c6668cc126260d541918c07195e1a443e887d7099e1e047ca87630ef2440424e8f8d07d218b43148ca30a761a0432f84530bfa117c280531394f61e6c666813323de4c4c651821105da0bd482e87e30dea3e1a984c45f1f8d485e8d880b3263946fe25f9414932f190c4cb91bea137168c33b4769863a485c05686430f360d543b48c3b267e4c24627909b21c6190c3cf87ab0fae1b5c348875506464d4c0599103032e1e740a8812123622a240218c6aa6a724044cc895b04e60f2430485cf0baa507c4c8509ba1c611b484d5309a1c6333453d8c5d12d60f240219308a6830b3446d519188c2464299fc3650ed14cee1398608932f12fc32193f3132e1a443eb87550dae440c67b91b1263b04843ce509b8c86426a90bca3f0ed31e6c05692170ed149e632e8382a42f190c1aa868f257646fc60386430fa23e543b193ff220332bc8808cc6a37f301c666940f1a29301e25f84b7195d1da63218355197234049e887d10ec64504179c1211fb502b6179930b07ea12bc090879b059e301c61d8769065e252c26180ad1a8234dc5678fcea05714fc3bf87ab1f21301e3cd864306aa30ec3b4832f067a313c8158c068ed30bcc1fa930b095e30ec1fa8769084202a409086430fae1b5c3ce894aa35b199c9bb50e3898613044ad509ba48215d42be85470a523122179d09b065e1e6c16790e306460d5461d91ad237e0bcc61884b70c86517c348862d07de1e0429e8ceaa37f350469b8d17159e12dc7e7509b987646b42108c3101520d5425b86430d221f443838763213546b61aa8c3107d2190c25b945ea1c70c7487151ab8fa2467632785d509a246fa880c4cf280d438e61d90e30646190c8808d151a2e4aec68787d10c9e17547ca868109a233648a1c3f305e5440687183f7084202a432187d10ec61a4438383552137426c92c50e3896e30c2833cc4f0b06310a830c79b0d1d31de0a9813896d302e438c499381ba117248dc4c1096e31da470c0b9084520c67ca91ac8f371a243cd40ad8986190c3eb86d70f3a50ac26186430fae1b5c0cb879d249a02a405684d1231e467424388b48f3b130c9aa479b821e4e6457047698986252a087c689021d1b4e26790e2870b130425b8c7287030bec82e430980660472179c47920c1065626893fa821f1a341c2810f063a0cac1948371077a01cc369832306aa06545908b2b099e4fec59c942d23ba4f2c5998ac70cbe2c547c687690ed61e643f491432396400a0cac3850da6043c36a831d06560ca41b883bd00e60c8c0578355032a0bcc566842101720e041848211270e190c9a0917f0a4a34ca184d33f06111b5636a84bb096e321236acd05098231ea1c0c071077a0ec403680b9035e0d541c085470c32124436a8309042208f40af812124de49e49c5430980e201cc120830902ae440236ad21705f649bc9c584bb16d10c26120815705dd0bce3698385021e0dc4038942f063a0ca40578355084202a43218691166a4c720cac385021e1b4c057819506520c7421080b926da0dc4039822706560ef4038806d06460d5418482f300ae06bc0af812111c2190c3e887630d22148c3ce86d50c620b347ce88c285e7190c6468d0d1a420bcc26791dd27963ec432f83ef19dd0c26194822706aa4f548ee8830832b0e144c9810f8da60e140ca8b21165612dc0578309021e4ceca27933b1642133c25b891b07ee0c740cb841b08420e6422f80a90082140c8d5815086131b4c0ca8b2b070a02bc1848b2b1642133c25b936d0f361e7c3f191b320ce2b1a184cb21099e) (q (ReplayFast.packedGroup 6 0x30fa880d1011999517625f84b91a09265e3478339132d4cc656d933115a9516e239846f1835510e9758ae5059a2232679c2bf19e550ae165882e908f46b442349979fb602b4099812f132e13b425483b5071d265e0578997071d505616589dea3e347c491f43bb877613ba9f3c3eb20d54d36a0a934d27ce306a9dfc4bf277d4f8625c93e09ef33de476d84fb1f014b36a0a934d26aa22ac9668ca6a82b3044a0a8c3ea83f12dc659541588c6307aa07c3e5071d02b619d80aca81318f416953ff95ca4fce2338ad6a7db14942e885ba958f21641628ac6a7cb2eec1cc53d58836516c21040ad947e02b29e9c56f0ad2076c2fa53cb817a0a7a892c84908d22b5a056d12501594d6e26884cf161144961fb841b109f19d492940ad8d1e02b49ad83f3084202f47fc9125109e14b42a385750b420fcc21080bd24de106c22f89b10c7a2bac920484f909e2caa892c421017a4db489253a795ea2c7c1698b3a909f0b6442753958322058a840d08105da05fc0ae535ba6b61a3a9bbd1d302294d6e9bb84910836108c31c80bd26b54dde2739377015a02e4211842108be18e42a38575272a3fd45758ae5273318f49204aeb898212dc57553959fea2b6a9bbd1250f3602f41948420a6ab11cc233887ea42f220c2358c1ea35b0b3c15f82cd10e146963e8876320f6128c45a8357111d42060ae8161011e06ba7f2c4c1096e2d7a679c2cb1389339e12c8226953b2e1c38f8b610fa21d8c7ce40ad947e02b24d7c4c1210113ae2e992aa815b0cec05642d386ae18ba056c0ad19ce13ac273842517223f944d78a9d19e60b4c9aa8d1899e7485c8d64ce186ae471a54ec9af015a190c16791a5153926be7f28ce7015a13ac61589af19c233ca7f2cce709ce2e440569377059e46b468b44eb867a3f9489284ea8d2b006c34a4ce78676339a9c5c8c31ff233729c3c3c9186545968b291c6a70b0c4c82542d397fe130432187d11f2a0b4c95585d318650b4e268938509a2190c26087d11f2a1edc34c864705a64c442e983c90c121a0c18a91e2a62323047fc8cdaa42f133c25b86470c8618bc3eb904b06ae1de490b9310a70b11cc4408ff918394de629285d7239a481290bc46708e62ff47fc887a99cf339c1679216a6ab190c9aa85d3270a2e446318a8109824de299dd33b0f6d4e1632186d5153231ec9bcc7b707924cee34c933aa6ab345c48d8b910fa233647ca84d1280e4aec68752178c8602b454e8299242e1a3a9a9c57524a714b42a352178a5a151c2d181c0953b50b434491251a261b5468b85250bae486c3db82f50f322a72673c2cf19ce02b48d6d1a5099e12dc32187b70fa21f5c3cc8f950ec61de48d692170c5e3fbc1ab92530ba61a043438627267f18a417a85bb1f324cb610893a6a4a7326495d8c90a42f12dc32187d70ef21f443b18f95099e485ca03925307921414280845f01fa106c21186370172237446b93078b2a19da929cc972576323a90bcd41172233dc8e4d07b284641728d6cfe5072e0f1c280845f28ca108a8d2c4cf096e190ca168689224a1f447ca91a50c5e3fbc1ab8c92a34b12dc32187d10ec6133c69e864f20960bd4176812120f633e47fc9442a30f318c7fc8890a2cb0d5c52951438cc2077429485970ad544967f283970c2e151c31c946699cf339c615500d857e2e1a673c33b187633844d780ad19ce33ce3218cf30ba640343db87d10f323e543b182ef190a2e446328fab89ae4c1a177c5d306ae3eac3b485b904220bd431682ef02423e7286cd35716c140362e984bb0daa2e4463284d718ca194434087e70d3229a413986070aea0afc1668b6111263a7e32e84870ced33ce6418d2d06ae12ec5c887d119ca1d8c13d4ce78c863f941cb83c71d3e174c7ed8157230e33cc806865119cd41861db83e4a01b10848c3863928a2151c2ba8fe09d3f34b45c892bb19ca17bc9f68d2509ae4fec7f787e30f3e126474f815719e7108c210867523491ece3d9860492030d5c25d932d0f6e1f4410887991f2a24041754ce1935e1cb25c8c3f308f2106a4d7c689135e4e1254ed1c90b7526be05689af26f21a2454e8357059e321257bcf951fdd2abe16792e8953b1a2432182cf0daa2bdc19d942c935f0a6419e8fe5132f185c8928546815b02b424ec3bb071312a427682c1831a0bb2056c2990159065617a9278815b02b43cd835526160c8c24e82c120c2450c1c48371077a507c4cb8a81032a2a4a4cbc4cf238e4fec55742c1893a4c2c19180ad0c861e6c1aa89970582450c1c48371077a507c31789af09821edc3e887991f2a17646888b8b19ae174c3299338935f318c0ca8c7487130cf419585470cea0e242119465073118be25b89ae85831e6c056849d132e4c2c321835505821edc33d87990e1226bc54e85d30b7218bc194831d084202a414e49af8fa21d8c3db8799099e459492c81210c5a18a42df904b042226ba160c4c1096e2a7416093d30da90b066708ff905822e44169886499c30cac19e85470aea174c67082c1858230d2670cb9116f22b36268846720192a765c782c11a31265e98583230c860d54347914324f20bd41809431283e265c3db87d10f323e54a06905d0ed233ca4cbc4b709820c8ca0f914306aa503466b8c751a22134419e832b0ba609cc2a38f330b460a2224ec0ad0f36127238fcb870976) (ReplayFast.packedGroup 6 0x315c3b387e5135a41fa62bc75522a9167e1aa832f071d0dfe05880ad18aa167c97c8cbd197232a462b863d06ae1f443b1879327523f6c65b812106fe129464e52f98b3e02c44cb937125f230ea9b8cd0505b2400445d52f98b3e02b462a864118023fc63e88fdb0ec60484a36459f815a02c42cf8ff0964f332c2c98cd08b3f2c9c2ba80ad18aa02c4320859f26be4be49208d16a5f34d7c97c87c1247e31422cfc0b1132e2eec59380ad18aa02c42cf52f98eca51e22cfc5750b3e302c323846d1c092c9e05680b1164e3fc66078ff1182d4bc6323938524993fc65fd940918352c9e05680b1132e3f6c0908c55164e4d7c61883ed1fe24556317840c964f2c9c0588997177730d416c900111012c9e05680b11fb6048462a84cf20fe1dac3f48fef22fa2c9c6058c05058e476c5a34b2798aa167e1ab941086ff14a432f83fb0c750bbe5ff8a5918664e1c7d840b1a2aa167c2ca8575016202b41778bbb164e2bf451b8b2906fe19049d7922984e648b25ddcad5097e19045168ae324522eea177d15505de19bc14f85410a8a3f6c0ab863b06520e5a8aac2ef22030ce49294fb18ba64cea5b8c4bf0c822a7e7ed84cf02423ebca3a42ef85de02b462a8a9f18ae31c45b8864107da3f6c63287d10242135c680c763093d2a7e05682ef17f60bbc5ff80ad18aa0bbc54f4b8b8332493254fc64101622b4c267900116e21e7c9a5887b0eea066494f42ef815a2dc41778c11185619041f68c3b183e135c7d842ef815a0bbc54f8c1706ae471c3448c18953f02b41b98c551fb604841778641153d2dc61fd8b8a85df02b46078373015a02c4177900118aa2dc25c5c65b25e12dc6320888108de06648f18689270d18be054829e85df0dcc62a862f164e2bf458b86410fa23e543b1879305de1a24594462f95b218bc58183570d124552317cae106ae190431740b1853202c254fc7d10ec641fa523c4d1280d282e1e48c188fef32c41398a72816328fc50580b1015a340454f8b7122021fdc62a864317164be42e9879f0fc61eac9ab8a4716be09cc9c38608a5f30afc5c74b8b8c861f5c3b5879f0fc60bcc97c4b71953e34040589371015a3f6c0908b7128fe190c3e88793057e4ea45c54b718c8612dc3cf87d70fc61dac25b84cf20fe3fbc9f5935716e14dc66808a0b016251bc7ed81210c8602b4a2a947f0fa21e4ca40852d0cba151ca01832f07d24dc48355481a75232b2a3fc0ad097e303aa2ac4b7099e1f5c3b5852d093e0fa4a0152f98c5e41fc267835723662d6a680ca0b016251bc0568d0122020bcc97c5101a20251ba9f1d1170add4406294917d28051fde29487f69a031a243218fdb024202b4603879f0fae1f8c3b58d0122014be63218c070fae1dac3cf87e3234241fc9f151a1995e51545b94a0b947e282a86cc2f123420bb27cec64f18450c260bf8308941751bc7ce85950b46167c2ba80b1015a0bcc32190d9097e1f5c3b58a0b097e41fc52c4a0b8c86282a5ddc27325f2181a505c4bf0fa21e4c3eb876b0f3e1eac9d4907f1a22282c2e98bbaa1b3190c86c879f0f5651fc53e899f27d609d4303547f8fa21e4c3cf87ab27524fac66492cb84e6181a86cc4b7059627ba7ceca3f016202b4a3785a327720bcc32184bf0fae1dac25f8d01a0fe30c2671cc5719760bbc6544c83898a320a5ddc2710c0d2a7e344946e816302c47ed45b58f56175430340b182660484321946f015a02c462a879f0fae1f443f1876b0f2630ec54f85b51856190c1f68f9d275231fc54ed1db0cfb16548be45b5a01a190c3eb876b0f3e1f8c1f691411f3a127c54e90d90cfa16d25cbc25905d52a7e6548c571f3a0d5c177862d07de176465d85b9193a32dc2e78529069e1662058c1330c8651bc344948328fe2a7c3cf87e3172e174c0588bbb26ae2e1a5ddc5d30c861f5c3b5867b0df61e7c3f187ab024245041aa935717762922058c689153e2e5c32187d70ed61a443aa879f0f5604842e9948107da45041aa80b10cba14b42a3832f26e24d9a5ddc273177502c62ba85a30cea181c30283c7071e0e54197815702aa4284208811f01622094138883e972f190c09987d70ed61e7c3f181211a060fb48a0849f09ae33945cb8b990ca64d5c2dac5b525952e5e29683fb28052a7e34481330242190c6808a9f1a520fb429682730f3e19ec3eb87ab0df61dac251849f06aa135c671865b1776173c2ea8d2305960afc2ca856b142607745cb4bbb8c120f1c5dd8394a90751fc25c9481826630aa8e6c7ab0f521e547ca86810d0e189c8e6547f815a30428b8c7ab0f521e547ca917123961da2a3ec4c1097e2b9aa3dc5d328ef1e7c3f18680a8df28fc4cb49ab8fc61a1a426d3a905ae0b6458d89ab109a19840ee82b720120bd49ad9048a7af0bc47f39008801b00343948334a753486c2eb8525239931569d48c54932f02b4a37899728ee2b6c9bf93d70fae1dac56c947985e641faa3bc0ad15a951be4cb82cf28dd51d61f68f98a8df02b4a3786d50c8630fca38d4711fb551ce0ae8161011e015aa38c7d70ed6048483f8c34a8df190c6598cbd199e0b4c630546d87da3e7262ad46d098212dc62a546d98ae12ec6544ff19fe241fa8edc52923b551a65fd84c1182141fe1f6907ea8cf30542c089cea8bf517c44649a3858e0b5c4d154658c9a19245b8545f88de))))) (q (q (q (ReplayFast.packedGroup 6 0x27e422f8a0c971b18fc32d84251a2a1c5c58f82cd11824c44240948514ad1c5e32d8fff290a1f443c993a91a22445c94583fb1f8a14c419642358c7e13f438b84b7046a2e343e88763263651e453d4b8d8e2e2c0e25b863f0f3e1f443f187630f262e3211ac717099e12dc11a863f09fa28fc3cf867b0fa21f8c37d87630f26501c5c690811ff22c0c83f812127663e1a8d0c65b27ad2c0e32d8cc71606468480481dd2771420625b87d10ec613f498d947921014c6e32d9234a1034c6c5814b8d899e148c2e98687267e1a0238bca3f14b208d431f84fd0cb628fc139908109023fe499684bf0f6e4a7c3c18b1d057e4c8c5c68d0f2012077438b532d95f632bc2e986770aea181ca4087aaa10308d427e8a3f210212fc9a1929f8c7e174c94ac391245d420632d9081246b3f145c85081913e0b3457d46b1802a1ac211ac4fd147e40047ff8faf096e133c11a8a55252a21040cc846f253e1dd43a98765246a41fc054812121014a5627e8fff147e40047d7823514aa18fc29185d319b508d625b90010c7e1e7c33d87d10e421bec3b191cb0322066494a823520fd4a5625b88a70722471a7d7ca590c7e303c25f879f0cf61c8437d91cb0332220266dc4cf096e1e7c3e887e30ec61e4c343907f0b760bd4996439186aa09cc31f867b0df608e40208f870f6e1e0c8f685b7065e0e4499d423582420bc40af8211008208d2545c79f0cf61c8437d91ca94af3e3499744fd9fb604843448a3f015a13f43698a571a1633b4328907b0ed61fa48d98685032a2e8252bc4fd015a28fc3448fdb0242295c8008a8b096e02b43698cdb19d62c342e9864328ae1e7c93c87e32965336e25b865120f61dac3f487d70d02190c2e98b2e951702b43698a911a12335458c82730ba6194432194570d0249e43f187eb239a0bd4a45879e94af1b4c54584b714ae2e0431086251f321dac3f491b30d021a142e98b8f85ea49e45cf4a8b8da62a4445e8d0919aa06642e986510d021f8ca5387ea8a0f0b3458c44fd9fb604843448a3f0c7e141c27e94a1148a12dc7d784b720f641fc7cc8ca507d2525a522d4a1200218fc58f8d1519b6148c32882bf171e49e417a904b20ba52143f187970efe0cbc29e44fd8c7e13f48608a59096e52bc54485d3208e291227ec63f09fa12dc267879f0fa21f8c3b1907b20fe3e641f48629292e1a042e98ca289fb09cc94a84bf296a30c427e86510ca6326c54594b0a96b134460e52958c7e1e7c3f19295236652c6a588cd916f2174c93c94b385ea1a1aa58c65120ba1a0417a85d324f22e3294ac63f0f6e1be43c1827309a233642e9823923da48bc99d921580820cbc1aa839095171e5c3f1832f0efe47b2283cfdb02421a2451f92952182141c5458a97108641ec25b819908d24852283d0c114ae12dc41e8a81152a066423486510a46174c27e86810fc61fa43bf87790a0e180c29d4a57a18252aca578a56948b46cc3438195148952be328907b0ed61fa48d9905d0d020bd42e994ada4f2292aa55d0c1107a2a0454a819908d219442e99297a52e140a94ac63f1fb6048451f8689170612dc94a948511824f2c1668b1ea52b12dc13987b52956336445685d309fa06643298b7924f20bd43439295063152ae3da8273096e1944a55934309fb12dc2e986810fce1fac34c87250c1213f418c82f505f649e45a654aba9524f2c60354a984e6174c8e686810c121f8c3f584fd294f1bd439291ca8f6b09cc25b84d109ea33642e986090f561ed437a872529492e0e3cf87d10fc61d8c5c094a12366529c83d8f99170618a455ccab924f1529e4608cdb29470664234924ca943133c2688cda97031f443b1879f0fc61c843db86f9294a46cc45f907b1f3218a4825868105ea174c93c8b80917f1e7c3f187210f6e1be4a5188ad294222faa52d493294706648e554a18ca2174c34051cb84e60c648e58f86a93f174c3289476a8af190c369949f28ae1e7c82587e305f61a042e98ba0a93f19443298b7ca93b12fc825549b897e4daa860c4cf218152663f187952766523aa4bc0b9292b121c20e5493899e134445654918ba609cc799538da71a523e29185baa91b04cc8b384b305820eeaa45c6090e4a13f418c54899f9a49aaa43c6fb0f0d08d61398234a90b12fc25b8cb0a90712fc25b8caaa9031dfc321879f246e301aa3fc4bf096e303aa3ac4bf096e2beaa2bc2bf28ad51be3d6860a87230f1c1c853e1857e2d329a1cb1d059a22fa3abc35706624b1c9f0875702421e649a182f0a8db221416a89d6a7cf0cc49f35455915a0b3458454118c7e4cbaa04c331258e4fdc29f53878152117c206537188ae11641df84eca5f3030c0ae5155981a11a443e4b71983e11944414b2780da13ba056ca3f0159284e8da8a8c935b01c41f04997a00223721bfc46f17150dc61d883708163048483f40ad816202b41bf868f132e26b465e91010b420b5c4f849ad932e02c41bf868f135a34ac88085a105ae284a4d6c99701620dfc34789ad1a0a44042d082d7141126b634784b90c8226b488085a105ae27524d6d1010fa2164c7ca879326f2349a4cbc0ad132e305c4cb80b106fe02b460784b70d1e02b426789ad2202168416b89ce935b17ec53f9101164e168430686190bae3fbc4fd87e304e235443cf49978162265c5b88bba8ecf133c1f684bf08da) (ReplayFast.packedGroup 6 0x40043448fdb025e21b417582110b7a043c31284b926a1189617d8b86821f189425c8c9d09ae043a436c68909ce0c34135825d0b7a189425c8c9d1976135ca4845bd8c7e1f5c3db87d10ed61e647ca8865072216f2432cb991a06339426b91b2907f2a0c41f84650ead20de15f871e90632e6415f8b288f6b28dc5478a49150612e41f682930d211e8e9d784b92019195e8a68afc8c4b2e1c16288ba8a0f06bc97c450587ea5232087ccbb0ba6043a1c2cb6d058a2282149c2930cae1e8a177c4cb05a746e434242358ba616143408195a08a48da087d48f203a1a1a058c0ad147e02c41778385021e30b40ca84cf046a0b4c5978aa70c861e7c3ba87ab0fc614143448d348a0b0f24a0385011f224c2469742d399c20b4c3218689166108d62678c8915de190c3cf87d10fc61d8c3c9862f042208d42e98689191508d68e285ba832b30b41c290011ffe065411a837f8c82304a11ac2d310da23420cac89518b220dc26781990c824932087ca3f015a02c4177838509ce0dfc0ca86d3046a14143218b2f06ae33846ab810f166114163cf82d30fc633ac8d98b8f20b908d66338aef0ca2190c82582f505f649e45b14195815a28fc05882ef070a139c1bf86d30a0a065432082352796330211ac62506ae4fec92c8d570ed60ca419587e90c76500c8d98659173906560568a3f01620bbc1c2837f20021b4c2828235032914168008c67112a0664234924d0c824f2c62c437f99aa1b4c328837f1632190c82582f505f649e45c4437fa00222f40cc8469249a19049e58caa85df02c451f863f05de1414283837f0f6a0b4c34484b70c7e1e7c3f184cf23661f443b1865b274e2e9c3178fe720124d023dac7b50d1232523dac4b70d1218fc32d8af5265e0b342ba889b0e2f120433b437f8c7e0dfc16988310c7e1ac21bfc4b7099e18fc3cf87e323661a241bf46b1896e1f443b1879f0fc647221bfcc6d06fe2d9a283ca3f05de141c3448b8c8a0f141417780b1147e1ed4260863f0a0e1a2452245078f3e1f8c283933d0d6249e417a905d28a91416177863f0162400428287171ffe133c432888f05a62222447c63f10db066426784b705a649342378c1690cb21ec25b863f0332493441bc46f17f51c5e800863f0e2e065641b84cf096e1e7c16987e3116a46cc82e819510d920de0cc84cf096e493423482d310631a2467b4717899e12dc8008717111e19441f791a52846412a38bc4cf096e066492684690d1231b2282ca3f05de14143448d148a0b141451f863f05de1a2438b47b58d1231e2282d00105de18fc0588a3f0a0a13047ed81210d122e0c54b46b190ca528c5bc45078d125282282cc63112213440cc8469249a4f2c62a42ef8c7e02c417784b70a0e133c58186b114de0f24282879f0fa206643f18763108246cc7fc8a4b262229ea358c4b70c7e19ec3e886fb0ec63e1c108862f899e12dc17582f105ea048482586291f31141e25b863f099e141c5818a890ca2412c17a82fb2959141e26784b70c7e09cc581879f0fa21dd43f187632366501c28383c90a02465c22f85751f4e08443178fc719e118be83d8cdf20b9141e6358b6506ff065482e42ef947e02c41bf8507084a0bbc2608aeb18aa0b348c342ef986218fc2fd82ee8a0f28fc058837f0a0e130425f891b18c6299c29185d30ca2134413986810fc61f9c3bf86f50f2a1a648f682390b721ac430445078c7e141c8608a81293e2a52283c63f0f3e1f8c28385d3163a336426882bf2961141e3cf87e326764d5c1e494b109a2318a1bfc63f016228fc80082351ffe31547d7850714aa4594537884107920cc40cc846f06fe3f0a283c63f16061e7c33d86910e421bec3aa91cb0332226445383ed066218bc2084235a00202c451f8507096e133c3da883114de2a2442083c9046a52ba418c4cf096e174c8e38357106e29940cc84690ca24a5a3dad00105e62e02283c50714ce1304a5545078a0e130448d87b518c61944a544507917e1e7c33d87210df6529227ec3c923c50dfe7fe92c6846b11a428081210ee620c417640b1947e02b434484fd046a0dfc68584cf096e141c59886430fae1e7c3b587e323662e8416688d31ff246840588cc28a0f40047ff88d3198606643208d1086ff08d405684fd0cb628fc1bf850709023fe4a418a8b11b62a9c52b8a7691b7133c240865b11b62cbc66086430f3e1f443f18763236641fc54f8b9e91b709cc2e98a0d11b62bfa545ca911a122c642e9827311b7190c3cf87ab1f1a181a283c37f046a02b451f850711b62cbc321908091b728fc11a837f09fa02b428384b70ba6196c5069235262e2bfa283c50711790dfe11a80ad09fa28fc8008fff2906236c609864114ae2344267837e94af174c506c4cf0c821e7c66d87e32389236ea418a91117a32ac0cc8641151508d634484fd147e18fc11a8b8d096e236c5068ff914ae2cec66687d1057e1d8c5d39311953e41fa52bc481096e196c52b4a9f8242468252bc63f14ad28363448235189e28fc34484fd046a2e3446d8a0d096e18fc54f4a0d896e18fc34487b70f062834a268b90941b2c1416688a891b71a2427e8fff200228fc11a8b8d099e12dc31f8a0d11b60dfc6664d1188de4932506c68909fa3ffc8008a3f046a2e3426784b70c7e196c3eb879f0ed61f8c7f79479115233240cc82d5249a)) (q (ReplayFast.packedGroup 6 0x1294340449f87de1f5c805876b05ea508424f44eba08a13aa522c2cf148a02bc56d4a45948a02bc80082d91105292619b8420948b02bc0588a3716551d7e3af8434946f4f2c468491b8cbe3f1241bc631093d20ce16388328a0b18fc28240af923602ba11bc2110f2a523a057c237015e11cc41b80b1146e4ffc7fc8848946f02bc41b80b1266102be05784b7046e18fc2dfc4cf25e11416335932e815f08dc41b8505015e0b3c7ed81331ff22af2057c0af046e20dc51f82cf0c7e16fa282c237059e141248dc2cf046d2136233846d14e1141641b884d0a0a2b62448ceeb0f7d21360578237106e18fc51f85bf963a51d48ae884c815f08dc41b8891046e20dc2df80ae912322440998a3723dd02be11b8837112202c409990d9058212c4057868e8b7f141444842378b7e08dc25b863f148a198c7ed87d70ed6246c3174a4591a216fc7fc80b1106e1ac68d68ac68b7f08dc25b88d1016220dc31f85bf0d221f443b184cf0c5e084435881211f320fa431694408d6318fc3cf87e305da0bd48058685151a18ac91e45bf8c7e1ac458a423791a202c441b8237084a3f6c0998b21059a4e2a11bc0b1046e04cc61a423791a202c431f82ed05e2141417a82111532345c66e905d0a46134432887e320961dfc37a87950daa47b411b85bf065e01041aa8396946f139486c483781624f2c4688a37106d0af67f382bc946f28fc3b38bba932f3f6c0a9829e906f28fc46886470c7a20dc6578c07099e412c3e882f505f61d8c1768b73024241ec6518663070520de51f88d1106e40044cb84b7142b0b6444f4997a002265c239887c932f191c3d490010af2265a506c2d91071265e31e87d70ed60b6444f88a51fb618bc330891b85d20e0a468c0ad016223446908cc50c8212fc3eb876b147e51e468648d1816230fc05888d1147e18fc25f94708fe3198c80440f986621fc407c48e1a36a30a246dc3fb23b923460588cbd0c7e23445838a3f196612dc3eb82bf1fb61ac43b58b77194e0b3433188ab0c5e03647f382e90579234631f8a3f196612dc267900111560664a2d924c917f0b3c591489b859e2bfa44ad2e91655224e2c1941091230b3c8b1488f87da315a436c2c5132d1e8e3d187aa90cb0b1c9cd8aba907f022c300824b0df920de16382d920022182418c2cf14611ed610882328f5319b43e087a38efe48da381c3311811043e1988c00816302c4056810f186d18ce92587a8821f02c40878c3a870b175496f410f8c660e140878a3f01621c0c5c8832f1ff21e8c38a91ed11c20b343be94271f2a1e4c9bc88c68f472e44197863f15861eda381cc551822084c6004633870a043c51f80b11ffe315432d863f0fa21a447ca87630f261d5414f80a9265e15d433b868908be30ac9198ce2870b02c452d80b1070a1a2461e4385870a043c32d8a3f016248d43194657878e0e52319c7030cb6195c139929f0972174c1c884a513e20e0c17a92050d0e32dc265863310c9195e94f84b90cad1c0e32d82730ba6223c252839114120e0c17a92050d0e33fc2658633107d1bde23c86768c67120406c8fa1145516f631f9294870b043c51f80b114b63ffc80086890cb618fc2de8385119632ec25c83ed0fa21a443c987552752349431982d5142918ce2ce829f270e19da1c2c5bd1ffe40041c2929f0972174c13984a507f647743198cb6870b0e1494f45bda0021a2468188bb04e6174c2de84a507f6477467f86339c124de22dec2c5170d0e1625c83848723161413a92dd246d0a4e291863f07d618cc3be870323da102414e427b8ca20fbc26b91e70d09043e51f80b1021e0a4c13d927905ea0e4438a8c550b7a12ec632865109ae1a143f1877f23da0cbc3cb82cd112516f651f80b118550e4631f8c2b2016307a13dc0b10c7e28fc08782930722223c41b87d1057e1d8c5b08b7b06ae09ea1c8cb17157e2c2c38a82fb20150a4e058810f147e1a241c8829324f20bd437b85bd15b6296c3d18ce50ca2135c34287e30efe47b41978797059a232a3d1c2730ba61294343849709ae1e8c92b46f78d1218fc3e887b70b7a3e543c186f7201647b43d1c32f0f2e21b237bcb0b0dee2ca22deca8f1a061e8c13985d309490a4e34485230c7e16f451b8a8f15062a8452485d307de4d5c14987e48b7b20c4139888f0ba612949ab8fab16f5129629187e30fce1dfc37a87950d3247b411c85b9242a18221c8c10f147e148c31f839101622a3c53a8a8309ae1ed425c865115710e460588a3f021e1a242de92791fb60bd40908391185612e464e8cbb1122135c13985d30fc647343bf86f50eca18248f68239242a12921c8c63f0fae1f443b58f950f4622441f69141093e135c1c88ce49123327437b8cba8f47334c37b8d028b7b18fc344865710621e8c3eb876b111e3f6c09085bc911f403458b486d859a22ba432c8a1059a2bf241fcb17059a22ea2dec3912281043e9e5810f200228fc31f80b118aa20fc432865d265e15d42de483f951e29a441f8a7490cb02c451f9001021e18fc3448c550f6e1be43cf87210fa23e5443291cb10da0b1407e80f725122db2436cc55117622847f88892821f4f2c3448a3f016221b47ed810f02422a3c53a8a4915062a842e9935707da12e426b91e690db4004056865d24f20c0c06f82bb0386189610185bd891619da087c0b1147e) (q (ReplayFast.packedGroup 6 0x17c4288889309724f8456c45118a0a30ca0cfc0ad0266057c288819e908f211c4a8450589721412419d001106520e652a8471106920ce436862f042620e423888329073290c162883890db18bc109900110da295e60b8471111121b6436847114ad20ee538846308e220ea538ca7108d620e25c7cca308d6229a423c66708e2211a5c1d3cd182d2da66078463183918be3178abb163b2b94588c2bf16b10af631f82bd1851067e09990d9015a0b040cf851c95e70fb425c8b0290af2c4455e8b1c8c5f2aec5318abb10ae2aec629862f16b11446288838b2629295e445862f10b921b660c862f1691215e4368ba88fe7089c175471994fe2a342328844890711648858452842702b43468c6d042511f67fc80b903462e9c8e9815c84271c642418b830426295c23e8b6918c511f623e852310ae1fcc21148578a4611f442b83f308361fce19787f290af02e423e923f0f821dfc935832f10ae106a52bc48317064d2438c84831706084c23e923f0f821dfc935832f084602e45dd471989060b3c5798213015a121423b8483170631ac38c847d247e1f043bf926b065e108442bc63714ae0bd416c939d10ad2bce10980ad08ee120c5c18417171e28fc63582cf0c7e11f491f87c10f7e1e547ca8af326f2477456f4c6d859e120a5c7c0ad04262e3c7ed4bbb8cce2eea635c213015a1214241866717062eee16c8846973304cc2594af395e62c745cc8b10958302bc56044838426120c5dd80b918c70fdc20e4bbb97062aeca214ba781720462241c0ad0d1a120a5cfc64f19e921669408858920301ac034830c8907084c0568483170611dc31f850d26163f6c5cf8a49174e02b4524930b09062402524c3f714912e7e05682130906143498584770c7e2e3c5cf8ba79a2e33e45cc8c96973f084c056848317062406242863f15ca0b34461889d1202237a5ccc4bb05792e3e20b841902ae496a5c6c5230b712e1e018820e97074f2c1094b818b0e160c4ee4b5f897213145af4ac5858e0b3c5624b79859e2ada109c23704251fde1678afa846f1a340564213842608dc51f87f7111e0b3c58f8647097211f470247f7947e084c11b87f71676160c31f82cf163a12e49204a3d86222c5a3fbd4190fee224a51dc2cf1479269e1678a3a911f0b3c5824237842628fc11b4853996212ec62f47f78b0648fc3e386990f821e5429193ad0ba6181c2dc84970fed08de429888f097208dc8008b78846f12e411b9001134d08de2e98583201e48fc17a87c1046e0baa447cb730c7e1a44800888f16f30b644604b738b062d9e31f924096cb0fec945832c9677191c2c187a890a7214c8008a7d85b2229a429c52310a62cec5398a7d0b064eb42e9923f092e452259dd0010eae160c599c273162f174c8f4923e90a74004449875785b222a22dec3311815084e05685bd162e2aec5978b310426345c1f68b2f1512214a109cb31162e16f455d80ad165e2a240568b2f04261d5c6054213842631ea598cabb18352cbe26d91ee962f2aec58b4b198efe502a58bcc51015a1a345318c1b160e12e494f8c52960f28fc61a4ac1a5160e52317c65305f62b022dec5bd15762c1c51f8a890c5e127c31f8b170eae214a58bcabd18dd2c1e31f8ca7160e2a2415e8cb2960f333c6538651015a04cc17682f105ea08449c685d30d1a33422decabb0b792c0e68087d0958f19443af86808b7b18fc2de8ccf19f22af451f8d16957b12e415e45bd815a1a342de4aa1a90e08e22dec63f157a28fc56184b90b7a0af467d45bd8972174c2de8651154116f62de8a8c95872a6466e8d1904e619442e984a50d060bd41758211232a523a560c5d304e612943414abf8ca2194c5c24abd994e29fc6688651147e32cc525c4d714952aee34580ac9573174c8e6849722e12a8626b8aa10d020484a4c4aa18ca2135c1f791e70d012a7e03684f0952f0bec823937c952b174c6e74a8b8fc61a0a544ca89097212ec6304a899966131463d4a8186622ffa468c7832645214e66793c9192d18be66e93e718f5127e1f683ef194d02c62bb9410815f0f641e98074815b02bc05680b1186d0af626b849e816302b405782bd0c5e2cbc0588e308c5f4f2c05680b1015e0af469b8cc1147e34243b393c68b7f1e7c9da42bd90a602bc05688d1057a12dc2df8a3f1ff20b6445e45bf815e02b451f9482857b234442980af015a0af451f8ff90c5e4d842df462fa7960af64688853015e02b451f8a811512198c31e85bf08da11cc65588a30fae191c26780d90ed6412c31782f5057916fe31e82cf0b7e2c62544c2cf15812a068008a8108da11cc4514a818c7a4bc416c84cf1179234642980af015a23445408a89147e4f2c1679462951312fc05780ad14de520c64f8133291a191c26882ed05e20fa431b82f51fce1a143f2875d086a031c15d4a8190a602bc0568a89059e2a042338b0c95134f2c42980af015a29bc51f863d0da64bc2540c63d161a28de26892f091a3214c05780ad11a24f2c05680af10a6234405680af10a628fc1638a3694df0534522c467193d28de5b7876717112346167938890a702bc05880ad146e2ccc32188d1147e343442984cf0f3e1edc24f87e30f3233bc9bc91b307e634cc8ee8ba2815f29140574a698cbe2996298863a815f02c40578c3e94af0bac1768fe7025e49da525c5d304e6) (ReplayFast.packedGroup 6 0x1a3486580ad00a2012c11f917d0872477428840e9863a024434680e9015a14ac8b785e50b96488c40c860d20e20a7c054815705da0bd485083391f8a015c480866303e627444e791b513a9325e5a48b4f08da2d6240cc1c101d3024434690a10a5a0c7c2a281bf047a08fc64b8405269a12247e282f105d605540ab92f3055e047c07481f310b20b3c40c40918d1a326c117809103820c7c80091db1345326e64d899d05ae298a64dc33b0122164c11f8051065e0c748be891b269a2d142568c5519360b5c60d9367186932be14f81c08873164c30f83e100e60ecc2b692f703c10e3621c863a81231a342a28caf045e150c19d831d19ee432c048822f071a428430f8ba703e6277c4e789db13aa271c4ec863d19b1349617c8b409a2b2aec688d41515c9336625f8cd89a031e4c2dd4cf7845633ce669916e99c70a5490c4ce1a6aa485a66fc2f917a526a633687bf1f2a41744d44cdb80d601a41854cd985f2486a66ac4cb25e132be6578cd50123024419c805699ab1514657838d0c3e42845d381f31339334e2e585e50449333652d846d14a932be18e8cae834b06942e44caf8a8608fc2a281bf00960144850868d192e0cec197917d269a2d142568c55199a187c1f0807303c632ba666cc55174e32be0f98c9b939e4d9c4e94c97a2fa49b42024c95876a0f82636c5f90c3d31ae0ab90c6974f09a40f14b8f971e21f42398c10971f11c42368882968b139c2598131166313bc1e183b50c3d2c4634086870c9e0be45fa4b09803a40b24d4c2cf13512c1e2688cdc93d74fa44f54af3a8be306a562c4e7158213ba561cbf70bae2fd2560c131033a057255fd34f15a926ee4dd84cf13792af6167933095770b5c55cc2cf13492ace0b18161033a04f254ad331059e50549984a7b87f628aa538c687240a344c2678d26949701441ca4a3b85b20b1c42e4a3581b20ad2519d331142b0b3c58848c38346147245cc8c309ae22e2506c31106263aba4f5cc9d09ae32a245dd4931176135c45749e5a69645524f1d35b15b527164e28311062e3ada4e2cf1306263ac24d8c01f2609269e05b89a3903621c242cc859250250aa438c87105860b14417487190e20b544e2481b85b20b1c16b881a915b0bec17c8b44912704c425941f39afa07f40fc81f31af121b632e82b690af191c55f484780da01c40d7484383424562420cf4706223cb2418c2b720be0c2a3fbcf9f02bd19be97a89dd1896160462941a58a56172c93081a50a8a19bc95d942d0d1d19be29585cb077a19bc30685f68f67133c61a466f834a14ac2e583bd0b9e01bc2f2825f04d209ac1b78241008249442a281bf037614ac2e58355064613b4194866f056a031c2ba868f0cea497420d8c550fee20c442087b3059627944f189e1099e0fbc2308ac690830b2c4ee4831859627523fbcc5515c62b6c56987b387921ecc8a3475785f24df2337c1bf037618ec3378404834b14ac2e592610a56172c1de868d094a06ec0d287570d161fdc2fb86610ab20dbc41e8841065220c432182cf0596283c4e589eb140e0be425d900a908306fc57281bb037e0b5c4d2483da2ae01d4025927e9063138406d845c8fef1a340dd868b0bda16ba0d2c05124a20da412f828f00d2069493f47578d1606ec0df8405880a1d5a252c52b044217242e583bd06520c742a384a50a211d5e67989b08c5f0d9c2e5451185e20bac097908c894b08849bd91dd05d60c0486e80750c1e012c1204405859e268a15ec3fd22cd067e056868d057a067c20293cb254110160cf8abb18a1067e15e8a3f033e4f2c20282cf1459067e0cf8abb14c510163fb82f3859e2b8a0cfc0ad057a067c179923b0cc618ba179c2f31576314a179ca3f04e62aec56185d3185212947d542bd84260bcc15e8a7b080a11c44209001134d1016056868b15650af610982f3057a4a848008a56857b0bcc05682bd0d16350215ec0ad033e28fc15e866305e6101431f82731576345c25c87b70df23e1c11c821100824dec175830115811016056868b199d0bce0cf82bd042628fc17984050a2211c43ab8a3b0cce198c51f863f0c8e28d41c184b905ea2a523abc63f200220f442184b90b064cba288c83120022832202ca3f0eae101428887f7859e29c456c440588e240044458583112609cc202926b0efe174c3d594348eaf28fc3fb90010eae400451f8a7114290bce05682f310671a2c53142f39662084c0cf82bd08be02b43458b0718a618fc25c867b0e4a198c056827310660e0c17a83190322147426582f290670f1c7d845058d16306a15ec213033e28fc31f8833057a2aec4369419059e215a15ec213033e20cc51f82bd0a0a20c423182cf146514163fb850508c60b3c58447f78fee29c444742bd947e18fc15e8abb158629fc55e8a8c857b2aec15e4833947e4004419883b115a2e3c231847111690af64238a3f158612e415e48ad9496118c23888ad14e222da525ca4b14e23294454c46b115129c613985d311262ae4a1a4a4b913e11ac64d4847908e28fc561486d999e345c55e8cf8908f33446538651149520ce056868b200217c4331829f0c5f0e0c7ed83030602055c56042f385e62bca2f8cc1b111a1194614447d99a2237c2328cfa833f02b434682130c5e067c9e580ad08be11f45dd419f906618bc1098ac508be02b442381a3033e)))) (q (q (ReplayFast.packedGroup 6 0x57a10cc0910b4210ec1e2936d015a45f410c8f8d168a10ec04885a1078a45f49b680ad146608647c684cb211a270c29685471f8a0cbc322850700d6325430f85cf19b21a043f18819190a1e7a40cc7e90ef21f8c3a988650c3a12fc9df850301524e5230ecaaf2865141e0f3881920110f16048828504fa015c28380c3078a4072283c0911aae0a1413e8bbb041234141e2c0910b422eec13e843b015a45f46ab828510620c7418d850719b20f1425684cb1ffa2b245cf8c9a878b139c309861d0789341603a884301aa0472679c9a7173e33ca283d0090cc6460c22c8ae901b2036c2834bbb8122168413e8285087602b48be821924a60c747e290090cc910ee6ab80910b4214ac21d854724c245bc2e585e30bca38245dd8fc52886210c682811d0566083a470cb79105223825ddcf8f041e3414358cbbb0d613416016805707c234126abc0910b42494c244852d1352355a564cac92091355e04885a11aae02b42448fc5087e3e3410ccc5516f2086461f4b79858e2de26abc489092602442d0852b087649848b785cb0bc617947048d5713523e3a6abc843041e41cc01680571aae01d2564c2cf05f22b22838d37702b520c62a381ff1061284e31a82b8938741c4509806b1385423602b91931f41420e3238b9ea103158c31d50738222083a42dc2f910b541c650993b7138510ee29592610875417e2d0852903ba0c6c7f8502d831a0c2a80ec07520e60582804c4ad0966138c0c380749ffb51a425f84c518013fc6330856e9a0b210c0af812f00ea00b40504819805a083a048c819012120c631a883098db18741ca4b0782f604f2509c0c302c5270e423905118d9269ea288b071a0921c68fc822d00d601cc13283e10c3d0e261fd832c812302449e58d14812302447f883891ffa34543468c85015a269c4e18871053e02a429689a9142640244fd900d85aa22aa804c6410d221d542068bbf0c620fac17c8bc3a43233e24e1d0011a290e2668a868d1ffa0e244d3d00115e50e262958d15071210ec930860d0b923ff43468fe9044a01bc03989a7138630fc3d984ed17850e267fe8d150d1a0e227fec2d905ae3454800881c9fe314b419c93ce9f8708548b64233842a08ca7d8c4db23613ebe1ab940c9f570cec202462b8c561a127d3c13302bd0e261c4942d0bc20c748b7438994c6270c2958fa70a8e186430689a722de0db461f83890f663eac7954fa79c120c7418d90cb22de488c3068fa71f5709c44ef4fa79e5a3c7c772854f189932166428cbd09823182642c4bf098a3212509ca5114fe2a8c17c8a129f4304ac30f4f8da2fa4db42564f8b85f20b8a7b0c4cb23613bae1fc926c850f01cc1434e3184b2097c2e44e098a561864309926122dd26b603489ac9afb060c06f4d57825e056a688d46708da30e42c089d499ef04ac883428780da0a1a671c01521d1238661f88e1183533760c180dc96432ed42368bae95d3061c09e421999b2298c456821916422f946718d16952b01cc11249c1874e3d8210cca63099e2efc825862b0c9e486469e41c18b6e0862048c1c12796024240dc2bb056e127e0c480de81230704a2180b903820244202c3f70841069629581a483830244a1681c10d1a10149298575037e0a7c8008541015a055c176860d093e4d3457983fb24da206a24fc9a705ea40044e0887122de0d544d48b9f187e2a543f18765186a127c92c4a958d0a4174a288cdc938345bc17a9001037e4b3c02b89011352269c194863b0c8a19b43df8f95200a0b6445d49a987f649b2414c2fb16b110160e0868d012250b44e084a524a6101454a8ae90aea08f417582f50602484c68888290c8e1fc44d449c18d1a270405641c18d1a070254fc069153d33ce5448c9b9936412a66cc64326fd2e7e3288b9e99370be45df49c3a002124a4e0c52b0a8e420c6ab49bb81b21fc4809918090b32aec42c43bb877612ca4d9c26b0bf1268e218920c887714ac67941c190320244a1690a10a5a151c0e089a30c2e18344d38af700ae01ac034808f19b6078c5d289b310e222b405b811508760d544dd82c3139626844fd8a271cc6285a4d9c63d05ae0b1c4d989b7138226f466c89c2974b40046bc4af786ca0e3a4ddcba9281a2e924d3c36f22dd268e40c80910a5a07042a3942d19ee08ac4d1934d07f6269c6be89bb24da0c1a4ddc04d214226ec0f28af7141f0b1c64b49bba4da4d324d3c1c100ae01ac0348cdb03c604f4a3980b715e635e440d49a3838215d44d189a705ea0c1c800829f0152185c1c783290c76198c4148c1b0b27164c320945d244920a616b82d9201e20a42eb882a934f268c6be822b0382269c6be804d0aea428450781e513762bde43880b70c1a18641368075033a05740c18114937748fc16b82c70f7e27044dd8af71385283e800829f0926056430b8619071e326c191832924ba22ec16c82d528a2283a4d3c9a709d935f61ea835f071d269e037818b030e06040f1815d056a269a4d1c1c100ae01ac0348cdb03c604f4a3980b7134635e67c582b499ef2064048852d0a8e33dc02b806b044a355e30685c899ef14b41b38cf299373b647a283151e552f0e5df82f91e8920660df8d148b27127c9ee44e5893e4f74659443989ca04c425740e985f22f0a048c33b01221a3418e80e9087208f405685118bc245ba21cc593063a) (q (ReplayFast.packedGroup 6 0x152c125860101160e7c00f8d43068a1cdc81e878f0ee21d2c2c68591225642e41e884c112361f443f187932296410417e84d520094e0610081c2a6ff36ac125860103d2022c9bf8dbb270e1c0413b822f27014e1e39b91d6a703152c3c7858d0a6a0a7c0e3537f8496022c0f487690406369a9bdc3171b554dde28584eea6e30c5c6d2536d8cfe36b29b3c10700614d8e22693618cfe36e2886c3a3010a07dc300910d00554d6e025816295e72e3c579535585b2233a538c6830c8e29c2831c47108e632d24e4c2f9139135ce17c8bca96870bec17c8b42871b110c1c64d679ace35cc0788e3e9acf03fc6b34217842e418c946535181b6198c22b4e2ba6a238ac1bc8db4a6a30df41ba8db28d9b02143669158a69f4b8c699534b82d210ac068534981462b229a1c0d909111e9e03c87a6a6830dd48ac85b70e921cf41ad515986ea456299fccf50b0e280a99dc13505d9442e2f0910aa66f4cec99b533d897e130c473533b8332064c4765337904a065c4024d2585f634927cec6511f394cc6930833ea65b131c2648c5aa653065c80342398f6e1be411c44fd898213f2284c3c90a11054602180b302a114461f58510a6370fac231840ca2ff08548bf531981820a7a917c63f245d340617c8dce8de708cc10a8d010de54c5e0ee820e9d0b197433b41479ba6051c74253118286066a985c3f909694c26264879ea60b0ff491e52ff8cb61a3a97cd44724d54bde32387a8a5e725bc25f89869267130c25f8966926324cc25e84b9126124ce49984c7178d4ba61b084dd09594b7e31e857d24594b762b983230b8d4b4e198926aa58f15cc2d34fa99f524c8a95fc38b01260ec41f1487985f221e295ad0b500511ca639787289d0f148474352a782c6023408f529f986e4d8c60952959826160c60c528f996e11cc45248c788da11c4463528984fa07641075281a6520bb293fc471116149e632982ff1b9d49de0ca91aea4b714bc2e452598442070a92bc215246e521c7c3524b856e0aec0c4926f01bd49061fa923d896648d696984aca31b46349ac5233867a106a38ac3c30e29485ea37853ea42b0da498a42c1830e0b02756c08501023ab2906c3f323ff198c06c84588ebf19443af8684a3df0fac328905d09a211843af51e9890a108a357c35b0d5e0cd28f3c60f25fd47362f09136a3930a8c8d651c584ca21c28dcccf511b2119466551ad84a6075281cc1d520720d1a8d2c637056d2ece2a782530fc1288e10082ad20291da61d693188c4708545d683571765188631087990b721da431190468c431f9c3db86210d0528761d9835294331904263879e8b1346942c48a23143a15f450c4a238af2160c51145898b02161c2c48d30a34b4bd462951a183f600aa8ccc26b0be935ae07680fb01fa35aa8cac06900e20f8a8c3c355095945c614b82e2a2db0e8c1d68df28ddf36b46d08da31b4e1bbc6d451678a8e0712873c08921cd459612d828ea2c702540d7515d9a3632fc2368d32a09b41341a250a584be429422d5159873a0f3a8aac4c324994536298834f0add45261f58463228f4e9420651418c92175c340483b8c720cac259471990761c6289dc6050f5a14e2899c5d5264644563d69434a21714bc2b5510785ea072415b478b8f161f9a874c36f0959437e5dd937ca183148c3c1853a958b02e47fc8ac4843b088c10e80aca173022c85c509980324262846c20103c141ee1539114a0e70e7c2158342a0e302640c687bca0bf0e941a1504982ee437a810d2bf2276039a80ec5c5266d402629585c89f1b020c013400f80f2003c84843f181460fc421a4f07824e41ea053c0a70146103275ac29505c517ce2d985f29c13132c8f84d578b9e403a682d1bd1f5249c2679c77f2379326e3a98e0097771f8c3bf9322973f15945d34b45853e07122aac64f0aa9270626589c082e3166c0b84aeb80a20e5a4b1d3c312c52ba600e92a69593006c81046cf80364ad234bc5510d2e1b3a559c0eb251e3f443e2800322652abe01d920c946714048db8684941b12fc4e1c6412331246e31f879e91c312ec3484871813a415a432c27306311c5612f91fe8d63065c26185028a231a443aa840d20d60a6c197939f1f59141e2679002812301bc03885f4808b02440de80910b420114929443b83b22152022c339008905c613e85e90c3d011604881bb0122168403e8044811b023402b413195d61c5203ec52d0676151a022c0910b4245f403e942d0a52417c93085110d1a0c6c05688711236011425984ad02622d1427781ff0bce15b2022c48914661ac40568307027e10ec02285e70bd2210c10c404589ce122451983070c3e26b48c980e3027a05c40228b79134d10ee358828504fa08240ff80570ada179c4219071015223821e2c295270108665068f11062e3ad203ec68d012216848be8d57087602b41e2908d138608644328507269a01f2432d36d22fa3e345a288318cc6036422c852d10330c6c2a3407d843202442d0843b078a423405689c326da08ac6ab917d0a0e2d1441880ad15662194557881900f92abe559806f03b204f4107810d02bd219603481a124fd20c666c8cf2903308040868103056a21540af407d815a2acc09f8d0500e20c2c09e815f020205c440c80459bfa3c1c7958e9d1e8a01f40224819859e278a283c663145603645749371033a) (ReplayFast.packedGroup 6 0x1e362a592b506911c562a481e684871c546d6806500b6090c04f90a921760edc6d88dbd0a96025c6ae93010e770ab46d080f10df91c5612482571b5636f404f83b7215108160fa854f2259025e04b820500651bbe6d286b9855a162e1898dac88eb06c49b84429840a4dea116c1b12765085e1528da083af144c27741d38cfe36f20d8d3c50129041e102928c812b025408381b11b6d041e10b810703d2369c8668dbb012a08b46da83b703a636c40eb8da924d209946d6913d217e36e46d083ab05522eca0ebc217045a36d41db810703d202540eb825f0e2a36aa0ebcda70366093410883b710e244f485f81d6845b085c08381e91b4e43346dd809508ea36c41e093b91b5209340d9822d00ea42fc0c081d782fe05ec6d08db91b5a368c37784290552075c2d985490bf108b610b826b04be4a346d641d3812a074c9b38da083a702540188da7042e4ee46d483c1020e07a407287151b56428c12f8da302f6074a10bd0cd1b76369c6de854d04aa041c0f482170b1636dc1048dab0cd616443c690270e7647240e887a11b5a08b42d990f28b17044c35c4217a19a36ec08385ff041236aa083cda7042e36f408381ef9f7636aa083d0cd1b76153412a81ef0bfe4c946db91f7020e368433582a703aa1bac3c88590842f369c10b8dab0b1636c41e08715812a4efc30ad14b00e9162e8668dbb03de4c946db82470a9e47dc0838da108560a9c81c4217812a085c0898036842f369c86482a11b6e43346dd87151b72097c04a828f1fda18541178db50b1636c41e093b92406074c85f8da91b5a05ec6d081b31b4610a410b50c99b6e43346dd87151b72097c04a90c91b4210a41478fed0c2a08bc6da858b1b620f049dc920303a636a46d6817b03660aa410b8da2a7af156c90f53cf812a00ca9e2c095040200ca9e1c31b1b5d4efe0bf912aa7730f0404a926904ca36b4946820904763fb2946c3111b55433604a8fb88f43021c6d281eb011636d402d8077206e07546d482a3054e36b46d09269219a0ecc6de87a11b611b0e18a8da483af075c361928ca76f18049e253b58cbe0d3c22c53779b420ab46d652d1813e4efa8e2c0e501d6434606e8da0a16b109421890d0a1671cbc35e90b305420ab46d080f101a142ce7cd8f8f1b623ede2a483489acb11346dc4d4387423eda2eed0c31b4d10be896842d8a92153c2fb860f1b75074e04b8074836b36e42ee84271b6e04246d2816d085a10bc81386a50542039400c8077062636b41568da703e200ac35186a70dbe1d3c0da877b0012073a0dac16d00ee01b40348d43048e42cc12a8db509f61f540cd83cd09921e7c3e887ab036a181c2a781d28bbb36e43528d651b721cbc072807700da01ac0d38da502da0d244d885490bba36f434685f69acb0364352872f1aca369485a8db5013e4dea85ac4fb183d35960848db7084e0d0a274c09f1b6a026c6d2807700da01a46d791eb21161a7435387270e9e4b441e6849509e613ec2748db88dfb07f41a290b50055093e01e824f20811a9606a80e505420e6c37e8d5d26ee4ee43528db1075a4ed46de8da704d201d2352c0d907360d4c37e9377023e4edc6da8d5d00ba035407282a10d4a36f41d483af1b6636e49e1913d03be369a352c549238a15946d48da71aca07c43525377a77e0e6c06c80d5279a36c41d593771b714f3650e93c78cc2445a9e1d3c31b724e6c010839b078e036406a80e505424f1c9bb811ea78f41d49da53c387564e6a859c247049a36ac8598da88dfb041c9d98dad0562445c6d883ad0dfa09ac6de53b9a772047c04c93bfa76e36d29dcd075276f0e7c3eec39d0fb94ed602e806507360eb46de807504ca097c6d48dab036607b435281cea7670c4c6d253ad80464ea60088fc51b5d421607280ff210a36da9d3c3c30be94e960c580dea1a3038c6d04fd7a6f636927b7c20103c51bf61d586fd1b711d8604280268b1711d46db81131fad11d623a8dbd0a96475c2fe87370f1e3dbc33581e90b1614d45a24475873e11d41a18425085636840be810701bd11d604a839f0e6a1cdc81e8fd1203e1d2c23a87611b5643449cf4761812a097c38a920300ea42fc6dc8dad02f636848ef82a5209111d681e874b0e6a1d841cf83c31b72109c27b939f1b5619ac23a80e51fad4e7e045860307a1434627b8db9030201d4121826504d236a46d381b30a9e07bc0e84fcb83fa00a23d0d0d11b7617fc9d28551075a1e840438da51f9636dc33585910f1a1cbc1a247a1a1a236ec2ff8255075a15449d2939f0f42177c2d9904d05fa36b41168696a74b07bc0f68dbb1aba41c48688db4a73f15441d6903d068941c62c68dbb107e35747dc809526e120fe045825503da1da237fc31d1b5d1bf61cf90711b6908b62ff854d03de091c00e8009000a06cc6d48263044e08b411782e904ee368c37f903d0d42475c0138db11aba20fc6dc83af02e61bf241fc263077e063483891e11b6a02541d1883f02ce3692879d0f3239f0eb41d487dda71636c23b8c2d923411bf6123801d0fba1aec37e81b30ee208bc6d485df239e3fa42d98fda89ab13541e8539b864636c2370c00100121b829cac54903020efc2b285591b4e36ec12381ef229644f403a8db5012a35749c4938b864636ca9c4c03f073a42aa8a5c26b22570c446d650a79b4203cc853458d83f2))) (q (ReplayFast.packedGroup 6 0x1a84851409580ce36d404280371b4e059404a817d02fe35746d093ef1b59021604280890b15035e2a481cb1aba06c46d280fd1b62019c6da80371b4e01c4034835306460c6c19284251b660e4c018803f23d6039406b8da115d236b40c2818d1b4612d46dc849b17fd072e07e8db1006e369c0b281cb06460c6c6d98daf007e00440f89098839700dc6d38253039a072c6d69091054a2e7a07ec0371b4e08b46d081891b5a094c0338db502fa369404480fd1aba0e7c3628551085236f2362c1f1212d10a60338db5045a36840be8da50112060c6d1803b02ca00dc6d3801d031236b4129818b1b72350c2fd807100de15242fb40fd845a368407e810b0d8903f60338db5045a36840be8da5031636e427d8db70a3a03f4213888301ae307a07ecdb7045a03f46d0422d80ce36d41cf80371b4e05942148da5011208b42188db9031a061c6d68da323be094c154803b159203940758d5d0d8b01a4018422d80ce36d42148da501120e7c1168dad030a368c36280ed155d1b1601b8da7048e36ac0338db5085236941cf808915661b12116c0671b6a10a46d2839f01122acc116442980ce36d41cf80371b4e02540bd818102fe35746d18db91b5a021421887d280cf10a46d580670d8b3eec6ae422d845a3572214c067020f11d46ae4067806e369c3628dad031206148488da11b46019c7e890ee80cf10a46dd86c51b5a06346dc818502fe369404089a31b62041c6d1803b006e369c00e816500ce00dc6d3806f049a091c83e49a38d8a36b40c28da3007605fc6d28081031a36e40c48da1212210a46dd80371b4e059403783ab08622c244d18dab049a406c6d446c58d8a36840be93b28d8b4ad401b8da70552094c0b286c52072369404090c28d8b00dc6d386c5203e07c401b8da7055210a46dd816500de15c480c808320fb36a46d5901b84764222214c0371b4e07d421480811b4a05f40bd817f1b42368c6d682a9256a40e483e8fd1000a1a8c0144429a11a00dc6d381f502ca10a46d8854f209a094c6d69091054a406a214d2b5085142460bf81891b4a03ac6d04429864636cc01b8da703ea10a46dc908d2122428e84593c2a12300fc01b8da70d3a1a8435e920b1b5a06240c28da121de368a846c0371b4e07d402e8429176736e41d581071b6110a601b8da702ca062c0c681811b4236b49818da4842f36e4083c3a7271500de08380371b4a06c40be928d1ab900de01b8bb301f6041e21486bd020e36b410b93b2a09301c403483e4842f05f410b9038810f021c041858b9b4a06c46ae410788521af42c580370312406c6d08db1020e47946de41d383a636e280dc165031206140c68da123be4b046dc4429806e1a7480d84291ab9406e01b901b040636ea80dc037203607fc6d5501b810646822c5c0370b1635740ff82031b5636ec041901b0d3a468280dc58b006e35740ff8dab0542406a81cc17d02f636848148da2a0371af48958b9f82fe06240c28da5203636822c5c037085306c42148da4806f00dc0be8da50312162a01bd325006d21c62ae81e2806f36846ae92b510e200da152cfd10d4600aa01bcda502fe36b40c08db9006e0a940e948719aba00dc0758871054a36f2438cd5d01d602040b291cf24d22e7c00080031592092c12890391b5621c46d44b9f81d600dc934808102ca2e7c011800724412e7e95a8019006e059404092692122405c6d18257030a36b201bc1e92092368401b908d173d00de0f4806901ca428c01b8d5ca147428c824c1e9219a41246ae80f1173d44f63638739069143360f491f6a09344f42a481e900d24d9c2ad855d1b7a36c482480e5006d412615081b11b4a41247da8db4a0930eb404490cd068a36b439a8185031a3f448ef90491b714d9e6dd809703f236aa89ec1e921e701bc0f14b9f80de2e7c6dd9213173e36ec2ad8dbd21e636840c4818b227943ce5cf8dbb0ab636f42ae8db1075a47dc9b38db9031a06048798da4a6cf36c4218854902ca0a8406886c70e721ad25cfc1fd1ab90a9603781e30ab62e7c6d882a510394d867e980d0854b36ec03781e101aa36849b084311b7206340c08da5054a025c9bd536180de078406a8da10542078c2a4816501a21b1c39c8346a64b06c404b8fd6a11b01bc01780d5211903f60be80fd1b494ad607d8da502fa4a360788da0a14736840be80fb1b491ad62188348820f041c0bf8da50d6a03ac5d9c4291ab9041e6d681071aba03c46d68bb31b4a06049b04bb39b5a0a946dd820721451ad6214818d1b720ebc0c28da30076477c0b2806f1aba02045d989a30d6a36c2934c2a123ef01bc0f050f383d240e2866c16504ae0eb486684311b72061c6d191df00762b22866c6cf206200f46d483490a92488a81cc2a51b763574040806f05be484c6d885490ab636f41d691351b5e15145a242a59aba07f46d682a5207236f46ae808121e636c4866802b1b721a740c386bd2037406c6d1514b862a36b281ccd5d010240e46d18187227b4d846d650f39b5a159490f90a2a19b020421883ab15650a2e11d828aa07336b45d990cd1b620eb481c50cd9b5a2ecc81c90c987524e2a851c3151b5540e6052803b02ca0a945644bb384a2095c1258da91b5a36ac438d301060647e235ac03b0d6a1e8600893c289ab09540fa839b077e0ecc1dc8db91b6a36cc04284d52711) (q (ReplayFast.packedGroup 6 0x42a41cd834d1b620a946da83b1076a090c6d98db9260207bc6ae803f1fae424c02d81d2854b07bc6ae93010cc23f146d78615002205ce39c86a70ec1009e81c82051b7a07bc6ae803704aa008485780751b5200a481b90270d3a009c6d883ad212d009e0f78d5d0f42009a010c25503de357401b80730736008484b8db121760efc1dc8db51b7236cc2fe9389054a05cc0bc81b31b4636b46d482e923f100860f78d5d006e074c7c680210e6e039480f90f701b908160f78d5d006e0c3c12f8db500ea02141cd83c1077a0f0c6d88db31b72427c01f8737207a407c6b2921f040a369a81cd21f1b4d359601b830f1b6a07bc6ae83bd1b660f046d8909f0e721a9c39b901f207a00fc1e18db90736021412f82051b4e158c6b28791004d35960f793a91ab908160f78d5d006e482c102909d1b591f6e12f828e8dcf35946d04067873e03bc0334475884e307a0f7c47503dd019e0b4842b00cd18561cf8344836336c46d38247003e02141cd806d006e41c46de83bd078636cc6dc803f0362413435d877b2082153c80f869d207a36ec1a190b505421f6c7dc8d5c836300dc0b681771b4a36840d886e71aba417c39b8739203e1a9c01587db01ca1852083cdab077236cc1df8db9078236f40f38fd71f96041a7ebc17702f24dda7e5c019007e092c1cd93b7155f0c6c8f541c1a43e36ac042831b064636bc6d9839d038207a49118ba71b5236f4300934083830c6c6d78011064636cc1df8085004e1b343008dbd04d207023c8c1fd27ae36ea3c6c4ef1b711cee88f8db88e1b00dc212842b1b420ab407140f383da091c04380370d421b94015818101ca03cc30ac2a101b917ce6dd85591b79163e6d7801103da2ba455741d19b4205d485341c18d4e1d3c34e8727073a0c6c6d791eb00221b3485c835b0bf617cc6de40fd864e171a02ec05d01fa0f1c83a8fd681fb36ac1db80370c29035e07f802a810307046d4405d806e0c3a02dc2ad26d900860408da50042021c6d580851b6a017402d8077006e00a407e90bb20863e346de8db11b721cdc2a5901f0f1e1b9c06b8db703fa19ac3c6858f000a14d40e88da703fe2d1206bc0811b4a02146da803701ad1b9e01b8425084e037c0848db683a7021c6d580851b6a00dc010802903a6410c6dc41d3a51a36840438dab010a36d401b8021005242ec6d88f8d0e6a1ce47e886a72586000c7e540299aba021c6d5825f04b609646de8da71b5215340fa90370dd61ce439d8d5d010e36ac12d8da703ea097c6de854d04b236a481b86eb0f221b9c386825d1b5a02046d28029203603940848db70546074c33582db0b1e0a64811c5350389406e01b936301bd00a66d080871b56096c6d381f504be36f42a682591b5240dc813869d0dce3f4412e8dad01e244a4001802883a735740408da503a6369c15180871b5602146da807703d200dc07e8dbd0a9a472437386eb0e1a1ce43c88f8d04f2035c6db80ff0cd60b6c2c782991fdb14d40e34f8d806e01dc0428db5010e36ac07e8dbd21761cee8eb8db083a7021c6d580851b6a01dc01b825b01fa410c0e9422d84b607841568da101e23e346d881e30a9200dc008873b1b7a08b489a8345010a1ce46da86a70052423c0fe8dba8e77152401b855b1b761cec1878db48e7702141cf873a9f1b096c0f093c703c51f1612e8fec8abb0ea413392130e5e15242ae83451b6112a609e8da2861f027c07e412d806e04b412f9042825b36946d5914b1b4a357480d8da7073600dc7c680c7204613bc942812d095236cc1d28db10aca10f486e8db7022e463c3448af2825b00dc1cd84ef084a3e34075805d23be368c09682dd0f8a0c3c7e882af0d4607dc9d650239b4a357407580c7006e142c8a28db7022e43e42b285631b620e94215887f1b660ca422c501b80ba018c03290c2825b018c1cd84ef250a109424a812d0f893e36134826b1b4e4af46d64d4381e200aa5cfc3c324212c260f88da695d317ec30090f91b792ace0088aaf8d9a4e2a4d1c2e91b511f6e3ed8026830307b40c087db800a073a370c1f50dc21f6a3e9c7a121311b3e0f88d5c8acf41d404f8fd68ac315842b3863a8b170ba46d140d381a63f4c82f44d58abe4202214c16d1a850a962a6825503ea0744375874f09a908b61d183ad1b6a42ec6d8409782ea006c042869d0e5e001c3bd82530492369c6d580971aba08b490f424f8626026c6d2422d8a9215943d88db0839b05d400d80850002000c06686c7205e487c39c85490f6236c42b28dbd03970e8c12b9040803b007401e808503e20a8c80c86e52416093c6dc81751b42421401541c184b2406a0c0c1ed1f19059604283c71b6638ac1ce83cc81fb097c82b40d78212413a04ac2510381019e3678342806f019c6da8037074236e40c68dad03024eca01bc0951b4a00dc6ae831703dd00de04a8da500ce36d404280371b4e035c01d8001000e368c0c181851b4236b407590232245035e0338db5010a035c01b8da702ca03f46dd81f52156094c6d68189030a42446d08da302fb00ac34e86bd21dd03f604a8da500ce36d404280fd1b6200dc6d3817d1b7a156418d8daf0396094c12682471b5a36a46d5818d2122479c6dc908b1c5613ec84a41cb80ce36d404280d7006e369c0b290ac82fb019c6da808501fa36c401b8da7003a059495a82552082) (ReplayFast.packedGroup 6 0x740108da703da04a2043c0271b6207bc6ae801d0042369c0f68087006e05cc6d691e11b5206c42a49037204e1a740eb844501af035c6db41d7804e36c40d881d11b4205dc6dc8447087a4ed20d8c1731b5a074402e8db5004e36c40f78d5d003a00846d381791b4205dc6dc831b0b1d05e602e8db501a6009c6d880211b4e007404381ef1aba11142268db71b7213dc19180f31b661d2c55783cc82e707440138db102ea05e43734129a7860326008876080bb01740138db1076607bc6ae801d0042369c0f68087006e07440d891e11b520c6c6d7801102521cfc35086e50046032480c4129804e36c41d981290a9228740b98db31b7a00dc0e881b123c236a42db80d306b60dcc87281d71b7205b410341d7889a144c95741b382d23692094c1731b6636f40138db1076600dc0e881b123c236a42db80211b4e06cc069801d048e07bc6ae81ed206e1b8c37586ed0e7a1c7410d85df05ba17ec1f1837306ba125409484a883a300740108da7048e021c0b98db3007e07bc6ae80d3004e36c40f687d2836336b41d9803702ea05e40b58da11b72369422681d682e7009c9cd40d3804e36c406990c91b79034e0d88db9003a00846d38247010e07bc6ae81ed01a605cc0e88fc91b5906c600e80211b4e091c04381ef1aba07b4069817303a236b401b83a1075e0e9c6da8dbd1b6609ac8194173804e36c410b91cf1b7a034c6d08063004e36c400e808703de10f40b98db5025a4e548fe4173804e1f72083c39d2715034e0138db1006e041c06980de820f009c6d880370d4a038c069c44d17650326150803701ca032486840cb8212037a042c55100b5009e0138db5003a00846d3824703de35740f680870ed2016e02e8dbc804f0d0400e80211b4e07bc6ae81ed006e20fc0d88dbd004e4c346d440278042369c0f78d5d003a07b4123839f010e425c2a78dbb0a9220fc6de83410362009c6d6826b00b602148878da0810b05dc6dc860d21f1016e0108da7036600f41cf81ef1aba007412381ed010e006401b877b20821ccc34e86e5084a00ac0e780e50196016a013c0211b4e06cc01e839f03de357400e824703da021c00c8037004e1dec82087330d3a1b94212802b039e0394154805b81be3682013c39f03de357400e80211b4e091c0f68087006e05d46d08027039e1bac813869d0056039406f842521c1009e01082a31b4d008601082671b5a0c4400e4021803a07bc6ae8037004236d48198db300b636c40fb802680b700846da8037216d009e0108db5006e009c3de8db8804f0e9401f80211b6a007404381ef1aba009c6dd805d1b7a092c02d90930a92484a02dc1ef1aba00dc7eb817902ee36b46d0855d01ba1a747df4027803a021c0f78d5d006e01d41db8dbd0a9617fc9c391d70f1e1ce42c886a70ee1008600e826f03de357401b80211b7607ec03a8027020e36c42c68dbd07860ef40f38db91b660a847eb805b1b420206156912a80b710c4069905f000605ca013c1ef1aba36ec00e860303f60f1c137803700b636c42b283bf07720d446de861f1b7236cc4ee81dd01c6009c7e5405b8a920e6c0f78d5d003a180c04380370b1a36f41e183bd1b7236cc84f903d0e721d2c353939f0faa46842798da501ca06ba010c01d04de07bc6ae82df1b62484c2a4855b1b7a4dfc1258601004207dc04381ef1aba1d8400887b11b5e1cdc2a28701038608bc13b402183de357434e872f0f6100766d580211b76020400e80851b4d009e0bb8da0803b07bc6ae81f1040a36d46d5802703de357401b82591b5240dc37190270dda1a7402d807504be09746de8dad0746007202dc1b300b636ac040807307720f046d98dbd210e025212cc05b040a36d46d58081004236ec0f78d5d006e42bc14592d7077217ec6d78db300221b3202dcdab0042016a102cdab004236ec1058204840f146c6d24205806e00846dd8081076602146d390af1b5206cc30d805d1b7a009c144822f040a1b8c3768095271508160f783b11ab90216103825b10e102060108dbb010a186c0408da7040e4592040cdb1004236ec042805d1b7a0a941d6869703660202042cdb1004e00846dd81ef1aba36d4042839f061e36cc84f903d0e9608146d482590bf60f3c96b91ea840b0c3c6d98db11b6a081401b83b52152369a1dac02703de357484f8737203e0ec60f89036861f36d418783b084b3096411d828c8763081401b90a91b4e36c401383b11b7a0ed480e8da8876b0e7c0f78d5d010a0934362428b84b20a2a187c205006e42a46d38db51b6200846dd81ef1aba183c1878dbc876307bc6ae830f84aa07c40f78d5d010a1da2152c1ef0d9d0816010805b00e608146dd405b841636ea013c0211b76082c0134029878e38ac36687610ba21a74393835a804f009c6d380211b7600a46de85511b620c8c02d8db523f6090e18d839680b700846dd805b04b2081630c828e83a747146d2405b810a00846dd80291b7a009c6d385511b6215241918db303de35746d493c30b6e0f1c1d480111c561abc9a0853521d500a630787da804f152490f40218042152481c8021006e15342a78dbd1b62097c86b402183de35740fe82051b7a15d40f78d5d006e009c02d8da70ada095401090af00ea36a4014825d206e36b4813869d0056039480d8da102ea0aa48e786e080b7009c1028dbd006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc001802b0d3a1cbc0048da102ee36e400e80211b4e000401280191b62001483a80091b4201ac0f78d5d0c2a41cc2a483431b6e078c212937f173e36f200cc00520ea00246d081771b7205bc6d181ef1aba07042538560800700740108da7000200946d580091b42001403b81ef1aba006480b800300222b246d782a1007d00060048da1000a01dc03581ef1aba00dc01e803b00be00040038da91b46008c174869d0d7a0c14066402183de35740048da101e2009c6d582a5003a00246d0800500d607bc6ae8037005200840b7817702d2368c6dc8da520ea00ac34e902700ba36c441f8dbd23760a8418590191345017600280091b4205a46d2907502ee36e4152801d03de357418d8daf1566180c30085f315d100ae002807703de00ac6ae4021854a0084002402980123684002807703de357401e803b00be36a46d1905b0dd1009e0048da1000a01dc0f78d5d013636940b490c2804b00246d08005013636940b4802180ee07bc6ae801921f900760048da1000a01dc0f78d5d003236b40ba80251b56026c6d280eb0042369c154857103ea00746dd4021804a36ac0109300804b0084013800500ee07bc6ae8019001236846d6817500524104372877b0d3a00946d382a90301009601080091b4236b40ba81ef1aba0064002807700521dec34e80251b5e00fe002806b03de35740f38549063a0c6c6d987d91b6100960f78d5d00220092014c0211b5a00246d081ef1aba00fc00080071b660c746d78027004a1a7435e80f12251009e002806b03de35740f481ed03c2369a012c00500ee07bc6ae80370192008c83a81d2804336b4010803f1b661bfc010800700020a840048da102ea001403b81ef1aba009c6d5809b1b4a03ac9108024804f008400380091b4205d4002802720ea1b0a013c2a1001236840f78d5d004e1af407880cc804f07bc6ae869d03ee0322010c0091b4205d40f78d5d054200843498daa803b00743bd8ac90d3a000c012401d800a00246d0807703de357401e80071b52033496b8fd11b5e1a8c8454009800a07bc6ae80270136369407d80d30052409c0028027003a01dc036806b03de357404282a10cc6021c6d3805d03d209fc80c8da9001209546de85c30c7610bc2248db08013021c6d38029204e0214150805d03d240646d48005004e032c00e866301a6026c6d2807703de357400c81cf00121dec15b81670b1501760438da703de35740f8805c81a70014968802680bb021c6d3801d010a03641508029204e0014013809b1b4a027c6da807703de357400c805d0fda40643508da90196034c6d6816b235a094c0e585490ef636f4095839d0b8a36ca069c01d01b20014013809b1b4a0ba414f815b10b21a2c99b40cb810e369c0149027010a0a8480c8da923f2009a043c085000a009c04d86ee810b02140438da6810b00dc06e8005004e026c00e81ef010a00a43978005004e026c6d2809f1b6a0074212807703de35741cf920f20be0d246de8db30a92153c6dd91e71b5209344d8816d0e75021e9808026810b047c2228db080530014013809b1b4a01dc0f78d5d006e1a740428da7010e41a48e28028810f0014013809b1b4a021435c8da6810b1a740f78d5d03e2017600280270136369403b81ef1aba03ec0154027803a01746d8844d1b7211146db81ef1aba36ac0138da7000a01dc079874b010a36d41d084f7079a0c6c8f5938a810b36ac002809d26e101760138da7003a109402e869d0e5e021c0428346810f0074212805d0d3a1cbc6da8081873e0d0a02ec1ef1aba36ac0138da703da001403b803700ba3efc06e405d83de35746d580271b4e07b400e8425000a01dc150805d1b72110406b405d848e07bc6ae83ab0302438437540279b56009c01b808101b9009e00e800500d603640138db1069e079a013c01d01b20394002807700d607bc6ae80270d3a0784014c1e90055009e397801d01b210940138db9000a01ac38a83ab0e5e0d22013c01d084a001403581ef223e41d40f3839f1f6d007601b80e3004e36ac00e80811b4d00760138dab003a36c401b80e301be0394002807700da07bc6ae81ed0052021405081a700561a7427781b48053009c6d5824703de35740f6801d1b6200dc07180df0d4a001403b9096804f00746d8803701c6037c35280e50542001403b81ef1aba00846d682ad1b4e07c4015869d204e44b4002806d00d615442168dbc8043093c002401d806e038c06f86a501ca00140f78d5d003a032c18d8021014213a49c54021806e4f34071401d806e037c00281ef003a41d408f401d806e037c00281ef003a00846d5401d83de35746db83c7006e037c072800500ee01b413780a1034e07dc01586a70e9e007418d8daf06460592010c09b023d007627b878c800b07bc6ae8037003a009c6d8805d1b6a074400283bf078236e46de816d02ee36946d080210052032c6db84f7221900a60e880271b6200141df8db902ee05e46d0402183a2009c6d88005077e36e40bb8da103de357401b80e501fe037c2228db6800b07bc6ae80211b4e07440028da102ea36b401b91e11b5204a434e902720f50016043805d1b6a034c0138db1003a00846d3824703de35740f6803701c60a84094869d204e40640e781d51b520014191831b00ea36cc6d78265005236f2094c05d1b6a009c6d881ef1aba) (ReplayFast.packedGroup 6 0xada39ec46311510206040913f223501e603c87688b730dd42dc473b8f360a0a0f0c03300d6078239cc4c9098a24fa22bc3f908ad1cde9a284c7098a257a399caab156a437c558472f8a660dbc2e6472787464eda38ec42519c230fc234888c86b30d64858905e8e2b1e7426191688e1b3384614470580a60e52381c369226d1c0688b85728dff117c08c446f90922b6c2378ad48de718fca4442e38e261d9417186311f311bbe1e4860a8ddb133c127462b8eda1dac38d87e90c551bae27093508dd3084492d46e38cc61b8a373c5ed226d093e09384bd049d1b8e22c8267820e099c2db46e1925a2412315c62b1f151b3e7ad8ec509f63d52366c4bf12211b160cb91548d870b3c57746c19a4e3fbc69546bd85f247c235ccb23032e244a293c52723651ad682c84cb234d163e2c7898303262322357c8cb032e2052353c2cf10a11a969e08adc86ef0be475a41679ee23ddc6fe8d9706ee1e9a03dc16700f50ee62bb83b887570eac35a40678112019a351c0ef26951a8632893388d3b0d949824359874a0d620bdc65f02f51a5e11e81c28d27040c05f467f81063ab230ec47b2419186e32f914c8c330ef480e41d582b207522ffc1531fe5060e0c1813c8bfb198c94545f1a5562c4207cc4c501f10e861d085f08be713cca4d45df897241fa210c31b064a10822eecc1d09a230aa2e2c5c70b960f0498645c3811e4b2203dc07b26210f8e12a83e28b6f18dc15d4591a24e4eea217c5210af2118c217458f83322f8a2c6c4c1066211b48c640978176025a284c4c10a11162e054879c82fb1484154857727ee05f22b8c4d11465159e26883810a4f46dc358400d8a42149c006456385fe50fa2b0c4d105fe412a217c42f1c01157639c86148aa30fd4a4b454f9776501a2a6c6412449144e320922689ef068c0ae44e98172047a26fc8910cd912a62428ff6894f12f40938b02889b0c443d74449898a4dba223c6831fbe182221ec297245510be9fb853886a30d447c782ea885b10b469f85d71a8110b62e985d51a790f8e1d685510fc10efe0b6816b23e108e602184c904710dfe31f837e87731484a03878b24390ed62e98b1924d50ec62e585c704ca17da1d3c6330c09034e2ea80d287430e84235847118190e8643e846310fd0e764f28b711821030e20c80c2853b0a5414e435d8572404c15d435184ce079a0c2c18506190d1e2ea825286870bd48ba4315852e1ee2187c46124710c163bf8705287214ea16fc51f0c4e490c2e442dd80b618e48bb42a988c20212152c2f920b90a2e29985ca84ef11046be42598e063062129d0110d0d00fe295805b24c608f401f424fa00a1f8c3898765106e0b8a126cd9106ee363a123cdc91cc108b616a82c310b9086e4eb92e5139d085e3b0839f2531081e10a93ec840b137c28e83b308a907ee05d8c6283eb0884252934683df42f44d982ea83db48d486241d7a2d2401a0eac08f00a9074e30e889483a3133c94b41cf93b215dc4eb41cd844a08ac13292ce8397152c21941c1954214ea0dac3c90c0906ce49c8d08836303549fe41818bca43fa0bec3310a7105ee298834f0ad105e61e3851c82e7131c4a14165918e4a3a0adccd709a233fa096d4a11a0504a60948e4101e235d2094c0fb01da35b2083c637057103ce6cb8d9b0cfe3622075cfd5041d035e6a2941a81a715dc290913a819735ac6b340c987e648ca04bc47b22f1024e02184c91f45021e231808587d60cc4262840a80c70634277405f8442172a02ec33724c5016e1b485ca807f014c03580931fc6089a01ed2f3098e130c65e4037a8ba507c65e402b871e0e5c014c09300a5009e0bd8c77053d009631a82b68047174429286f2804309ac900401d85f6216a00cc49b0d8100261c59192800b47cc8fa92e118a5000e2f785f7077a172a000c003054200846d3930103de007400080090009000e0f7801d0002001400180099b560284125805a800700846d3800103de357490f80031b5a00246d482511b7a07fc2b18018801300846d381ff047632ba001c005013e36d40108da7000600246d081ef1aba00746d280eb00020194030807704ae07346de80230d3a025c9564021803a0004129824d1b5a36a40108da302c6481a010c0091b42001400181ef1aba00746d280eb00ee05f2001c1ef1aba2c2400081ef1aba000c6d6824904ae36ac3c88dbc803b0004002809b1b56091c1248da71b5a0084001c01d000500860008005013636ac1248dad048a36a41258dbd048e369c0328061001236840f78d5d004236c4012869d2166109438684311b6e2e7c6dc4025800a07bc6ae80091b4201dc6a14021800209246d682451b52092c6de82471b4e3e6c1579116800300246d0800500ee07bc6ae800100c600840129074804336940138dab0042001418a89011b59009e000806300123684002807703de357404f8db5004b00942ee4021800200846d882a1004e369c08380091b4200140f78d5d1b6a41d404f8da50f7636aa013c005004a159c6da4025804236c40f78d5d07420e8c6dc8dbd0aca0702010c0091b4200140f7839f075a0eac6da90751b7a04b46dc401d800a01ac0f481e30cc207bc0128d5c800307bc6ae801d0042369c00081e900060abc012c1f71b5600667e2822d1b5d000e0f49014800300246d081ef1aba03c40048da10006)) (q (ReplayFast.packedGroup 6 0x446a032c06502223cbc7578ded02d200e43a6406581ca0a845a2853500ca00046e9855d01cd01961cf803901a23aa470e816926910186100803300d63dbc01a81e10f3a152404c8fbb279e42840328061010238d46e08e531caa04445a28e030a8a05247278ce3227e1852040c201006601ac7b7803503c21e7403280610a920264850808102222d1429a8545014a39ec6e68e6701a30df400a86150e520cd2052c2010066018404c93cf014a0c5c71e40a581021804100803300d63dbc01a81e10f3a04445a28545285a01842ab86610132428431d83990652091c604408180c208049e783171c7d01967dd8201006a0194728810b1e3d019610093cf00c20c5c71d4061840200d47dd93cf1446042c10c4013840200cc0358f6f006a07843ce855705423eec9e790a100260294024822f00c201941a28a2302163ce41248f1e80cb01941258df51eda3b3c89c81111c51019678f8eab1bd204443d340619f76004c0528201006601ac7b7803503c21e742ab80490cc202640368069279e42842ed80610b2a0342030c45f018e1f64117806500c21e742ab86610a92039415081c51f8a400435987b1027213c424d80811ecd126e22f851d04963a3c78d8f21093617722edc013040200cc0358f6f006a07843ce8fbb04c216545a28103068b39c41258e5084c30804019806b1ede07843ce85570cc202640368069279e034622f80d084a308040f0803300d63dbc33087ec848b117c036806901a31ec431d89a91029004e100803300d63dbc0f0879d0aae004c12280490d7e3eec10080350f1a20fc08580d0848b0804019806b1ede00d40f0879d0aae198400993270f6240049c0854501ca02640348fbb279e428406386df0272012435f824504a2092c7458de31df63a8c77b81430d92338a122c0d102220a7a068cf2f048a3c2a024c201006607849c0806b1ede19847f387ed22dd004e0328061040200cc0358f6f006a07842a480e5054202647dd93cf214208bc009804904c203441a283171dba044470980a3019a15762ae86c6868b3dec76b8dfb022244e471640d180ca018407280d084c33acc35188508093004c100803300d63dbc01a81e100c2152407282a1009210ac34a40498496004c100803300d63dbc01a81e10f3a216411785570cc20a8404c806d00d23eec9e790a1009218ec3d889a9068a1fb418f826107260ba42788018868b0804019806b1ede00d40f0879d0aae198431d8111168a0a7c2ca83290b8e176c99940498496095c6f38ea71e2244e40888e1a8027080401a822f00c23eec024825704960d140098a2302163c42009c201006601ac7b7803503c21e742ab866101ca3eec9e790a11caa38d46e081110c762d1470189a907ee16540098149091213cc36e43458092092c12b8201006601ac7b7803503c21e7442c822f00ca155c330854901ca02647dd93cf2142117c3568e4d1ca60d1431d87ed063e098412382e900fd1ab6125825700c2080401a80e5006602647dd93cf2142288c0818de71e1e3a9c70d84ff0026052436e404984023eec9e780491cae3acc51183131e2901261008035045e01949e7824910b6012451183171d750126100803300d63dbc0f0879d0aae19842a4809900ee4f3c8508e7b1b9a18ec3f6831f1cea091c35680491ccd216e08583171c8921661178201006a07841508fbb279e428435f88590f1a20fc0858edd062e3cba42cc85904a2092c7518de31dfa44e40888e1490b321441228f0b1bca3a9408891391c3121467978def1d66044489c8e22907f3eec3c6883e8d7f0804019806b1ede07842a4803501ca3eec35f878d106e20fe72582451cad20de22f8201006601ac7b7855703c2198404c806d00d24f3c01a810301b22d143d8863b0b2a205627883f70a3a4d323c6cfbb04ae09441258e4914463bd235fc06500c20346150842b227a0342052c0a51e46094477c40a5848a092c782408181020294814878d0d7e3d3c6fa86ab2235020674d8e95010237423c7c16f0c751a563c780d0875705dc2189361075500ee01d86948fdb0ca431d47e19e9e0df46fa47dd9d8a0df46ef42618b8e09820b7cf9f0f6204e2044c3a3003600ec0b780a50e4e2b240448eaa8c43174c31040199e3e3c647958f251e4e3a441ba80188fb71854398903d0d561d2c88d91591bed1f6695989a88e571afc39583348fab09c413a8ab48fa718fc3208cc48f371e6c75947bd9a4234e469b91c71a191eee3dd82c70586281a3ddc9b905ae2e12040c42b01011d3600f83ad207d1b7e33082b8868b394c71a84ff1ca90986130824080ff0d1403f80891b7d0d1635683cd0e961d3481e86df068a01ec72f8dc5009239a23d8c3fd0c751ebe3d78ba305ae26fa3d7c2c70586287a3a7c1c50a52459a359c32923b9091e6e482471b8e0df473946ad8d5a1acc81e874f068a0f3473684ff1c7503be0b480ef01991e9e89c8e1e8f1b1e34066407b9e3e3aac7478de909fe01ea3d0c46308da27fa3cec6610a6215a23cdc0671e451e46514827313410f461d1860107a11e3e1d6913c8d471a8c3c6c42b227900be081802f01bd1b9e29586e707611dc602f83bd22a5028601681a701411db617c90ec8ed73e4c6968cfb08c233423b4cd1f09a233b23b2c4910b811d861108240828f0c4c17a8311028e381a114d3210452) (q (ReplayFast.packedGroup 6 0xf3e1e48f50879b11249ac43ad859a0b2c40e4173897205ca005c00b246d0eae5db858317790ea61638b40873f0b64445434996ae160c5ac4345859e2b7a005c00b0f0d0cd61658ad884cb282c6084261859e2b4a12acc1b04a30b1c5a4424da2d6485431c836900b6481c258424b983616f4623424987fa43a2122c2cf15b908ce299863a8403312c3d28c0483c30b3457041c588f6463a0cdc5330f6105de0d693ba82eb1c74386416d960e058a0a4c3370835051e51d888d058a2d620a0c24d1abd03be6b780fb1c85034607880ed1aed01e612a8078814b0fac2a640a38ba24b2a04ac5cf2595022629b906a8103065c187407fa55218e48b5407b8a4215dc29c40678c7e505a032c9df189a15ec623406184064b1a024c5c70b9609941124047975a0f245de403b87aa0f6a01cc4810cb6426a00fc84d1506118c53a401b92ee135c4b84019a0ce34dc5678d40802b12047e3400b8df608ca003c00717024b9c622400798a64b9c2c289de8003080401981e100d63dbc9e3820103c200cc0358f6f0cc2152401a80e50542026403b80691f764f3c85080010ab6157c005801520021ec44d48139000e2a7c00d829f05e23f1435981110726006400f91d91fb617ec11780610a3a00e44e085dd0756133c73b824700fd00e67bb87db1ead007e8849258803700cc36f806921a9006600c8e54800f080400a8007006900561008033000201ac7b7855b03c219847e2874e8027051c0a0400b84020784019806b1ede00042af855b279e117c33080990f6226a431d8fc707ee4d3454f851c800f040c14f400184020784019806b1ede19842a4803501ca026403b806d00d23eec9e790a10f3a155c0098fc50002117c41b87d9000e007c005801b0076011c7278e391b86180401c8429002a3992023c615010240f46e08dbf0e9613fc1e8403b9b9a0204733401b873e0a84033842b07560d2481e874b00760f3400d87dc8077117c27984ef1bba0204904401b87a20f34754837d1ba5002e22f87d90cc2152407282a100da01a40058e3d075600ec76a400b88be1f6433080e5054201dc03680690036002c01dc4ef0d160912005c45f0a3a11d4005401b854213cc27c84ef001739e47be8df908560eb401c9030800f08040f080330002117c0358f6f0f3a20dc3ec809900da01a49e780071d8e002c27984f909de3d92005c201006602640038f6700d63dbc0f0879d0aae002c1d482511ebd002e100803300d63dbc01a81e10f3a000441b8099000e39ac9e78ec702d242846f980390036004c2ab866101ca0a8403b877b00761b6c74c80490335001e100803300d63dbc0f0879d000220dc8508fbb00260a8404c8077279e002c6e28dd71bea37a400d816909fe45b41e8874b0e8e40bc3bd800701dd002e100803300d63dbc01a81e10f3a000441b8fbb0cc23f1400993cf0016397c1be8e3b1ce2011c01c84ff00ca180439387ff0d1a1fe2032c0e51ca23c5c081837d21f6387a023c00b04020784019806b1ede1e740238b450b2a098400040478002117c10081e1006a00cc0358f6f0cc21e742ab806d00d24f3c08187d91c7605b473780158f6213c2005c20103c200d47dd803300d63dbc330879d0aae3f1400980e5054201dc9e7800b1d9e3aac75e83a30c020df400a83cf01121d2474486ab008e012631d813f02dd002e00082011f76004c9e7800b062e1e6a005c201006601dc0f082a1006a0394009800102d2006c01c83a3159200ec3bd86bb00161aa436d86f121ce04fc10081e11f7600cc0358f6f0cc21e742ab8fc500ca0124117911b062e3c5a032c201006a000422f803300d63dbc0f0879d0aae19840728fbb279e42843c782511d1a01ec74b82310129000610080351f764f3c032800102223c7c030c3171d910006052806500c2080485081e1006a3eec019806b1ede19843ce8fc500260394150809900ee4f3c5a28595285a03446eb8df51bd200040b4916d0c02028c564880305ae1fba068c0a500ca01840098201006601ac7b7803503c21e742ab866101ca0a8403b93cf007203447068ecf01460e8c564817702923b2a068c0a500ca018400d82012142078401a8fbb006601ac7b786610f3a155c7e2801301ca0a8403b816901a238a47128e1f07460df400a86b7045e08c40248e1681a305a401c80a320422b241d187e0814b01940308201006601ac7b7803503c21e742ab82a101323eec9e790a11e3a37cc7b18ec70222389c89c822f046201247814065840200cc0358f6f03c242849e78fbb013219847e28065014a37ac18b8dd8814b0804019806b1ede00d40f0879d279e3eec03b8099054219842ab80131f8a018403280a501ca00e40688e0f1dae028c1d68ac902ee3b540a4c7b113522a7a068c039040200d407281e1054200cc04c80771f7605a418b8f291c420eb49a440a582223c9c18b8ed280cb01840098201006601ac7b7803503c21e742a480e5054201dc7dd93cf21420194052861507561cd47e880d102220c5c6ed40d18aea03941508b4500021654a1680a301ce03346ef81750c0247c462940a5840242840f08035279e3eec019807700d63dbc2a4801300c201941cf879d0aae198407282a1007202040528111062e382c0518ac902ee3b0431d84370f622a7a052c3171d7d020630a80d10e6214d435581c3045e) (ReplayFast.packedGroup 6 0x136438547398e06199c3a787390aca0fec8c1474f8aea05ea39cc4d90fe21c2a39ac4b9097e2f6a386c4d915751c2e16b82d910391c0e34686e88de302e452446cd898e1b32374c6670dd20012274c1a309d11ba633384d9000d00860d380208c37077430d46e589b641b235ac5311fe11aae2358463114518e616c88b08c03131c25c89788bbb0b6446945db8a3e41922c1c4c1097e31622b1c2cf1619158616789128a0f14c43d844f787fa477226cc5750cc2077429891171fe1128e17c84d105a5126e49984c712fd115e1678b2c87af0f5c21ed44f1495100e1fd8a69075f30141988c1487570fec53443a987ee05221a4c36700550b7e17a82de85ef10dc17b893e85c71c3437889428557126c39c8bfa84cb09945fd416d858e2d441a482ab05c605b417fcff5028d0b8e48e8b570c8e18f45a484c71c0a1edc231878316960fec534932316a5049617f8507099e049c17187e2811307145ac8c47011230fc1558bbf129e130c31f82ff0ca60b242b087d1209630d40928c28838b0b1c04481471c2205b41558d250c7a2d0448e85db169e0b5c37689b5169a0ea405d81c51f1228dc5a543a9969e1bb45a681970c8e18f45a48c97061e0b4c5a584cb07520fe48b584ad06aa06e45aa852322fe29021d4cb490c7a2d1c19893c90f6e28341bec78308050226346808883f712140fd431588ee444a17bc4370986304216ec4db08ad0aae3a5816c82470dbc2e340cf8bba133c26b8c1e811302240678c4716b22efc31f8123129e094461a82ab05ba1f42172c21527190b762618c3f02da093c0a342ab85fe3e54388900309960aac8b84123824605b2164c4cf25350aae09092d4819f033c0b64251824e12f425140cf858e033a127c0bb249d033e09183a901122d441a48d25019e117c12780bb028d093e48e863d231e2d341be824f099e1dec91d8b4e819f2d5c323891d0f3a381426480ce82474f2c044c08902d9033e9ce943f201e173c3a7408986fe0b940448c1b188e314c5ac8bbf0ca60bfc091871b05ee0844067894f098e49e42e785d50ba6313492d8c50819f306c32982ff02461c6c82c8121019e09447d891b1187e132ca4e4251a69a13dc1d041238fd619ec341937d235e13142e78c4d18a21c0c60540cf85fe194c82c82f70242084406784bf098a30fc6058fb105ba30a462883eb235e148c18a87e2819f412c3e887d709963e543ac91b1095e46bc614863918a2021402d8c0a81130b9421e80cf000a0eac94a86470246160c044944908be118c613865f1f62136c89784568113033c94a843d05ca0eac323812326ca131c2c1879b06fe022461382ff0fa2412c092c7110d69048e3cd82ff000a0dfc62289470f1e131c3f18683235e173c00c87d10e221ba417b40cf84a20b9421e85630e6a117c1bf84630f4a033ca2486ab184d033e17f8647019e1c6c3f5867b0d064df48d7849b098e173c4a487031295033e17f829708c611c42368647092a416417b81210c02131c50c927902460494825870b075e175416484d90ede40bc37280cf206e0aaa300c6011f6225123d2c45f192e1aac5a5473588be2ebc590846317621aae7d884db224244bc19184548ac70dfc3558647247e1f043df87131f2a1cd45a48c1905fe0bdc2b191af0f3e084460a8c170e7214bc02d8bfa8e6b48fc3e087350f4a28644a647a585fe403c2e7923f0f7e3e543e086470ac646bc9cc8a191292252c381849a8f1f304c50c89468e6b286448e46ab975e24bc2639398887b1e3c12882e50d56118c163843c89ef02dc27b443d88be325c21e873516951aae1728d251c221aac323939d201e50fc2e787a5079a09423d2c2c70e9f2d545a98703168d1cd60d180b709b644840b192bf0a39128e3e8871120b110f65a4847110b90b96692874b087a1e3c3a58d25087a0dfc3d28e110cd20b1c0b98d2516922d5c5a08b4d123a1e9c1f681270fc61f449be8683235e1d8c38887350b9e2d5425182e50a5e49f20b9c1730e9e24fa3d3c37d12351e96692874b0f4a10f61bf8c1b16b22efc61a894f02e610f23d2c2c70f3b0df49cc479b86922d423c7ce11058e0d223c6c1a302ba060c08c478785ae0b1c4da477b969a402c5a546018c0224fa3a7c4c7097a303a3a6c5eb0bda01d23a5d001028d035e0cb804301ad1d2616a82cb10910eb61d689a505aa21223a3c2cb15b91cd65dc905916a51cc62c08c408e4f1df43c9948e8e3b0fcc534470d897a13245ff46f1897624f236ec51f0f611b6e62386c985b222122edc91d09862d3a1bec91d097a2d3213cc27904fe01d2123c06b1f7905b62ed8b1c8283091c07881411ac60dd41be8d6082c305b40b046c79b3203c473f46bf910a11ac61046bb8d760afc166885c8d772adc16288488d6f17041414201840230e2356cadb09822b4a355c2c716ad0eae1d58bbe8d5318e438046a3950230b234ac053072518562c3857913b118064a784631281176e167932a8b1b0b3456d455d866221ea2abcd7d057114de2999152879f314c605824b079e30fa284c3eb08c6315a27cc4b9098a2ffa279c331127912c634887c30eaa212c6028c390552308a24dc4c7098a24f223ad001048910de26384bf128910ae1668ad48113192c1f582970112192c7024429816e47021edc3170a110f4626283310b1a189c31492470a71)))) (q (q (ReplayFast.packedGroup 6 0x20de04082c705b221a2418c68d172520660408b78902b12e45c442878a860a1a401c08d02c51ffe036828c8be717cc9b584b9151d1b3612f820e8b770c6c948457d8d9a242c2618afc8a8f130482386a081e712a49ea40818102151c16785bb01e615f440140f3810203cc2a382cf0ffd20160ee92910a5220623f2cfef0fca1762401c1bd15bd1ffe0de8ae28dcb448419186e482cf059c63f84c5196d1fe63fc8cbb0982317a3fcc4bf19051fb633185751f8a44223f2c4cb230d1f162628c788f43278426488e68b031314472454781e616ec2c040258a8e18d41ae80df00de062401245818cce4bd44ee8581189515a63d085688f4f476483040f38d1a03ca3bbc4bd099231d2007c0cb1176003a3b9c46d08c63192007cdfd1b2e39f40078e9c828737f474e81431db11d7e9118ba70b9100960f180248ebb078c5d3925e8ddb035418182b48da30b5c40246b9978a119c5e44639a706259220ac05320de3e82079c08101e606f49758575010201f404080f3037a199c2ba917d0d7220c49a6808101e616ec31c8667008a02040de864701ca0a841678ad515b610540b58ad6882b02040de80d908291ae633380810b7618e402286670912036422f84158c8e02042ba917d24ea199c31e82cf120e2b4c56d8adf082a151c18d8cd5230510562958a1315c20bd42eb930915150a1e20a863a81e716ec3ae80f31fea2aea095c9ad1ff5015602a824081e716ec3ae80810a5a04ac33380810b761ddc02286b9053e02042ba8667008a16ec31c917d0eee04ac35c81bf01aa036468892d9020243d410c857524c234448be8667008a49d431e828709de1b442e380f303fa12b43b946d18cce011431e8cf72196084416b899d11c6024c4e646b9810215d406a8d1122fa031435c93cf1f761b4235cc11f048e06b40f1809b0d7104ae33380810b7615d43bb8d11008a191c08d80c5137606fc3d382b50ebe00cc9e78fbb1f6a179c30f812b04921bb23afc2f5023a1f140f989d113aa1d7c4e747a783c60004123811c8eef26ec2444773939a27644ed82d313a51d7616c881d0b02221a376c667269a1224374c0cf1db20c5c79546d1a1ea086235cc1f31571046e08d93cf02311aae26886b0819311ec064463981020ce49a980808b7702042ba917d23b9162e0368071035912aea13942c88eb321c5358c890bae14949bc85bb042a2f0222bc6ab24fe327a201c403194211ac452440388e2118c4594357898a2562187c2cf16010bf619889c285a70d5c25540818dd21a3404041cb896e12fc6564167897e130462d40cda0ee34ba040c7ed0102100c7fa82448103100c61b808108061bb4201816708ae29bc040863903961a9a040c0810806115c53781670c92033464f82d32002226a169c4d11266259c0cb86b105a61dd416782f50da22bfc176829f0242162a066c40308ea12fc07281670c92100c15082cf0f4e13440e589130d721ac418787750eee1dcc17e87530eba3e5406647a7880630823afc3eb09a212fc3af41cb87d6134425f8649053e02a428491030fca1d44350875b03950206201845714de100c0b38457059e19240408d7315fe327c80084d112661e9c4b34081880602048008adc8ebf1d7c8da87ff05a5020620187f905f202023ffc0a9018e4a72040c947010230823fcc403176d1fbe2f3870488af100c61b84570fdb100c36447e1815a1d9e29989a88ddb0b64451445782ce100c31e917518260bd425f89a9243614cc62142ef918a11b4451416785de100c0b3845726a90bbe20181670dda2fb43238d1b0cce32fc8ae84bf059e2cb414f80a90ece341c1fe935520020bbc4c487a519d10bbe331900122ea262488b82f5032e0bbc8c246ed8806059c16c88cf0dda115e7fa84568ddb100c0b38d1b05b2233c17c86470cce32fc8ae84bf059e2cb48008989032e1bb4169830f1a0e132c88e8ce8896b0ff425a47dd859e2c3a3edc4d10f4f065c169440382ce15e420184b185b2221a201c40302ce15e461c863d0cd60b3c56f8ff5053e400460a80a912920bdc3b3819725e230bc9d887150996308c090866325164c2a201c1670af230e45dc82f90c7a19ac1678adf20020a7c4a480a90176130c3768c15185e1a74258840314191e960cb91908f3b35f415a479b899231623b7cce91a36440c65f473187e61172386c91519f91c0e2628cb488730fe421c46158c2a1cc44eb46b59f6a047234bc4bf098a279a2f3c069164d10d61fa863a87e3326c3f1416b897e134431e87d10fae412c9268f950eb61d640b580cd8d424c6c1f583f1086610d40668fd323ad042608482ba8b0f291465a456993da119c4f8456581aa0ad22afc9eb25551366180830300e9135606f82ba82cf1c340b38ff50edd059e38185650cc21ba42b485e702ce018c277818b0571059e26c85650e061c342b486e90bd219842f391170ede1ad426a855f2002059c16b83fd138e275447189d305f21bb20b3d00101ca136433086670912161c0d886b300ea05bc00081c307fa0bb4178822f019e0ab434b8167013a047235ac5750d6915a633085750a62445c2b4478fa22e15b23bdc3fd0959155e2ab82ec8e9f3f141c745878c3a161c39ccc2108c6304a30ec9d108c6273a2b2c7390e9e1dbc30e85650fe11ce626c87030e721d3c38591750fe24a142af8eea8edf) (q (ReplayFast.packedGroup 6 0x1474191903326d207942f7823d047e09b2064ca3b058e025c0ae8b7903f603240b58b6f098e24a20b5c1d302d628ec163809702ba2de40fd80c90d1a1934263892311ea2ccc495464d858e28ec04b8b7903f61a340e9816b16ea290c2e987a32595074e51d82c7012e05745bc81fb01920b5c451864d098e248c0e9464d96f228ec163809703f621d20e9cb3b1255032651d82c7012e05745bc81fb02d6068c05b80c916fa2054488864b252619b434687bf17423e5440940c996f2025c51d816b0c9a03220e2cb5f0cd505765bc82c70cce18f44c187af0be62e7429285d71baa486c10882f505d62d0a064c1a3016e05748e986ff0f51025e1638a3b0cce1c7c45880970192071480088a88193256c064833d03a6130c1fb80f30dc1025e1638a3b0cce2de404b8925192d025e5bc88b1058e05ac04b89650f52192440c84bf172a0b5c2f989bc90330b5c40c409796f222c41638a3b02d6025c32690010f52249a492c0971f1122c638f82c71476199c5bc895b192e249243ac1b9136d212e32584671c09206616389b70be6519238fc71f0f77212c5bc464d8c96199c3dd85f30c991c7e1638a3b02d625c445888191ff202e443a864b0e3e463c8c5845f065e4be44ae471f9fca1c7a4b8cb790c7a1a443e1897f13060b1c0b586670f5e25c42f992711739260e0b5941092ff28ec7fa8b7892e34e845b7496192e212fc263898292b702ec5244895912a131425f8c8091230fac448418383424d6a08bc47f034602dc0b1815d011a045c004818300ae01ac48087f2801311fc89084db0012230a4a9c0450d1d10a60d18428925b256ca4184b919f9238656b846315a9233e4968af908ce2bf2286c50d095912a61fb84a8919718f443d88e11101228626184c711411ed63da82ea91471a340e2489998b20f2465a489598ba130465c4615919e254a274c48509d10f4623683d080cb185403247d38c7a1f4a448c4bf1595134e26184d283a312dc0e841ed87f207b20a8c4c902a1100e20191b890ef3334531487596ba13045bd4837a2b6203c0cc897e8c7318e4236846712c111c641b846308e221da41bc87508d62f12409cb43235d201e19686370add1c0e44c84c91025197ea1885728be706e40de85f3132626022f9c9850d1a197c2f9870320022242381c16b106e4e6232fc5f3017629240b585f3012e191c32f90011145197ea308e048be717cc34689848be7201c46585f3015a22522f9c8cb100e26142cd816b0cce17cc966848d060e3d1c16c801c8be7166c0b586670e06124c32f822b1e1217cc1fc8a648e070b1c38148cb8cce201c5798924900f232c9e5880691971c7467089249183230425b88ca931b330c50c898c930b25cc4c289938cc2077415b82bb031240048ee853102de0c947ed90d50ae526164b989818cc207744bcc2b70576062446d80de92e7199c0b649719972130c4b5492582d64e62490c921098e12e4492492196d612f44904943928634724b2cb6f097e2e4a4abd3d112ad25765b184c117251cd617c939c8be717cc4ae93d1042a1cd24aec957042a2f1c25b8bc892b7520c65a4957980e32e24a5c193239525261af93d28f43438c3d084c91901201e16382d9100e130c433409181224e9c4c949438986262a49ac93509862f9a34bc69713e213044f04939964a12fc58047c589721f12499c53107110a4611f829087df0fbc26b84a690b34eec0c4811c90a3216426488508e7b1cf46528471116d1c0e381846d08e62182491c92108c6248a497c92f097e131c4c0492f996e130c4b448cf896e25521abc8cf265a0d5a484c92f12161314484492f898e132457348ed91da25ac262895a91db131c2648c5c906320c4476492d88da118c58549279726130c494491f991613244c6491592ce4c6c4b94913922625b42618cba922712fc263898492232dbc2318b7c920b330c2318cec91db317c264896c896b1b4c386412f85da0bac097821d00e904d609a84b491cb04d425941e783ce083a469d3d918b212ec6554815902a2dba426cbcb098a2f023cdc84d0f35161e4698bca829b05342c348d396de330495c8a768c9b1924326470390ce11c45b6415b82b6133c9ed45838b061c0c63e479b8f36259a467d32d12d1231e04082c705b249ca177d06305dd2316a3e8afd098a2bb2458c8b116c213145b648b1898212fc5ad48a9a2a212fc0e9418d831a062422a48a58c3e4c042b648a3858e206640c84c309922d8244ac2d9058e2184263880691230b1c0e2c1c516da130c490484d898e13144ab41858fe606147ed438786620e1a40cc91f0982249a3d0d0e3130516062c08b5b099224822c0c4c7098a247a2bcc7a1098e160224dc933093632d2284c509267a27c20b5c819109a05ac163857890e326242648c868c9b192c3268b7e8af302045a8857916a50bfe56984c9120d05ae040866702d60bfc5bc485b90b6257425d897a90b7132425e8c7890b325e425d895690a312f4639416b903205ac426c081109706f43c348378cce283a418c4c7098a2572335cb6b09762d6a284c4c7097e23b20e2c4c7263d05ae040866702da19ac0b5884b103105ae0e288370756071416380e50102191c5be8b6f02d620c20e2c3ab0102199c0e2821310320b1c31e8b491696247426385090d21212e04081b90f0d20fe03581db170d) (ReplayFast.packedGroup 6 0x2a44f0812100d600c412886890196205c46688d50c7e1c52128c18500d600c413e825106a2083c2d28146882f0374344812881bb007406e818500de01cc4f38417233e1adc7e292ff09dd105e20b87f50ce21a3a20bc283137a13ba128c8b1082d037600e81bd07ee120c018820d00d2037409b8251102201a40d580890cee196c2b34251890600c40348137003a000410683f7037a0a7c03480dd23b201b400481ab083213b445882510acf179c1dd80b1060e34942b342518c6a11e421f8443071210b496a835504a113b606e83070356445c3fa878f2482431c2768d250162159e4df812d106d120e00e856707ee06f40d5848301962172241c0e101ba01bc4f683ab03ce169c32d9117090522c632c91608acf06f42b389bd01c1217604491bf016120de72d80ed1d6d159e22f830703560224692847901f621fc42e88830ace202200ec1b9003920468df808881f7204407d80ed1ad1204671b80f11ae11cc634484928907196c241401d803a4c6238ec63f24f50d260b683ce803b00743448146828b184c107413b866e0d22094c1bd0111017666985c6803b14cc1fb81bd00ba007431d8129006201a42f3824913cd04a629983f702520dbc472824909de0f0c2e3412981c206ac27389e700de01c4829813b0252196445d83510bee4b3c47d413b81c2124406588b0803b14cc0de81ab060e00740188fbb041a0004035813b028a19642b786af864601220a2c533000504ee0ba84910431007618380e10a6606ac4d1863b0276139c322871d0cb204a400e88bb1d263adc6aa86af106e412c86f8145102104a632c84e70252032c096867301a11c7618381750922032c00e873080bb14cc1fb81bd138218ec32d871d0062433c034890113ce0bac02e821112211c760de89c113c21c741fb85330c76196c2d380050356034445849ed80de01a414649e7827243624f0ccdd21b60bb24e0c53307ee18ec32d80888e63139c45d8f4489db03742768730937f39740768eb88b9b0d4c54a85cc937b11e434749b9a46e4c8c69e49b7a7be15324d9c53f237a0cc464849b19b0e03c472b49a386de49024d0cce71fce083a17ed2750ed6334469c82fd19311ef66a094111a711b4e3de8e04804f0bb48e98027023904b6369812c80070894001499386de48f24c2c79b1062437c1ab49839386329c4b78cb307de2f4a397c72f21f209221ddc3bb095d25fe66181b71a1525de6498093132922be1988cd08f7b126c3d489608e1b1ea48de88d68da71c340ad85770da51c360ad85770e1910c673f8edb1ed63de47c0843101da22ba128d42f04a248bc3de4973956a35045fc8d2d1756398c668497192e6314c62690df188d116688b845892db310c62490df189d259e61d8c3d169e194c93b496597822d8c6448e6314d525765a48c1724922eba4adc10f1821255655489551a3d25665c98be71a3a492454d495592aa2e82289cc2b182212e428946e18dc2313a4aaccc31a6a398c5f843159f8a0c5249ec7a723b21c12128c25117510f8e5ab83e3168d24ae43e888501f221ea229c45d020a114a494d0e5192a115210bc011042d1dc63b890dc905720ac41749279b3203ec36392871db50f9619f80bd18c50ece1ef832307660e5c02683e491e301343a6435fa0920f7c1b292bf06be04f44784925a3a20cb21e7c3df079d248e6298c0b079230fa416c88b10f60f24441482b90564e7441649219db603b473f491192e6298c6238c0b129e18fc049490b8d8e03fc07a8d6e8b9b0c8c2e648e79176239a47dc83510ba21ec9c7880887c70f245a742519a6e26645fb82511a2d07c627380cf1ed2365c7c18eed03e20f8a058c8831112222c4048885110e130c05842518c7e094247ad3f12745239e2738f80918718dc19648b192e622322e6d1fd0b991d0638787408007000c2e448a98b9214cc00145c98a661722451c88510fa21eca048880854f0a9c0f581f11b010a9e6bd81f71dc90a8e45182a705463962451ce471dd103be8fe832c81a30344077487597063142429c999199e131c4e1481985ea355c2b948158476339a26ac66109a9204e0f88ef2824b30f4092894c8f8b495491b47bb99de135c68647af99f6135c68c47a38ba60e9a20bc29f0a62105a096d4a102591e365a9857716a11dde5e5821514ed1c7e10a8a7e8dff131c25c897c825b339426b812c824b2ef45ab812518651b8660c8b57177a398c530466b9f9a4c8a326cc25182e118461d4417882e18ea0e7c585039d0b76331847f01b20b7227cc46308be131427c86e517f9180665884bd12d9167e3e288528b031ddc4ac4553898212ec264897689b730045fe86ab1279109e29285d71fde109c2a9442998ce118c62c438b87fa2e62136c26d099212ec47f426d91f612f453341e583ca243c25c890a83cb131c25e8afa83a723ac25c88e6838b1dfc3ca926b0b3e2e320b5cbdd09722f2a0aec601195612f44b34117897a12ec4aa40c999d20a945f6400980120b1c5aa40978622181a004c7bb012e0b1c51d815d16f207ec064847f00122dbc40a84c5098e136c8908b631252230c0d180b70716058a004ca3b058e025c0ae8b7903f60324004858112420d94890400988fe068c05b816302d6045c0cf80090f1905ae0d180b702c611fc21481b90d1a4d6c0e28b2f09b644841fc8439060e))) (q (ReplayFast.packedGroup 6 0x104c3a887531f2a1dd436086570a01088e111862e828b007406481b9013606341fd8201028a09544f384ad089e04749cb8feb0729095616082e0828b080406481b90136063431a8389065e196c32283fb14d2117c21f8145095a279a0a2c0c9003a0d44100809b053e02a40de8ff5037201bc2418135030a4b3c2e7826f04aa15d40a2426f92c609bc20987511f2a1a0c340944b099e4d5c5cd426f997a149c2678cb284ab258c9cc4201813603240dc836706ca061403789e6831b1fd40b6cfc50055026e04d868d01361a2c0b6417192ca25c47e6867282db00740de8ff503721f4c0b6810f94c6253c6058c5304e608e204dc09b0d12043a095cee3062e3cd2087c01d019206f47fa87d3013649d414f810f06a204ac0b891170c8a19942218451069608047dd810d031a187c2e78dcf05ea086417d8c968403083c08e828524064a020b8c12b0192007404d81bd1fea0cfc3e99275053e06e40b881111f7604340c6861f0b9e1e7c3eb82550fc61d641009357192d080614f80a902ee08641358184831b032414f801d020600b4088809b021e06e44d6892907c2279c3328073033606120b8c12b0192007404d810f06a206f47fa833f0fa649d414f80a90372083c137827d030a05c433d87d704aa1bec3ac8177269a21dc3da818d061905de299854d138606dc1f4832d06de1a8a0b8c53304de0cfc3e992750152117c244838906de184c12a85c9042215347d283ed14b104ae064801d0136043c0de8ff5053e02a42ba87d324ea09543db87830256325c94f82c7237a3132095d399188e16f44e1410f9fea06e41d5859b0912043c0958323069a47340c2806b07c205c2095c56d114a000409589ad2775043e2f085e90309026e00e80c903720a7c0de8ff510b20d444a4817701360c9c19191170cb60d4c039806d00e217140c2409b867e49d4054809b022219dc31b86350cb60cb41aa85910c820e1c3cf87b70fae1f8c3c187430eb20e04339810f220a0802087c10f04b20cc4881857718d119ce505853e8b2349d44b2409b8f1e083c1bf87d712ca1d6433986770cb6164404d93ba8ce7117c24084130a9a0fac5fe8331184105de0dc81bd041a283488b865b0ce60d4c036807102ed28362ba8ff5067e49d414f80a906fe1e7c3db87d70fc61e0c3ac89651382147c3168411070e2474505838198420e0461b4a0b93664c8c1988c04923b196c5b24387948224745a883e3070e2d1a4e0c37f0e3a25c66208c45152e2d424b2c37f182a306454b8b48929321640de893d89da25c2463cfcf1a712266139913290b300740de8ff524ea0a7c05483ab0a621a3c32c91bf0f6218ec22f83e906fe033c3cf854d0eea09942808c108a4f32f44b7852716ed0d2619f8348804f009c0bf8858819306e406448298ba633423bbcebb062e3c5237fc5a7000a10b42f78f5c8d5f310c5db8a5d040e3112301d41112d9173634e85b98dfe32cc25e896e819306f4064441997e634e43ab8d3286f350447e7935d182d032620c80c8824b47b400c40c982521a2446381290192173409281bd06f246fc2dc81250252231c06485cd06f246fc0de863f0d221e0469288f512da47b4917832f06aa00aa2e6c69d12c516e65a1837f1882486c62145878c8235243bb8cc086f3049400e812901920de42f78481060e1a742738d2509b7033c47a8f4a86f3167432c853106f200ac18d893d27f10de629883231291032609481bd024a231c93a830700b208ac0648689237e0f7c2f78d2506f2255430189590cf61c6c2c38965079223d47a143798bde0cfc93a863f0f6e1e6447a896d1be23cdc5c6941106f209642bb8c04819304a43448129003a120422f8125045606f44639275060e0f7c69285cd0bde136c4aa89590c061f447ca937d0191136e2f792751a4a0f7c19f83070c7e1f5c3db88f512da1de43cc8f431e6e148c2dc84da8b9b231c0de812524ea34941ef83070b9a2554301867b0e36310c5a88bb725722972301c6411132354a2e6c1290cb21674463812524ea349400e8481060e18fc3e88f950b9a4c14298832306d64f4a2e6c3df09ce033c7a0900307c504964de8129024a20a48df8d25037a231c19f85330b9a21740948689237e06f446392750c061abc6108c3708c2304a414d1bf0d12196c29983fb0006264c024806f00e60c8c81d4125825200742408d25037a231c19f92750a661a241ef81250b9a20a442ec36f07fa0cb2414c45f0c061abe0678c3716a2149c4a346039052189c42e41258a660c1c2ce8659137e139c09280cf0d5e3d247a0856f0c0607fc78948fb86fe1e7a357c5330d5d0a5e5f98ba31a6e0a5c47d49bf86de4c124dec3670a660122488cbd917862a3247dcbf324322aaa463cff5003922c646f88d921be235242bc8571b9d217631f904b105214840ad412d924204b476c80ed1cf920de6648f8714f120a631f871d0f3e04b43f1904b200619443278b7e9023231c807480b92ee2ac23c7c06f13da079a338c4bf1015170629088d88b4b148438e41479dbe0c5c798401d803a1a2c0a3456790de21ac86f8868890701bc4f6848289db05b441444838b4e079a07fc0ff1cb203c46c440ff81ea03fc6b444198d16022200ec1b90039105e2e0924084a3130c63840dd873a086200ed319003a00240d580dd082e0a7c7ed8185037a) (q (ReplayFast.packedGroup 6 0xbb4097804702ae0edc1b14049a1ba09ac9324047803a00249e580270d1206f419f859d035e082c0dc80ad0a660a7c80082ed05d604bc0a98619078205141c480dc804f1d2c00e4009803a02440138009003a01240238d25060e440496781b92796073403880890191038e18b860881134b3c47a830722024b3c9e581b91e9a400404485770f1a0b1444340898dc230f2024c009003a009c96781b9039a011c1838d2501124f2c19c80710192009c00492cf003a06e40448339008e4f2c1978d250aea0734183896d12ce012425f86f281c3333c38f8bd2819325544ac80c9097e25c2064cbcb1982470c53b408981120c941918027008e00249678d25060e03248e884ad09b50326044804704aa196c88b40498092306205bd3eb27e90226183801d2796002401392cf037234940e68047037a01c42ba8373011240041068203019202dc4aa895912e2033625f8c1281930384245839d01c502de183842511ea259c79e8f3f0c0612dc1ac4089803a009c0238009259e349418381e906ca0d7c0448425041a23d46c68f3d1e6e085c7a14089804e0c1c27384da8093257452a4047804e00240de801d011214c4064832306360ecc1c740098092002418d81bd003a4f2c1918325004e02dc69281b907be0c1c11580711ffa23d412f867b1e6e3d0c4b884b30e36256c1f1812122e2011a05bc009064e0c8c01385c68093002402481bd003a009c044834d069e4f2c1938659237e15ac24581db037202dc42194730002475408a40bd819a34bc69891c71a35023665f85d5198501260dc801d004e002419193cb009203f42ba83410456349404687f902ce2254292921d0f164df2046c307003a06f49e585751a4a01c41bc8970809316740244009837a0074013817702520024190810d063e0cfc1f280bd037251cc3478fff292e06140b1808d00ae0a4403581e6821b03243474009825205dc0868027003a4f2c0dc9001045606f409a800902e219dc137c6370c6a0cb20b8c3070916109469280711ffa23d40b8825f12e2259479e8f37092a0cc41ac41358a6203240444009801210b445687d3190a0c1c79b81b9269e25cc86f82968253043400e8129037a15d49e58d251ffa0dfc09a425f860e01c462a83df11ea05c47a18f371dfe25944b8935d06ea188c5294255837a169a094c59d025105c6692837f02e105de0dc8027065604a406481bd003a0c749e58355021a0c1c1158d2500e205c61838ffd11ea25944b8922f26ba3cda09ac60312e1043601385330b8e04d4094801d2796043422f86770cb640041ce410d826a009c29981290192007418e93cb06de31540b881b9037a3154046810d015205820b8c1bd279606e43c7810d027a02a4a394135804e14cc09480c9037a0dbc2ba801d279631541bf8170821b0dfc4b287d70eb205da064c59d27f101262cb8088804f0074013832300920c6c13780c90c220e3a064c31b0f4e0e3a024c01d0092024634480c88093009c8f2801d078204a402485ef0bea15648df825f107e083c0dc80b70219012619383230091009e09a80270d121834880808881171edc4e1837d20d5009e00e8135004e1a3c13e85ef0b3a196414291bf27961524183831f06424f4c2b787a700e60e6c1e1843d04aa12b404880e52626000469280cf1e82362c79d8f491e26022c37e40918122122a142c5ef071e0edc29893d284fb09bc190804983720122137caeb137909a60e6862e826b04a4344801d200204d212ac04923b20a32100c3b100e6000a09ac129037a009c00e8201026a4f2c19f413584aa46fc33b8135118509569e581451266122a100c129037a16742ba85cf003a4f2c6928ffd06fe27043138dce835f01ac03685f6830b211c5839211095905169e5848b123a04d629985ee82271e7c7e787e308310436046811302c50176299805c81ff14c440340e3854603fc2b340c9808a022204dc09b04d21b3204dc5f70ffe079a013c01d200200749e583bd060e06f4013848b01121a248df85f708b601ac03781af01b901c631f8586804f0cac0de8089063a247200ec1b90136080400e831b00550076100809b01920074013868d00e204344f380e307fa12b49748185044601d412a92cf0d1600240de893d09960ff414f80a9037a3fd429881db0f620cb42b68645065e15d409a87e30d0209bc0a2887484df214c0a2c8290ba6051212ad1bb261e0baa111c02d034e04720c2c0270402032408689e707fa14320a2c7bd098e266a09ac77f0a7e331450c898e821b00740648201004e01c404d868d037a3fd40dc806f058204d40c292cf0d16173c08641119386306a086c7d309da05cc42b407188fe448412a89e6804f080404d80c9003a0a7c7fa81b90222088c0378071058204d40a28185259e009c7dd810d04de1a248df85f684df4d34374422393ce0ff425684ef00e60f0c9678184828b032414f801d08be0444100809b015206f47fa81b900de0b0409a8185259e14cc2e781450c6e1914196832f12c6088c20987511f2a033c340422392c627ac34088fb0fc5051600e81b9013608047fa90531f8a0e4c244868920910446064801d053e0fec5348201013602a40de8ff50372063431a86450cb60e243e9832f028a4154088802d0206095422a89e709964a0c03a8223001200f4137946b192d09be004803d0a4e) (ReplayFast.packedGroup 6 0x6cc9cc838905ea191c33687c10f7e1e547ca824f04d247c41b282908713079c3f981d91af109a6438847526f213244c5424f8cda1f2c39287c10dea1dfc3d4870d237a34ec556894b132106ce03f83f700124f2c04085330276066c124836f24de1914265866d0f7e3e549cc81b310e2501c48f41b38cda1f043bf853f065e24920b5c07f0012093c134808102d60e1c9e583c1036509a69e580811fea0e2413482978a6649ba134c6470cda1efc7ca87c70d321f043bf839b0a7e02548de851f04d2216c13682970b010e260408386849f002403f93cb01020e241ac86450cc619b470287c10f8e1efc3bf86991f2a093c1de839ba6aa0f942ee424f8176093c8c5832f0a7e24d44a192a30e6a1da21c4c07f07ea4f2c4c9435987ea10d4109c32b247906ce16c88bd097a203a04ac0950a7505ae7fa807e812b1e0c3e383590cd902361ac8e0480ff002403f90011302002403f829f015205ac0408095042628fc91f87c10f8e1d4c34c897f27320e6c96581b30119025633380810a660324323866d0f821f1c3a98699071225fc9cc88d30736025496743898efe14fc8de832f12360df41b3868f071e0f4c1d8416b801201fc800808127320ecc1c489bd072605ac91f82f907c620440d9c4b903650ece004808100fe4e641d983e1247e1f043e387bf0f2a1a647ca84331a5e2fb439a8d3088670f9469a83ed87fa1f921f2c7570baa4b2c52743e38f7e3e543e386990692330a1f0c0090102066c31a824904d2132c1f08f97247d0f86951884c8767400404083b30783191c1dec66d0f821dfc16c870c8767191c040866d0f821efc3bf875b0a7614fc8de851f0c5a0cbc775824907fa0dbc265832d068210cc35e8bd6873729dc25c8a908727191c33687a90f821dfc8de8d0f0972331a1c4c38706fa3414469438796ce38141c0c64926a90df6a0984b9098a31d21acc6490c960b64459417d8cda1f043bf86dd0a7501fe98c8009010201fc33081dd166e14c488b881880ff002403f808102fa4e4c10886470cda1f0437a83591c090dee1b38371a59e0d7e1d881af076e1c121acc2e11f0e0c5a1a7c3c3076105f600483fd010205f2192c6490f5105f6323866d0f821dfc702817d131a0d640c8d1bd199105f6323866d0f7e3e543e3869902fa1e6c1b284ad09960c94a03898882fb19b43e0877f264614fc1ab832f016f0d94015407f801201fc33081dd266a4b142f98cdb031214bc3a6870080ff01fc00480810c7a02dc4b1893105c20c5c139923f0e6a0be43e387cb287e47c434c872506ae132c7c88319078e064428e847f137a343c4c883ef19e102de1a7800880ff002404086470cda1efc7ca834f02fa20c41ac8cc917a20be495192050996173c03f80b686b3131c4a64325898e02349658a7682fb191c33687bf1f2a1f1c34c8359098e0c943ab82f925460d240be8356864b0c941a88bcc86b3191c33687bf1f2a1f1c34c83590e6a1d5c17c92a306ae26440bec17d201d0d66192893706a31754965434f81024e621a5c963081a25a46568bcd265232da1a4c0b7259629343ab8a78864b23dc2638a4c863f45d43f881d9205a21548d841c5878e071218bc601098e12e44bd42e185c2131c25e8a72861b49d43cf43078d72118c2368bd485c323f425c88fe85472fa425f8bd0852f0dec7c841938326052a148c4cb05050a360c98199130d0a1669b8c8d1a663ebc686427d93321c54695425f9fde33cc3f14255934e3d5a113cc550d2108761f98148842f31442eb8c4c84170c8c141844b23a108067ed81e7027107c640b84c31199079e037822726e9076e2628dce839b4a0c1b483b0830b3f7c965417d8996173c03f417b98de1314653409f813e44645cb828c82ef23742e988de82e30dfc6e74153864601720a2c93f09e6251a09ac87d0aba2212097c8dd281a2362096c45f222605d2094c9c301c1049618e85330401043693592b111ad03f61b89195082e04dc28592d481db266449d8fc312050376092853e81372fcc10a8aaa812343c43f74079a0aa3ecc1cc406387fa12ba02bc92b11110126667921b1995011e03c8ee2803b175446c4009803a0024345874a804f334425c8d188013007400493cb037240040568533004e4b3c02385c90b8e08741b687f50092015c344866480af002400e93cb200227840dc80ad0a66009c02385c701921274191873108a90126191859b02f61664452856d091a4b344d6905103fe0c3410c4047803a00240dc80ad004e06f4800829f2796011c024809101360d4402b80c909ce4b3c4f082ed00c6054c1ce812c819304cc1fe836f0965026e04891bf0d1d0246024801d20024f2c245407981da3a0a038ce8101da3b7a031c4e711763784431886110de21ac42f886902fa219a02bc90122322e1a024c009003a06e40568533011206f4013804702f624f2023c009003a06e40568027259e14cc14f900113c24f2c0f4820b041a080c02380490112122c1ce80711202015c048835300c60af403c409180e6499203cc4e703e2033c6e58f691dda3e0c03c8d9681130fec9c84047801200740dc80ad004e4b3c0de90012796011a038c2ed02a60862023c49315e60d22013c01d037240049e580270d12011c02481af0062026a024d1bf0756122a023c01d0012009c34481b9015a0a7c2ce81af0092))))) (q (q (q (ReplayFast.packedGroup 6 0x7b209ec00f00120204333813d20020e843238e05010a234c323866d1c0a1f043df87951f2a02149aa8475098a0fb466040858cda1f043a9877f0f5246f46788c8f010a331a09ec0090102003c0a68647027a1ce45c1923728221df41ab84f91f2a175c9de8bae827b0024040800f027a191c0a3835526090536323863d24ea05e43db814d0f0650448de8cf11096348a0a3c081028d082662a820902ca169417742099c0a0de41c041ed8cc645d406c902d13520fec193845c82a73bac19581ec827b191c31e813d0e722da45c182ab0fa21edc7ca87890f06054c21382d317f9054e60292d31829051e70288ed0f3612841ab40838c7a1f5c70286d70eb218a4324834a801f003c04193cb0275020e00487670cce007c00781470d1a0a7c04180090102123496681530412249c00082e10606037c8b1892084134c6406488e682a718349674147937a003e041801f00120204150866703d2051c3b3815327960fdc02c82270d1a14cc0d5831709ce338424882e1060643d40078fb30412083430f91fd08610b863ce82ec801f037c09c800e844f054c1fb800927961d9c041801f01021a344c98ce10279054e0a980090ece020c170801e82a7199c004876701060e840a98647003e020431e868d019219b43e1822685c3199c1d0864701021a340bcd2751c09054e0418667003e002404081790742054c346853310ba31549cc41478106007c004808103fe080c00082e127960fdc183868d035614cc937863b0566034418b84e71176051a18bc02104920dbc47285e309dd0c1e17080090106020400f87672642000410181ff0d1a4f2c0d583f7051646a436584e7028e034445d42e18002080c00480830102199c14f8767067e0e842478f59124e04d2041cff505c200243b3900101ca007c2d980810cce26f43468367259e173c2f180830dda13bc3bd8139269a0bb417a900e81070dcc0f481ff040600048fe934d09123dcc6cc8f6b1e5a0e94041835b204a1cfa170c0090ece3fd417042e985ea373a170c00920020a46040801f0cce1a3493a934d2731093e26c82ec83670c0c99d4179863a0172007c4e7001d053e03f8d79056a062c89792d482930be4538413d85c64e62091ca9f09e23f242b2407f90aa40b425740218a66048a00fc009003e06cc004801f004201fc33181259f8a0fcc09e402180fe0084004801f2796117c04083f70292049409e832f0d7e0b8c7e74125824a007c03f845f001200849e58667233e0cbc18e828324821afc265838901ba0bd43ef877c824b01fc0108009003e117c04083f7024a05240a78179065e1afc29f878105b2232a0bcc01f07ee04f403f414fa796117c0a485330c76199c124836f05824e9425985a702d6053c6bc416b85d21cba0a7c45f010218f4157800105d6242c10888351012024c43d412587ee049409ec45f083503ae7e291a280433fd400fc07f0012007c33081dd12f217cc0ee86610a5e0adc17a92c50312117c04086670fe2066c88b934d04d215cc32385cf0bd61d3454f802102f20e9a00fc0090102199c075801f027a0a7c7ed80c102661b6c0cf814e827b007c364800901d6007c040814b073e0024040807f01d6007c0b5824f0cc617bc22f866704da05941fd86eb0b4e20e452b813d04e6174c3e28ea1001612645ef426da1be441c2aa424f8cce3bac195912115e5053e0a5859f06fa093c86f414ba8221c7429082d911ad007e075807f08be0024800801f04020ff40a58663222e47fa0a5c0eb0012007c800829f04020ff47ed8121015201fc040814b06ca12b439c8b8304d2132c27592368297191c31e826d120a1e6c214879f0d2219ec3f187550db224540a5814f0626010c8d78aa684db09b441894110e3a148469d426d86f226141278356803f002403f845f003e064633180d9222e1f6200fc009010201fc0759001003e06443238b8304d2504493b82f9126109a660c8463184d064631e890502ba1e7c3d587e307ca0d242318ce8803f03ac004831f200201fc1fe869d003e48f41aa8b830e7202041bc87c509f24faa075c07f001203ac3b3816b8cce115c38c873d1132100a075c009010201fc07590010a6626a40b5939304220dec0c8815d05c20c5c44c8356832318f43cf86910cf61f8c3c087550df609a448289b3032109a67c3826914da20dc5528087150d09a68de94071522135c542416b8a660ff41b7816b22d60d3c967416ba00205ac3cd835710622614127c311226505ae075900106de0a7c12484cb07fa12cc09080a90c7a1e7c33d87e30db21bec80282f506220c4c3da814b11f1007e31e814d0c723e4c00f8273226608e43b98c5a81d701fc004808101d61d9c0b541858baa48a20b5c66708e21c6439e84030eae17540c240eb80121d9c14f816b0012400403f89bd049e117c04086670a66000c037807303b238c42788269078e14742d380ea84d309a449882f9130909a631e879f0fc61eac136890507ca09a2136c63d0d221e048de826913663322134c63d0f3e1eac8cb8f9106222a4c8058a86849f191c31e8963060e05347c9891b05f21f8c9be815b209505ae80089be80ff002403f816b036719840ee85f30a5e3fd4925416b801201fc9e5808102d606cc100939302760844323866d0f821bd4702885b1f0e09b20d9c16b00fe3fd400493cb0102) (q (ReplayFast.packedGroup 6 0x1fd400081ff07be02c447a81411362294c1398c08803b03b407481b900e200247fa838905ea06cc14f80df037a003c346801c81e3392c0788d7e803b17bc34588b1085a169c0028e83008e03d47ea8519003903b60768071037a03f61b7819b04920cfc8e8826e81db03a403883fd01da1a3418b40ed80e203a41fe836f09663fd4004816b05c20724074807107fa0dbc259816b05d60844076800f037206f4299820b000a217419780fd1336326426488c681fb311c31f8555101500763638f85003a237a038c0e90372080403880fb8ece0022038c0e900e2002432e80fb036204e417682f50372080429980ed0d161fd493a81bd06fe033c2e3879f0b9e26aa07dc0e900e206e4100931901db0fdc29994030011024e3e9873701261edc3eb82fd269e1e0c3ac93230295024e3e9812d191a263c0498aaa80e303a414f9347042206e405481bd001e01c419f824b01da1a342738489269a0952076c7d304961cdc002812d0f6e231c55586f91f0d03460968cc480e3003c0dc829f015201647fa8291001e002407483f703720804299863b1fea4d1c10881bd0d1a00142d380d105ea01c4399867910b6214486f897681a3003c14f82ed05c235f42ff800101a22232038c68d000a169c10882f506060ac4458873301da0cbc20d80fb0c320db4278851900e2011c3d787bb0baa18fc4bb40fb865a47f42e340ed8e663f3c4638d330f7609cc1a340e9801203a432e814507fa084c3d840e9828a00240a9800f01d23fd439b81bd04961f4c07680e9001e06e40a28ff5037a1cdc08980210bca08948d440ed81ae311a074c00f01d21cdc1d081bd04960a7c054811081d3051400481b9001e0a7c9208355037a1d944df83590c8a0dac62380ed03b20acc157800103fe080c2fc80e90c3e001421687c518a103a620b924106aa02a428b80fd07ba03a481940ed8c7e0fd40a7806f026e35e425782f509961a143f18c0b2612253a074c50b031e0484076894f0992227407480fa81db03b431f8d371a664eaca0640ed8fae1f4436b871101da064c43c812e828b0514004814702ca4c620ebc64101c2352a0b2c145001205949378321172105961138009028a3fd433181b9001e0a7c0548059037a059431f82e30d1a50ec00f828d05a62fd44ca81d71a250b4e6288c0b05a630d2171c5ef085a00142d383150356007c1468ee2844f002414b8145828a089c34485ef0d16139c17180cf11ea3564177cf9d28ed089e0078145037a420c10b822685530a9467c428582ca18fc06b4165a7560a1209ec7d30f3e1edc3f18783083204b49a793230279051600481b9028a1a240b281d9264222a20b2c65d056e3fa429987f50b95051614f80a902ca06f4007873702261cdc3e9868d0f3e269c9a682a90eea26dc0a286b119790aa69a6898282271f4c002879f0f6e044c3f18783269e46f420c41658372003c14f80a900b202ec0b286890d1a0a464d384e70356007c2488175051a3b62113cc4718520b8c61a863f09ae51da0b2c29f001202ec29981b9037a0fdc31d865d0b4e0592104c20f13da41e46bc416582ca000c0358e31170d05960ec8002829b33d46658c930552349a0a5ccef198a440c690413d915e3262096c7d70f6e1d643c1853d0c5a14842088cca8137026c69b412599ea332c2308d26803f06ac00f40d79f9a014e29e91ed0a4234f200fd43b108a227440b80d71199003e0dc81bd003e003c2cd85f3001219840ee910a801f0494004866300a6003c945801f046e0804890838305ea3f140408667027a3fd4141812d1c1104f6007800900a60494331838305ea0a7c88b83fb010203048ff845308be3822092c00f00a6079c00f81250d1a08dc100809186ca0ff404884ac824b007c3468009001e04949e58647010205940a59398824b003c029801f046e0a440044053801e002400f8125027a05349e586630053014c014833725160e5a029d3cb0cc60cdc1cc8053082a080c0fdccdb056d053600f868d001204f4331801f024a053480083fb0e6211640f6861701b63ecc944803a829b053498c41eda5161d3a0a6c13d028e002209ec01f0d1a049409e8667029a05f624883a8829b3fd409ec01f0cce04f4346934c827b007c346813d001e002414f80a90102191c33687bf1f2a1f043ca875307821dbc8c4892d07fa1f940a641738cda1f0417b9188827b007c346813c829b33ac68e82a517dd04f60049001001e020432386d2824b003c004801f027a0534331868d024a4f2c040939928524bdc3d0414d829a002409e845f1fea003c9e586bf01020fdc20d8417065e0b8c31e8e870de631220b2cff519c10536323814d001e002409e93cb010238140b9835502ca490442841658c8e1ea40b241738c8e19b43e087951c0a05942ec84b082cb0b64381414d801204f400793cb010238140fd814ba8521ea43d0413d8012003c09e814d200205cc333816502f21b6c800808102960df48de877d05b23e543c98a5709f245042ec8497113d05960b9845f010205941778209237a052c775877d112a0c9ca228f95099645020b9c081070e0204331817302f20e4c46941799dd60cac89041738412160c323817c829b002409e800f0102051c0a6845f02f21b94040866702e60de436d4179829a49d40a582ee829b0e1c476879b064a0d5a0a3c7f103b2) (ReplayFast.packedGroup 6 0xa410081e7012100a6004800b0046007434692cf0bc600a40d983fd09de45aa014c023003a00a496785e300120d9c072868d037204ec9a685b305420dcc00781e90532139c4d3848906a63dc47b483a506b61d0416d4029803a06e414f813b0181008e005829f015206f40dc801d001e008c80093cb0052067c51f8cef11aa3314686846509720292014c533259e0d9c34783b107860edc247836302b21472011c00f001606f40dc829f015200a47ed8121008e3fd4011800b008e00240dc8029040200741b283fd03ce003c21685ef037a0a8414c92e900920c0426c80af00ae0ac43a74057834e00b403b80e503d200142d38ee31d06367c16d81690e1e40d2024c00b008e3fd4004829f037200a40de87f305d6076415a92d90b4e2682023c01d0016002414f81b9005208041fe8fdb06ca12b40f3800f085a17bc0de80c11afa0e2419b83a905ea22c402385e721e21a52023c50f000a169c0234029837200741b3853306e1009e1109346804700f43e987d70d221d643c0814b017a1c5469693231a4d002e00e802900ae01240049001053e198c005868d07f6124c4d48fc52516445c0f68459288a0e5c1ea80db18d5002e070800900ae06f43e980490cc606e400e800f0016008c01383652262132c04d84bf1a5a34841368d26813710b403cc7d11f2a17c2013c42d0fa600dc34887d10f023e540a480d08047003c02b80e1001206e40de800b0fa601240bc809b0046009c25c807880471a443de87811372008a04dc1bd0009012602b801d0052003c0dc9001053e06f405487d3137a026c34692cd009203a61fe8365096612b4449815721e20e52024c0370b26012204dc42d01362fe455a8d391a82420c17c82e4813710b4011809b01d203b469e908305f24e32076d3230efa3e543ab40e9885a008c04d82f90e66437c10a8d3c81372fd452880d10aee1eb4965402397e634cc55580231a6d01e66898be51532345c011c2730045002e5e9800b1995015e9e58029801200a402b81472631015e01480790372003c070829f015206f4346934d0fa600f4348875500ae012417c854d014a18c4488402980f2026c07480090cc600740dc802881d3026c14b800881370a7c03c801d0d1a02ec0be4079801206e4007801d01c217bc21680790cc608a404d81d7037a1a742dc86910fa21e047ca8419000a03a204dc0e1001206e403c86630452003c21685ef003a06f400285a71e1a49bc04d851f06b21c74a178477043901e600780e1003a01e40de87d30b9a03b203cc01d0d3a0a7c00e81bd001e038421685ef000a169c6ad80ed285e0cdc05d80090372468c03c8519041207fc09540ed885a1a443c080d121063402074c9b90f79038600e81b91379002e53f8cc519a2333c1398577001503465fa8bf326462fe205ec96f12ea440c4c340b1994e32cc7838cbc80af2f4c5ec910317d500ae9ef8410803f1fd4015401d803a007c9e581b92002015c00480b10d161f8202ec5330159015e00e801f037a06e49e5800f0012015c4d48533046e03d202bc00f003e06e40de801d053e02a480093cb00ba02b451f868d00ad017600e801f279606f400781b9053e02a480080c900ae1a3424692cd09ce269c125833f1ead015e54487d300ae1c6423e840304e63e943db82110f060bc4175932302420bd4686827b19dd015e54487d3136e1edc6658cc511a2334200fc01d003e00240de93cb00ba1a2432e868b00ae3a142ba8203056e0bd44b6837f1ffa50443cf8c4518821f8c9be4057803a00240dc90012796017405886890cba00c402b83f91dd64a2c256883b0cea1104104843b2301015e004801d20020a7c02e81b9037a4f2c058868b0d12007c054845f1352147c02b4031800207ec018405798aa0dfc02b87d10f6e1e4c3c180bd0a7a256c12c8199264613f460240bd8d5e02f468340b18cba024e3458625103501c642a911102bd017600f800903720074115829f015206f49e59001001e0172024ccdf00910176125833f00ba01c40bc8c8509262bcc0948f0080e32a24142405d867e092c1d0848f1e02038404d80530f0a1d64207841307d605ea00fc0fb003a003c00f8093001206e40de9001053e02a4038868900ba32143e992cd091a0c8c1b7879f0f6e139c4d389b70fc61e0c7b48ccb198a32f465391bd0a961a82038c33f073a122c1e7865d00e23a12049c01f001e1a340de829f01521a2c07e8a89027901c6101881a803f4f2c00ec00f053e06f4054807107fa002400e866302f2445c00f80c124ea47fc22f848104961f4c4e180d0803f03a4004801d0cc626a404981b907063f647e28fdb065601c40bc81b3053e02a402c800f1fea03ac141827703562e4427180b10576007c0f7874500020a3410b80f11362377c1188a628127002400e8663033601c200ec0e9053e02a40de81b9001e03b47ed8121003a044493a80930d121f4c13e879f0fae1f443f187590f264de40a6814a81270074088927501d206e4076829f001202a40de800f012619741c182f511ea3e740b840938fa610b4186809321061f8c48b41118d1a003c076801d0d1606f407ac33f04961bfa00ec0e900e206e4076800903660a7c0548059001e3fd406f801d035602c4344801f0eca124406582830bce00c2058cff50372002402c81bd0bde1a3c32e8fc50576))) (q (ReplayFast.packedGroup 6 0x2d9a034c06901aa0c220acc963029a19b43d487c10f7e1f243a98f950ef20b7c2af85cf259e056465142df836e4c6c16b89fc80930b5c02442db80c22aea169c5350cce01842d642b18652172a155c661258a0adc2b980d521a9080e168944280c3018400482030fe24baa030c0090cce0184a21416d87be14d419f8135105a3d42030c16d00c2199c15583d70a6a199c0b680610de2002409482ab00a202042d3866103ba48fc14b87c1029e1dfc00482afa46e4a82155c68f0c2e10f214bc06f0dda035403882b482db0184004808102da12a4094827ba47e1f04040800904c304a4130844912a105b6333816d0b361a3a0c1c0b9030505b633385350b4e1a3413d800902ae02040b6427b80c214d433385a70d1a02e40a2820d801204ac0ab808102ff1ea495041458a6618342e3831d08090186004866728860024040827b02fe19840ee8061023201fe14b81e500fe1a741808b3680ff0024040829703ca01fc0a280af06c21d3a0a7c0bd0bda17ac0a2407f810204a491f87c10c7e01bc37680d5056a16dc03f81e50f3d0516057807504f2013c05041198012053a030c27b001205fc3338489010209dc15585350b36077433080090cce08340628531028a046459b858b048e50dc719919900c20c6c1cc42ab82fe0204004827b0b3609dc0ee8661017a17ac2f6866709120834062814502320d9ca1b8e33072905fe33385350b4e1a340bf429982ae0204702417f8012055c040827b0252093c702411981aa04640bf82b4829f02040a7829782522d9a13dc28504f50a4624283a8851b0774962428587ee477213dc6670a6a169c346827b0012055c09582cf001202043d4827d15c103be19b92cf06ce03ba13ec18d066e0d9c11e839684f714d433385a700121a340408277825605a45b341078616041a105c2cf16522c4c4488b0482fb055c118866d0f821dfc16791bd127105b6118816c8277175409d408782ae0204118866d0f921de43e386990f821d4c3bf808702fa0f348de8af082fb05f457383db041509be450867110190956974807482774b7c188813a83cb0b3c0f2424f859e15f211bd1bd125e2d9a0bdc009029e020438e8fcf0a420b3c0bd4231859e233a115c367072908a606489bc844f0d3c2e3421da75e51d457e421786ce2baa109c691166a1c720e2c5d3235e1e8c0e287e2841705f43778ae6810f2c2c57e808715d908267d4927083ff049c2ef41fb9232131c58241ef866e3f8a0c0c181004107b68a7822105bd026e04d934683d313447ee41e78b9e51da0ebc2d905ae207a0e9c2d90da1072616b8578837b0cc420841b99282307406784a71761069e2e780bc8337154c30a4193801200d20c7c33d234503ce7fc80f2822f12dc08b418d8a6618ba012c33d0049018603085b081e7525c079418b80e61b9a0c4c6510ae105f657a8b2907a22c120bdcaf106622c020bcc28f153e4bf20afc2cf02bd05c618e877a82db381416788c480af015c18891ae82d70b3c17f4169859e5092095c2cf025505960908376817f365405f415f945e2bd41a88af082b332e4355896a82af192c32487dc82a7199c55e414f859e24220a6c2d70ad1052e0948647055638120a4c68d0b5d051e19d841a80af174c02b4145823e4d0c08a40bf817e48ea0a0c31b23fd04f62cf943f06f904ee31e86471b9d04de0c592d4825f173c2af412da73a50fc4c8412ba7e62b6a094c2cf11c1048e1b4835f2551025e2ea80972409010e630804314fd044e410931b104504467e286b315d503fe16b882681fb1f543c840fb801226ea07ac64b09bd03c600582d700b9038629687b081b711ec20f40d1806220bc5038469142d02f629792dc8137002492c40938e4e48da048c2c316b102267e28aea80bb01744be84bb12bd017626484bd18f5015e31e922c809327dc50d89e914422814198842e808f0cc4743400f801e208a018c03108e6119c411403193fe11ac412400f88c62082005c1d3097a131c4f74009801e002c0188009037219840ee92c5053e2cdc0de818911b63f1417a83011036477429892871fea40043598105222e0ff410080ff239a46fc2b985750b721f4c2e785eb02461f443db8f950d32011c4d38686808f14741e380af0c0a092c46340318016002433081dd258a0adc0c4830b04d61aa48ee401da58a198415b818909a9002e00580490d16011c00e80890372017200ec00b003a0124345865b0d1200240188e85040607b44d49117056e511466d8fc08063002c024865b0d12011c345801d001206e44de81bd053e40041fd8fff08be00c47e28057041207640ff81ed25160f1c824904f072e0c2c0ab84b30bde02a41bf88f50a261ddca3f831323c5015e00581bd0092196c0238fff003a1a2c004829f08be1a240dc89bd01520fec2ba820305760adc22082f521ea4a2c28f84ad06fe23d44b6851328fe180c6ea8bb7042a2972026c92f0ba22582024c00b008e00249e5865d2002024a023c00b003a00240dc865d0319008e1018e8480170074007800b001206e40de80230cc626a402393cb0fa614cc11b819f147e0e0c2169373198a343417a84b91b9d011e00480231352198c0dc801d065605b2014c0af0729008e0058009053e06e400e80230d1a00a405692cf06ce178c308839502ae01341274029801606e4011801d0d1a) (q (ReplayFast.packedGroup 6 0xcbc18e85c70b9e18fc3db8e870f06056c29c862728ed014e524805280f331342df8c5080a705840bd80db0d12021c005863f287601e43db87d10f323e54029918b189a05f408ad37918a1014ea1d863f00a501e608b816102f6036c344808700160a0403c918b02fa08841788761287a170c96d811482fb18fc614894f186a0fbc5df4079a87614cc18e805f0b8e268c2e789a70c7e01e20bdc66103ba166c29884210add05c604a868e82d70f7c00285a7085a248c7bf41618d1e0fdca4a40ef87ee03ba04cc5750131014e3db8783065e014a0acd16b2552016c8bb85e7030e4c3a0a6c487237d02fe2a980be82830fd48cf83212805026631f87b70f0646f404c8b3881b70fcc23d814101b505165958b15054a2b4206bc3f50775021e3788086812b121c1d44087822e0fdc05c840506420c74a4b832f03063fe4005863f010e1a3c1408145012a0a0c36a814d00be035a0a6c6d5080a0cbc31f816101ad025664a809515890516202832f07ee002c2ba814500a61df47ca814d0daa3f3a0a6c171291a132c3608c4d04be0aa45fb411780123fb206cc31320b902fe0cd811704a1026631f8212810b036423f82230346081453d84e100ea07643f8401185ae1872005c0110012002c038c5350385015e167830f14620d444474031a1be2b7a010c1a30172200c27440119fda002e005807100121c2a005c0110d1a01c4040829f05fa191c0088031001200a480080210152021427b800b0d361ea416981b71861002e33380090cd209a443a82d72182002c3f38056810b191c04287a91892082462740858cce191c134887511ea071491b8311222900a60c68367047a087c1ca80290a2a146c06a86b480c301a41854031810201c48008021001214d416b857904363f3a010c071001202043238021075209f422f82d70f52276a010c07107ee02047fa93cb0012074c0eb84c90132117c20d832f1f9d004603880210c8e0a7c0048081010a00449e5803100c2198c2fe808880c3199c05492cd01d21a6c3d48957060d00c603880210c8e002404080bf03ad004604280710042191c14f8061006203041b981ab0cce02041ff83a9066e117c3d4858f1d86064c2488d77084a198c00891170fea3b34768905f0e520cca018c08500e2008432380090102075c01880bf971e0b92018c02100e200240e9809908be00c433180ea81331324171408580e2199c04c93cb010a1a3c21e8611259d021603880210102199c29989a9259a48fc3df8f950c8e00240eb8085079a0c2427b812e81330084038829f013209f40604099804201c400481d726320084038800903a6132404083f70a6649b40188b66809314cc45486b30b9500860388021047e0a7c05d90010152199c004808105fa01240ac836518da1a3a024c0210476199c02485c90c261a3a024c07100120a7c05d808105fa0534024402180e20a7c05d90010152199c004806101020bf4010815907fa1a741b2868f03662cc425640958786187a010c07100120a7c05d808105fa05340108049a00202a402484f705fd012604080710012400414f80bb0c8e49d429a80fb029a1ea4024402180e2199c14f80bb200202a40048061010214d429989a9029a1a3c16d86470ebe19b43e087530042026c0ac84e7029a49d416f80951e623bbc8f881eb139100861fe824906de00842f38fc9229e48f203fd0a1006602641cc4071a5d62aec03881dd0fe2018403881dd00fe198488580810d1a04ac91f87c10efe0aba03fc07103ba1fc403881dd00c201fc05f81198a623fc4191831b15d502fe396807f095204a4040827a80ff1cb403881dd0cc2020405f807f052202fe1428118810f19841fb8fc501e501c655d80870d1a021c03880d908fe088c05f81a3040a29ec26584e100ea1b8c1a082f307720d1205fc08700e202fc16e81e505e604ec1a24071810e1a340438071010212a40bd4071957601c4040816b02f704a491f87c10efe0bcc991834481430f64027827f014105ae148808680e305ec04380810c7e12141fb841b065e14fc3c0816b0d2100ee928803b03b2098c51a403b8cc601c40d8803b087901c6028807122e9021e043817d1ff2020432381530cda1f043bf91bd068905f60438d950102054c323866d0f821dfc11b40879576055c0308081030208c4106808702fa05fc140925100a208c43338761043e01c4244884082fb06041188081247e09843e04087841a06041188157010219b40438051041605f45b94087859e021a106c181049e08c41714181841a09dc396818301720a2c5608180851714cc0b08405063a017a0b0c405063a058411e828a84ef0204095923f0f821dfc13b82ae861b1e7c167945884ef020413e827686131acc89b42ff8c8e1ea434d88ed060d0b6e35991cc85a70b5c4fb406180c20b4c29a868d0cce16c2169c2db07560b4a172c7a9079a29f216dc66705ca018416d82ff259a0a7c05480810c8e48fc3d487c10ea60b4c33093190a62206c3d881110d66156c62a85c7060f0b7c60b409592c60b7c4f540858cce4b3491f87bf1f2a1f043bf864703ae0f340428095237a07b46508cb7054a2f3217fc2db053e4f2c1728ee705a500c616b803085cb0b6c17282fd91b603ea172c2db05ca0b4a0acc64702b10b96800829f0176198429887b112c6199c9a682e38102) (ReplayFast.packedGroup 6 0x1a2c01380d2809f00b4346866103ba00b4168804f0d16009c004800b0c7e14140458575177e2b9461482f9052a19441f580bd1b9e176c7d640bd8d16131c262894f0232302a045c00b004e00b402785050d16077416886610c7e2efc6148c5305f219440458dcf0b9e174c05e8c5081170b443458c290ca2077433084c7098a253c6058051038a0a5c0a78c50809f00b4346802d0d160024005804f15c9021600480758d162b92027c00b005a1a2c29a8027001218fc03a80050116314c076810b0cf61c24042804e82170b7434580850b7103b65df9083189a298c17c85d500b9022e6658cd101da2f4a03ac00b005a1a2c1688c290016009c01680750d16306c5df800b005a1a2c32881dd0cc218fc53182f902163144297808b0aea15ac4de85cf03b6302a085c2950c7e0a4c90c408b85f2495c02e81a718a101d63458c5280bb18cc965404f95ca2efc4a780b3053901061ef833f091201d201dc3f10d4100b6016805d05a2013c34480270012002c31f8535022e0a040458ae5187e3134085824b0076253c05987b70fa219ec34887991f2a1b643848755283a0104120829d14722efc110937926bd042e005802d0d1201741688c4d004e045c045810a80770a0401d410b8a4218fc869408b85021a24642803b007901760168689004e002c31f934d0116013e013802d0d12034a016c05d065e00b401380090a6a013c085815b0902021c0b08183030e05140c9819b086e4a941e38180833718fc05f41938c7e30e462484bf265d061e1978187097e102461c8adb14b60c1413985b4830f18fc3db87d10d323e5404b86990df2297c7c88273078e4f920c1c4810a6a021c1978183028a18fc60a81870f6e430460b418783020f1c95282f683070cbc60a852103020f1c1cc8a55008209cc0e041818baa193c1a183a682c3042c0ad84810a6a013c0438161189630f429084bf0e3905fe2ea923082c3009c60c415b804e013c085815b0cba05840be826d187105f631f84bf0f6e1e0c991817b897e308c0b8c46101b50586013804f182205840ad416b8c7e46aa0b0cc15181a4c8c8ce877c82b718fc60c8c27187a056623080668217013c013800b0c7e14d4629800501a630fc62684bf017d04263db844d1b9d034e0058c1a809f0174197802d001214d433081dd0d1e16740e385310ade0c8c1a6804f013d022e61f8c2900cf12fc06d405d8d1e008c013802d0d1e034c045805d00ce04240858c3880cf18fc25f80670fae1d640ac83eb1845056625f840b08c2308a02ec0270d1e034c016808b00b904262bb8c3880bb017425f8c3c811719740ee859d011603ae298856f06460d3404f831b009f013ca07409f8646090a045d1bf08be4c4c004863f013e26f404584bf01d6296c61d8bb5183e174c17c82150ca24e32075c4bf054633946948b29052a194414940d38d1e00b401380eb183204240698cb7021701ec077c77d0efe3e543d5809681a703bc06980671829034e0ac848101a60f1c21e82f681a7042406983b50396331c1fc810a82b3303460a8a47208a01ea0a2c48107f6042e2998a2b23fe0c8c11340ef983204240778cb714ea09cc1c240ef821218fc29f87830f6e03bc084c577182903be29f877d1f2a03bc27a9407182903be069902b14f103ae0138c11004e00b434791bf08be4c4c07580ef0cba07748df92c5021204148e0850712c503ae8df845f2626027c07580ef8c7e036c60640eb81d6303204fc59d237e077432e8b37258a0c04085931725f6027c7e2839881d712dc075877d1f2a0a945d740eb981e0ff429e91ed0a3e056460b40db8ca213449c293b081b315b486a8b36813318fc04540798baa151a016c02700f219740168259013209b41d740bf8f6e1f4434c8f95012d026631f9313237e117c7fe895b0fa23e5404c833117fa03649d840998c7e2fec60684d1135d008e24080230fe100b603c802701323ff429a8fcf010e117c016405d8c7e14d43db86910f061d5462592b1010e117c02e40998cba07742ce853127c501e629a80270016092c19f83df124601e42d380051ea501e60058535004e077403c87f10911021e2ba8e85000901e61ef833f05a246fc03ac24b269a248c7a8405da80a3062016c63f0f6e1e0c045853d0a423052013c0270d1a009c148800b004e045c142868b090a18fc29a84a9000a169c04383f70132106c197831d005a01e40ec84850836105c35b88e509ba3f1403a82b3044500b6242868b0012083c0168693056a02fc02e8fce817f105c35b84dd09b1026629a80050c7e0fdc20d832f063a026403cc05d00f1026620b86b711ca137413c4087890a18fc927842300ba0cbc03cce871899014e0028fce804f02643448285004e014c6ca8087001602fc4d3942f0c7e01e205fc0090d3a1cec19b82c121e22bda04cc171004d014e6ca853301dd009e1428053022e021c00580bf004e3654004800b0d1250ec31f87d11f2a0a0405480db01321cec4d38c4d1fde314204cd43b0bce0b0402a8c95261e026430f40dba87618fc00487d11f2a1a4438380a9028a05f41fa923d06aa3144917829d1585009e3448d9507ee036c18b802681b7268c0be40bf8016021c08b8285017e14d406d84870cba03aa06dc5ef02d502fe2998d95017e453c3b88536817f0fdc4d180bf02fa121c74f85750836)))) (q (q (ReplayFast.packedGroup 6 0x1a2402980d701b2037c46d8535000a01c41fd865d263216ac11985ef1f8a1fd457588f5009e0b54445404f84da013c1d78f5c81bf0014038865d0916279401686892632044416a816c81b300144ea800501b21a244ee40d9800a01c406b80530bf6036432e83fb04da47744ec40d9853e02a432e848b13ca00b498c811102da06644e7919113a1035e344805327960a7c00285351dce19742d586f70059034e3278651140501c6002807081870b2c55f40bd93aa0b2c56d40b385962b5204fc2cb15c5026631f80db13a1022e07791bc80f70b5444140538e92001440e82cd1349013e29a81ce805b00b4809881a805b0ae415b90f301bd009e27389a71f010016013802d009e014c03d8689001218fc00280ed01ae02fc0594005804e013c344802d00a601ec002863f110e19ac44540858f561f8c04b407b8d161a2400280090c7e46fc22f847900f6021408581e10ba648bc1aa858d0fae1de404594770a0618a407b854c8117132c26791310265021600480ec80f718fc29a888b10fa220c444879f0ba602643d5922f065e04d41aa838f078e038c8f14053804e00b402780850d160014004808b00a6042c25f858c80a71a2c3448005001214d423c83f31722021c19783a900a64ac418d877d24ba3e542659407029e130403d408b810a1a2c0458005013d022e3458689000a14d423c83f31722021c197810d0efa3e543c9811911121f9444340858d1619743448005001207748df859d08f2021404f80bd01160a3421c844501b1027e43e84bf110502160ee8b37258a0c04222856d0f4e4664a1884e30e9e3152028c8a7097e2322027c0270d1600b4013804f0d120014004863f00a2051406788f505dd0146344865d001214d40ee91bf0b3a117c04280510c7e0b3457089e31716053ca4f8b0a80a30b34004813128b2071c028809f0ada1e9c3fa8a4a810b001408c8005117646fc22f8689110618fc3cf87e3249a05ac18980db0d0e174c45b404f804e013c042408b859a15f2042c689000a122c8df815b022d013e013800501a60a340458689005a0024027858d010a0b3489240858c7e021406b879f0fc61eac04b8160810b0214050c63f01b5013e004858d00120014344804f01a60a3406b80a1059a2b840618ad681af15dc05940d39afa04dc06b40c38ba61a843f1877f28a649ac1978108809f053c26084c300f6013c1d4810901862922045c0270d120014045848b237e034c08b408b804e1a24002802d0c7e022c0b28889110621fc32884d128f505ae06d88b482cb0fd400280091112220c43f88490a46174c261865109a21a8440492670fc652341aa871310e60594259410981d2462a045c005111502161668b1280f70b3457a404f859a2462016c0270d12013c345800500120424045816b021603b40598577005a02142ea864f0c7e0b34077846f15b601ec25f8199065e48c40e883c71fc604ca045c0270116013a084c0270d12013c3458005001218fc045816b110e042c44585770c9e175444184bf021105ae23c83f3083614cc2fe831b044e4972045c1dd237e1674297838d1fe1013e013868b0116009c3448005009e056a0b0c2cd01b62c3a0adc0050012034c076817d0b19053e1668b2881db0b3457140d3911605f4441408b804e1a2c04540bd859a0872045c005004e013c3448009022e022c05e814501da00240028689017a034c0a2c119026612dc2c64133859a2b6208cc881096e220a08bc0050012042e215887c81170014013804f0d12002404580a1017a034c076c2cd15ae2b8c0b58ada81a721fc441816b111502160428ad2817b221c059c2cd15bd0286356808509820b344414085859a21ea029c0850982014a045c3f522d6179c7e081ee810b1c8c592405395e20b3444b404f8cba077440d404797c206f2016c63f098a011a015c65109ae12e4a3b402780120014a214019919a12fc4554005805a1a34016868b003214d4002804f010a009c005802b00a60374110818c8057306c01584c7098a253c60581a300a23e9a042c02d0d1a0064027802d004e1a2c00580850a6a001431f8c5314c6061462640538a6a092c029408580161a2c60d8535000a022c2638c0b0056253c114819e8057306c25c8c34803300b4346804f010a2cdc18082f50cc207740d8802d05a21a2c01380090016306c05e80d30142053c057843d15ca14d431f86910eaa037400c894f016600ac1978c53071e0d54310402b882200ac1f4825481bb18fc3db90c118a1034e016868b001614d4013824b0cc207740d88b370602306c05e863f1f9e15d43db878301ba14bc02f83231fe102f626380bd015e10f44a740bd95121cdc099838b22e620ec191865e810b00b4346804f166e0bd401682d10d16009c005863f0a6a306c05e808501a61f447ca810b18a630a4328900b235e412c61a80ed0031042e29a863f0d221d54383824b0132117c59e80a90166253c0d192a681a70bd431f80d3185219448059411209630d462880ed89960932069c53504963f3a05ec00b004e00b43458661009e2cdc60d83010362131c05e80af129e067c11588f1259d02f62628c0a811713141988fce809f00b4346804e80a714d4029404f809e00b43458009001618fc0458ae5177e313462982f9052a193c29085d50eae373c3f1877f0f72100403d408b805a) (q (ReplayFast.packedGroup 6 0x175405f805d09360224496407180a201946ca8005019a0014028806509024c4c6ca800b0d12021c62280bf18810196002806500e230da044c2f505f24adc5f34071800a0334002800b182605c46104065800a30dc028800500ca12dc2618c2d0aa2251a032c051029a00143448add188a310461086432355017e7e292ba80a719742ca92bb03ba16ea028c3ad008e013c02385a31d0a122c02385a300f9013e29689a88093190c56e4047800a2b741668884805323d40678f3303d63bc2013c6410c862b5200ccd511b9d002e320864315fd001600c868d000a01240278019004e011c038800b005213dc800829f017616e40284029a0020a7c05d84f70b7200a429a800701b9014629a824b000e3f3a023c0190d1a011a026c02f0569011e024800b009e001400c802700e2011c2f7842d0a6a16a42c489df009a000490f8d9f03ee026a026c5ef085a3bcc40981eb1b3e3eec04d4047853e02ec80080290d1a14d42c487371f9e1c7429092e2804f009c46d80270cc2013c0248005001614d4026805127960a7c0e180a909ee13944ef80f702224034544804680a3013c0138ee7053d011e0238116809b009c3308019000a14d4297881b0c76077c02681c309ee1acc18482b100be17ac11e91570fee20f2026c04f004e1984297863b1b0a0a7a013c01900920014005804d0cc6014402980ef004d014e512826d0d1a28a2028c767009b006402480050a6a0134032804900160014013c68d014a10b4013839101ed01360248005021200640028071005a18d434680050092002c29a80a50b52009c3af803503e608ec71888a8804f022c5124019809e009c1fd801923ba03ea00cc0270756009c1fd866300920014005853500a208cc032804d0032504407b404d944e0134a084051809e009c1fd866300920014005863f0a6a4f2c119806500a203dc91b878301a61eda028c0512822289a013c04f053e02a40298049000a002c0448661004e400405d82db0a6213dc07180e909ce269c068857503fa07e404c9347222e20547f880011b050266272803d0c7e1f4434887630eaa030404c40d1807a5042060d34d0819009e0448661009e01c414f80a9009200140058535003a0004049848d259a038c01381fd018204447e2824b1b25009e024800b009e01c414f80890126123496680050152038c0299319004e0b6c08b80e901f2306a049d3cb1dcd0226027829f01520124002800b0112024c05d80e30af64cfc69380a11995024e027829f01520124002800b01de024c9e580e2812703bc0684089809e0a7c05480490016022480080bb012503b61fe8af721e212b2049c03d012503a66678cf9014234aa044c08901d9009e21e80e90c2e009a076c04f053e02a40058049000a03b2044c005009e01c4024800b279604640868a1711e6014450394110112289a08cc0b1021b034c086411785aa2272086c2d50b821c72085c2d5111903be2bd80ee821314d4032410195462a340508a7e81ef0b5446e40ef85aa2362076c0e30126006616a801881c7285c4fd80a1140d034e16a81f081a34cdc31f8a1700a203449d88a0681634cdc50b805101a6034450384a31395029651482d511bd026e2f7842d1e6902664b780b117a5024e31f871d0d2218b429087551996049420640898442453c26982f50fd6417203dc2f9099e07fc093862a80a701243474051942e130c479404d942e12fc4fd40498d161a24029804f0092197400280512002244c4b1850907fa13dc119804d07222582028c05300e2012432e800500a20ff43d8807b011214c43fa8fc5095a2bac26587f90a9e059a044c2d504dd01ee284869706ca0222028c96318aa10f41e3807b05aa23042c282750c16485c3d5832f0efe085c91b805080f701ec4f884b9141101ee25b84bf13dd013e0029022809301c432e8005009e01ec8008ff50d12012404c8677248a14c446d84f723ba05bc61e83e90aea400431f89d50126251460f80cf185628643288235094e1c743f18c3b03da2ed2049c09305ea0be41768bc881330a7c0548ff50cba117c240810505720d7417a84f70126029460f40938c7e32748058ca88093013c03d865d01da3fd414f86770152001429a85ab11b6012460c80a1184d0126027807b1fea03b432e8677053e400429a80050b56236c27b84e70a6247740b783e9015218fc07180930202012404c80a104ea06e44a080cf01364bb40cb8eb0812715d480082b90576099c034855b06160c249c9864d0422174c0494049809e01ec7fa865d01da01c433b8535000a16ac46d829f09ee27ac80080a90aea445c27380e30a6247740b78101009203bc156919b0556173c04d8687032a1932077ceb7032e24fa024c2f505f20adc4e282ed28222f3c0ef823b009103b603d804f053e02a432e8005020a0d7427b848108be3fd480080e38c7e038c0508941019e1b12071c63f13d61b1449f40df86ba04142d58676814346d4189919080f71a24038804f00a601ec240865d0cee028429a80050b5615d4165863f0f6e4304570852f135102862ba80050c7e14d44d28fcf0cf61edc10d871b2182276c0c6821104421db44e3407b80a6001405e807b0186028406cc2cb15ad01ee002807b0133026406bc46113a101ee00289ce80a7197402784870a6a00143448677050a16aa027c0d900f6) (ReplayFast.packedGroup 6 0x84006800b0082011c029865d00ae19dc02a80c501aa44bc03890a103523ee47dd85e719b646941dd801300362712038c11f225e03543e68247222246941dd80bd00d6030c153406b91c6271c4e7807b13a50196911901305d5015691181e300d6096c02a405780b6213c006401b80ae006a02dc65d1f89014e005800d0082014c33a910080af015c165890d099a243a02bc8e9099a23aa029c339008e031408d807f01aa047c0d6809d011e0e62023c3f70d1e121c0a3404180160eb201bc9cf13a247bc4ea400d800a021c005c0210376001400586890d49002e01081bb001a002a015c4c7017d002e01081bb0015008e133810680171a3c0058023008d002e005868d004206ec015800b0d12001401b86a700a612fc26084c311361b0c3788560806f00ac002800b0d12015c040884b00a500ae01081bb00161a2406c400b804206ec006800b0056039400282a1006e160c03280411a3e33b44008c8b1a721dac66180810c8e19b41f58769159a47c43e08fdd07ce03d412b83a30ea60f2c1df80a7159101060328037001600149a68041010230842c18c3700b607a2032c005188a00146108005186e00dc0058071237e117c032407189a20014005805b006e160c6208c1308c201c2032c0050b06016c98e818880b70f246014037800a1a94005802b029a3a7c2438575000a05046228c41096a1754a0387e70d3230dc0da8c02801b0014006400b800a002c006c68b0d49002e0028c4500160014352400b800a30840028c37004200ac04a803706e60014005865115ba1ff43fd8c411826175452384bf08c20fac050803b0fc602ac05a829b0019015e2b18cee80a722fc69040378cba07742ce80ea805700840dd8046804300dc03a802b157600dc34680990056016c01b80b700ca00840948081247e1f1c34c805302ae015c70284c502bd016e0158037016e026403280210252022402b8299012e016c05c8ae101022cfc51e82f281730b3c0154097897204a4040923f0f7e3e543e38699059e2c7c04b8b1a804302e40104065813202dc0158081006e01940a5848507ee051a032c099016e00ac040803701120a4402b8129247e1f1c34c87c1273228640f2806501820b3c0fd40c1825a0c4406040578252020491f87c70d32015a04cc099005503063038b170baa264205cc0b9067a47a2015c02b006e02ce3458d14815b05dc129402b806e00ac03ac0b708fe0642015c0b3015a014c015405192de08e4630402b805601d401b402b818200dc056868b18a61a2c626868b18521a2c66c8651106601440668c1b18161754262802b1b9e30d417a82f9256e2efa066c7371836253c605867b0baa373c36c831302a10146419868b0ca233640668c1b0baa0fac0158c3500b628fc6288525177e0f1402840cd8ca2306c4a785d5098e286401587d11b9e1f8c61a879305f2019408a8bbe80b714ac1b4805b044e062c98a8224818300dc34680370d162b9401b868b016e12141d480210c86043a05bc0370d16510a059c68d006d02b600280370d16311a032c52b024501465df820718a100de01b80511a2900de0328037059e2b6a032c037016602b403280d1010201440229443068a3654324815302e502b601b8065059e02b425f80512886365456a40ad80ca00dc16780ad05e604ec56f4065816600dc040863d00a204aca21923f0f821e7c25f806512a102ce01b8099800a091201bc051187e026401b80dd01a603440288ae5008a31346288643129e193c2eb84c328ee03343d9409980a22b9401b8051000a311c05b8005188e30a432180db01664d3201bc05115ca026401b80ad80a2080a01bc05118a6298c04c80d90c8631342ea864f0182314401b8bbf015a510c4a7917509860ba201bc5250c9e17543218295040e085417387991baa04843f380371ec21a02060c7ed0a5603a425f80c1183503a6626864f18a61754a3b817f099e248c0e68c34816f12dc25f84c1016d026602880dd288630a46298ae509a2194432180e9189a450c04c81e681d330a48d58079096e12fc05bcc0b186a02dc60d40dd80a203660028c4681a714ac4d440d18b42186a066c66301c10306295926e816f0fd41d4833d092203cc05b40b38b4201f2032c12b010248fc3e0867900a201940b480b91f55027e1b280ec813319842cb9101190a50ec05c83f7080a0a1c20e40898b2e4402032c33d07ee4f5405b830c80a719842cb8804806f00dc296926e80a3014c05e80510d12027c4ee405180a6014404c8089096e12fc06080b3090e019419a40c1939e274c2438064811301440298099153a1974060802701120b2c56f857f017d02264ec8089235615d438b89d0818302642fd80530512014432e84870cee2a742ba80651b2a033c273808901b20b2c13a8adf1a9a46aa044c9d90112269204cc053000a021e3a389d680cb0cec8cf405380a2197403280390b463a7c33b845f00a6307c6088adb004e194404385108113190c05f405380a201942d18e9f00a6021e8808ffc80a7197403285a30cee117c0288e9f00721a24013805301b6309a006c00d0f71014e02880650b463a7c013865d0cee117c029803901123e74043408982f63052043c5d52356373c18984fd22022ff2038c501236e501a032c68900a2001403293130902021c6ca800b00e2347c54d8d1b0c9e))) (q (ReplayFast.packedGroup 6 0x2efc32083ee801b400405d80a900120a2422f81050912008c28a9053072a03c49cc80fd003d001e00180010a52001c8bd91da800f002c0018047003a156c2ba800700022a74004803503be06fc33091db07ee0e8498c83fd0d6644dc0068fdb0aae265c6be82f5001d00361d08009006a06fc00682f5093e4444007c0cb10560b5c05280fd117202b2006c3a1001206fc14482b9250e0862003c00b000600040238a9d0126123a000c00b000614c43308009001e00042d893e28003002c004800d2002011c05d80a9001e01340028037000613dc0ae81df000200640bc85b1000e010439c8c46803302ec054800508be47741f48009000e304c8a38c46801f0014006868b0016011c05d80a92002251c6098c210f4a30da006c00b00120014009868b00160034001829f0cc200240e184f701524f2c0028013009604441ce848b0cee15d416a88a2801b011c77380038016002400c9001005a197400180450019000e010800b0012006480093cb00060b5c16c800e8007400400681bf00120a7c01680810cba191405493cb0cda1f043e387530d3200940eb800305ae00ac26282d313f2267c05189f480570b640894003a0024f2c004802d0c6a191432e800d010200943af800305c2032417a813d1c09000e004875f037e000c0378ba51fd209ac80440218016002400c9001005a197400680450016002400c9001005a19749e583a10016002400c9001005a197400681bf279603f4144848f0b5e0082012c0090b5e440200fc737136e25bc53f80510086351a00dc9b713f500660058025007a00640408009002207249cc40198016006c0df801f0012015c01580570036002c02381bf003e009401e852d0a8a1a349988009007e1cdc14480fd13be01540f9810300660d7403681af056a19141d882f5085a006202ac75f00a9015e023801f007a02a461f8c290142306a01fc10b13bd00f6005801b004a011c00f800901760cec01e81d7007e1a342d7807c807f02ec040800902ea074c264808c807b00240df803d00571a342d7828901fa4424015403d801202ec01a805900ae05d424881ab00ca0b84181919f093e04e427389a70196050c40b40258036002c00f8009220216bc346801b0016011c0df801f004a00f498c83390c8e02040548009269a19b43e087bf0ea63e5401f80650dda027c100896305be04bc967403f8d3a258c041403d8016006c00f8047004a02a40df80092632440419c85af007a1a3403286ed0202038c244934d04e200fc04f8200807f0ce401f92cf09ce269c3078f2a807b1a7427285b90d1a4d342a6803c804b002405d818f004a05242484057821602c201ec03d199632f4653896f19be193c3ed402994c619046058029129d01562d7828901fa00ae337809a805309c411c40218cde3cb200fc00b003606fc00d800b008e002432e8021005a1a24345828906ba038406a8105250e50f44b184e70cee15d42a287f5003e033c4e282f5202600a47ed916f0b9e3e7434287e3005619043cf402b983209947f0402989ce457c86a90cb005201ac4ea40218cba00247fa802c8037002c004801b0042011c054802b00a71a340264037943e020401b404d800a012c16b8cef198a0284690404b9402284405089f2808f0a7c005402b8016006c0068009000a162414f80a9017600dc16b800b053e02ec3e980090b1200144c78d331a7200ac66240419e5a07dc6cc4037940223bc50f89f3098e4522010c00b1fea003200dc6890016003432e800901be0a7a006c009000a0034009c013143e0b5446a401385b203fa006c0090cba00b2005c00b0166003400989530036198c00580210cee12041d640218036003400585951376010200dc00b1a2a003454e800d0026006c9298953001a006c8be85432805006e00680130016011c01b804101ca00840068013027e002c11786890cea006c12e90a5051e500497781a10096336c2f384a5057a23d405e80cf00a63df427f8ee0803700dc00686750a8a1504005865d008200840068013202601a43cb86890f621fd400d84a521aa45ba00dc0cf09ce17bc47a802900363e0a01bc00d0026002c01b8047808a16ba01bc04101ca00840068013027e002c1178689006e1e5c2a080470cea013402b90a5047608fc0d28054809b4284000804d02c5015e436800d0d120084009865d0016010408e80d500ae0f7c07280050eba078c5d380730f621fd427780bd11ea033c3678d9d1eea3df41ba867f0d3d015e3fa8aea808f1e5c344865d033a19d402382b680ab02f447a80530186006a029cd9b0f9e37fa023c75d2446078c5d3921f00e64944120943709de05540ea8063019e23d47be8e2f1eb63e0c2038264806f1514006401b817a035c4e740138016004c3448d14802700340098661001600dc005801b0082120468a401b801600340098661003600de9838d148037006c00680130cc2017c244401b801a011c02040138082002c4dd868f00a61974010800b001a010402380570cee015400982b705ea0c0415d80c70036428497787610a823ee42f787b10bce00a401b401b8042002c006805300b6197402b867700aa004c15d82b7060201041ef804701ca00142a080c50f62047c3fa84e703ea033c2c590bf0bde23d46ce8f5b1eea3df403b83750d3d004e020800b001a015c02380c50236) (q (ReplayFast.packedGroup 5 0x2c32180010d760afc165868b136a2d3c00a8b510072003c003801316a5001e2ea807916a2001c03e8b48802b000400282bf001a002c35d868b169e190c29a801316a61e34045400d80022852005c0050aea000415f82cb136a168c2ce8b5101162d4a002c001156e0b0c16389a515ca0bec0028add001a002c2ce80308017000455b82c715ca0bec35d868b15b6002c2438481002a2b52005cfc7006100160008ab7058e2b94002868b15b500160008ab7058e2b9416189a50b46001425f807d15a900160008ab7058e2b9416189a50d760bec01c800f20ba1fac39284d10b46194c00281bb14590016432904b032e009c0028906800700040018009136a08b400c8b4f002209d40058b511fea2d2425f8001001226d42c2863f232e1edc1e4869921822d1c3038b550b9e4b3a00ac159001d004e0008fc7002a117c243801a801700040018019169e00244da822d00221e1c5ac81bf001615d42bf8b5300260054243800f002e2d22005c001000600645a78011001226d413a822d0f0e2d64520828900162d4c009859508be121c2408d4f00372d24033800e801700042ea864f00150066000800300121e1c3458b588017017404282f500163492001c00100121e1c16189df00061a2c4ea40038586002400c89d90caa004417d85d50006006c2ba81bf133a09cc22383c92202273200dc00900ba06fc4ce40038586002400c80010005006600480010f0e0b0c4ef82c5103a00640098fc70aea3fd44e784bf058600444eb82fb0ca6006c4ce863f139e005c0078dcf059219ec82585cf0ba6274c38d84cb13b646c42979153024241644e3401b8c7e09cc48d904b232e1c8427d8318803300242438481139e003c00bc4bf0c8205c2009c659260d00460008b5700220afc57140118012277400082c316ad003e0078ad700020afc5a5400f800200244e882c31695003631f804880171bd43da400787d612fc26884610d4200ec56387e30fd21d4c3bc91030a06005c39580e6800b121ca4b86370ced000e4eb89dd136a276417d90de8003000446d8003009e0002001c001001603ec0058009000a51b2000c003000e12ac00040078002002c00280090d12004c02380a90176014a000c0030002476c8be85750016000c3308001008e001c05d91db0cfa40040548009037e14a40b787b1222e1acc00692c5056e0aac2b980d5020a4a1c01782f51fb60c042e7874d153e003c008900e801f0a242dc800f269a277c28e80af0052329c6688a7f0ca20172007c2a7003500362ba91db0176400400481bf0512077c2ad916f1fb6003403086df250e003c0088218801f253c6148c1b186a) (ReplayFast.packedGroup 1 0xc000800716f20014003c00b0012001a005c00d15c9000e3448002800f277c0008090800b00240008786800700440018005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39539 : (runProg 6 (evenMask 217) (s39539,get4 s39539 0) p39539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h63 h64 h82 h89 h94 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z999 82),Z5159,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2141,(R (R Z5656 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2888,Z7038,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4841 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1221,Z5277,Z1221,Z1221⟩,⟨Z2278,Z5734,Z2278,Z2278⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7290,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4933,Z573,Z573⟩,⟨Z1590,Z5377,Z1590,Z1590⟩,⟨(R Z2475 u64 64),Z5819,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3550,Z7663,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),Z5037,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1945 u54 54),Z5477,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2675,Z6835,Z2675,Z2675⟩,⟨Z3778,Z7849,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,Z4758,Z141,Z141⟩,⟨Z1058,Z5183,Z1058,Z1058⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5674 u36 36) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2933 57),Z7123,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z386,Z4861,Z386,Z386⟩,⟨Z1341,Z5295,Z1341,Z1341⟩,⟨(R Z2319 u61 61),Z5756,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,Z7397,Z3353,Z3353⟩⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨(R u97 (R u65 Z1695 65) 97),Z5395,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R u57 Z2509 57),Z5841,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7715,Z3615,Z3615⟩⟩,⟨⟨Z795,Z5071,Z795,Z795⟩,⟨(R u7 Z1986 7),Z5496,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2705,Z6884,Z2705,Z2705⟩,Z3821⟩⟩,⟨⟨⟨Z247,Z4780,Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5210 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2222,(R (R Z5693 u36 36) u100 100),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7199,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4880,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u28 Z1398 28),Z5321,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2362 62),Z5775,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,Z7465,Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R Z4993 u36 36) u100 100),Z653,Z653⟩,⟨Z1765,(R (R Z5419 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u82 Z2590 82),Z5869,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3668,Z7788,Z3668,Z3668⟩⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),Z5097,(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨(R u71 Z2022 71),Z5536,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2745 u61 61),Z6906,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4803,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5255 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z5715,Z2243,Z2243⟩,⟨(R u121 Z3059 121),Z7266,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4905,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5359 u36 36) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2434,Z5797,Z2434,Z2434⟩,⟨Z3498,Z7487,Z3498,Z3498⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5012,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1899,Z5457,Z1899,Z1899⟩,⟨Z2655,Z6725,Z2655,Z2655⟩,⟨Z3729,Z7820,Z3729,Z3729⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5138,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R Z2078 u100 100),Z5562,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2852,Z6968,Z2852,Z2852⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4739 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1008 82),Z5165,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2154,(R (R Z5660 u36 36) u100 100),Z2154,Z2154⟩,⟨(R (R Z2902 u54 54) u64 64),Z7073,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4845 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1230 u96 96),Z5281,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2289 u100 100),Z5739,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7300,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z579,Z4941,Z579,Z579⟩,⟨(R (R Z1602 u96 96) u127 127),Z5382,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2480 u64 64),Z5824,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3570,Z7683,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1951,Z5482,Z1951,Z1951⟩,⟨Z2684,Z6852,Z2684,Z2684⟩,Z3784⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4763,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1073 u69 69),Z5190,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2196,(R (R Z5678 u36 36) u100 100),Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z7157,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4865,Z440,Z440⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨Z2336,Z5761,Z2336,Z2336⟩,⟨Z3372,Z7436,Z3372,Z3372⟩⟩,⟨⟨Z615,Z4960,Z615,Z615⟩,⟨(R u97 (R u65 Z1703 65) 97),Z5400,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨(R u121 Z2535 121),Z5847,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7726,Z3632,Z3632⟩⟩,⟨⟨Z806,Z5079,Z806,Z806⟩,⟨(R u7 Z1993 7),Z5504,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2714,Z6889,Z2714,Z2714⟩,Z3826⟩⟩,⟨⟨⟨Z270,(R (R Z4787 u36 36) u100 100),Z270,Z270⟩,⟨(R u7 Z1137 7),Z5215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2230,(R (R Z5698 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z7227,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,Z4885,Z499,Z499⟩,⟨(R u28 Z1403 28),(R (R Z5328 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2368 62),Z5780,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z7470,Z3441,Z3441⟩⟩,⟨⟨Z663,(R (R Z4997 u36 36) u100 100),Z663,Z663⟩,⟨(R Z1790 u36 36),(R (R Z5444 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2613,Z6457,Z2613,Z2613⟩,⟨Z3690,Z7794,Z3690,Z3690⟩⟩,⟨⟨Z917,Z5105,Z917,Z917⟩,⟨Z2044,Z5544,Z2044,Z2044⟩,⟨(R (R Z2767 u118 118) u125 125),Z6912,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4807,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5261,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z5720,Z2249,Z2249⟩,⟨(R u28 Z3081 28),Z7272,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u28 Z549 28),Z4912,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,Z5364,Z1487,Z1487⟩,⟨Z2449,Z5802,Z2449,Z2449⟩,⟨Z3505,Z7601,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),Z5016,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨Z2660,Z6755,Z2660,Z2660⟩,⟨Z3738,Z7827,Z3738,Z3738⟩⟩,⟨⟨Z970,Z5144,Z970,Z970⟩,⟨Z2083,Z5569,Z2083,Z2083⟩,⟨Z2858,Z6985,Z2858,Z2858⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5172,Z1023,Z1023⟩,⟨Z2161,(R (R Z5665 u36 36) u100 100),Z2161,Z2161⟩,⟨(R u128 Z2912 128),Z7079,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4851,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1234 u96 96),Z5286,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2293 u100 100),Z5744,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩,⟨⟨Z587,Z4945,Z587,Z587⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5386,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u128 Z2488 128),Z5829,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨(R Z1972 u110 110),Z5486,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2691 u36 36),Z6858,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4768,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨Z2207,(R (R Z5683 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,Z4870,Z456,Z456⟩,⟨Z1386,Z5305,Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),Z5765,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3378,Z7441,Z3378,Z3378⟩⟩,⟨⟨Z629,Z4969,Z629,Z629⟩,⟨Z1729,Z5405,Z1729,Z1729⟩,⟨(R u121 (R u97 Z2547 97) 121),Z5854,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3644,Z7730,Z3644,Z3644⟩⟩,⟨⟨(R Z810 u96 96),Z5086,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z2007 71),(R (R Z5523 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2718 u100 100),Z6894,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z3830⟩⟩,⟨⟨⟨Z293,Z4793,Z293,Z293⟩,⟨(R u7 Z1145 7),Z5233,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2235,(R (R Z5703 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7241,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z518,Z4890,Z518,Z518⟩,⟨(R u28 Z1409 28),Z5338,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2407 63),Z5786,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3452,Z7477,Z3452,Z3452⟩⟩,⟨⟨(R Z678 u30 30),Z5002,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1808,(R (R Z5448 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2632,Z6529,Z2632,Z2632⟩,⟨Z3707,Z7808,Z3707,Z3707⟩⟩,⟨⟨Z940,(R (R Z5129 u36 36) u100 100),Z940,Z940⟩,⟨(R Z2055 u36 36),Z5548,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,Z6931,Z2826,Z2826⟩,Z3873⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4811,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1193 32),Z5268,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2258,Z5725,Z2258,Z2258⟩,⟨(R u128 Z3103 128),Z7277,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u28 Z554 28),Z4918,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5368,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z5807,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3524,Z7631,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5022,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1921 u69 69),Z5468,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2664,Z6784,Z2664,Z2664⟩,⟨Z3756,Z7837,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z978 28),Z5150,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2099 57),Z5574,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2873 u127 127),Z7008,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5178,Z1046,Z1046⟩,⟨Z2177,(R (R Z5669 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u128 Z2922 128),Z7117,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4855,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨Z2304,Z5750,Z2304,Z2304⟩,⟨Z3335,Z7378,Z3335,Z3335⟩⟩,⟨⟨(R Z595 u92 92),Z4949,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5391,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u128 Z2499 128),Z5835,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3595,Z7708,Z3595,Z3595⟩⟩,⟨⟨(R u32 Z777 32),Z5052,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5491,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2697,Z6879,Z2697,Z2697⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4774,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5202,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2217,(R (R Z5688 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z7194,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,Z4874,Z479,Z479⟩,⟨(R (R Z1390 u89 89) u92 92),Z5316,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u62 Z2354 62),Z5770,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7459,Z3386,Z3386⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4976,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u97 Z1744 97),Z5410,(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨(R Z2581 u54 54),Z5860,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3651,Z7778,Z3651,Z3651⟩⟩,⟨⟨(R u82 Z901 82),Z5093,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u71 Z2016 71),(R (R Z5527 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6898,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4797,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u71 Z1158 71),(R (R Z5250 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2239,Z5711,Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z7261,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z529,Z4896,Z529,Z529⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5355 u36 36) u100 100),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2423,Z5792,Z2423,Z2423⟩,⟨Z3458,Z7483,Z3458,Z3458⟩⟩,⟨⟨Z689,Z5007,Z689,Z689⟩,⟨(R Z1893 u33 33),(R (R Z5452 u36 36) u100 100),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2645,Z6705,Z2645,Z2645⟩,⟨Z3713,Z7813,Z3713,Z3713⟩⟩,⟨⟨Z948,(R (R Z5133 u36 36) u100 100),Z948,Z948⟩,⟨Z2071,Z5557,Z2071,Z2071⟩,⟨(R u63 Z2839 63),Z6941,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1209,Z5272,Z1209,Z1209⟩,⟨Z2271,Z5729,Z2271,Z2271⟩,⟨(R u62 Z3189 62),Z7284,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4925 u36 36) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5373,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2461,Z5812,Z2461,Z2461⟩,⟨Z3531,Z7636,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,Z5473,Z1931,Z1931⟩,⟨Z2668,Z6807,Z2668,Z2668⟩,⟨Z3762,Z7844,Z3762,Z3762⟩⟩,⟨⟨(R u28 Z988 28),Z5154,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2121 121),Z5584,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2877 u127 127),Z7028,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4485 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4723,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1000 82),Z5160,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2145,(R (R Z5657 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2897,Z7042,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4842 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5278,Z1224,Z1224⟩,⟨Z2280,Z5735,Z2280,Z2280⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7292,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,Z4935,Z574,Z574⟩,⟨Z1591,Z5378,Z1591,Z1591⟩,⟨(R Z2477 u64 64),Z5820,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3563,Z7668,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),Z5038,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1948 u54 54),Z5478,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2677,Z6836,Z2677,Z2677⟩,⟨Z3780,Z7850,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z162,Z4759,Z162,Z162⟩,⟨Z1064,Z5184,Z1064,Z1064⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5675 u36 36) u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2935 57),Z7127,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),Z5296,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2320 u61 61),Z5757,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,Z7423,Z3355,Z3355⟩⟩,⟨⟨Z602,Z4957,Z602,Z602⟩,⟨(R u97 (R u65 Z1698 65) 97),Z5397,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨(R u57 Z2512 57),Z5843,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7717,Z3616,Z3616⟩⟩,⟨⟨Z797,Z5073,Z797,Z797⟩,⟨(R u7 Z1987 7),Z5497,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2707,Z6885,Z2707,Z2707⟩,Z3823⟩⟩,⟨⟨⟨Z267,Z4781,Z267,Z267⟩,⟨Z1129,Z5212,Z1129,Z1129⟩,⟨Z2223,(R (R Z5694 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7200,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4881,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5322,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u62 Z2364 62),Z5776,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,Z7466,Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R Z4994 u36 36) u100 100),Z654,Z654⟩,⟨(R (R Z1787 u33 33) u36 36),Z5425,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u82 Z2596 82),Z6029,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3675,Z7790,Z3675,Z3675⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z5098,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u71 Z2023 71),Z5540,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2758,Z6909,Z2758,Z2758⟩,Z3860⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4804,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5256 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z5717,Z2245,Z2245⟩,⟨(R u121 Z3060 121),Z7267,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z4909 u36 36) u100 100),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5360 u36 36) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2438,Z5798,Z2438,Z2438⟩,⟨Z3500,Z7488,Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5013,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1900,Z5458,Z1900,Z1900⟩,⟨Z2657,Z6726,Z2657,Z2657⟩,⟨Z3733,Z7823,Z3733,Z3733⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5139,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z2079 u100 100),Z5563,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2854,Z6971,Z2854,Z2854⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1009 82),Z5167,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2157,(R (R Z5661 u36 36) u100 100),Z2157,Z2157⟩,⟨(R (R Z2904 u54 54) u64 64),Z7074,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4846 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1231,Z5282,Z1231,Z1231⟩,⟨(R Z2290 u100 100),Z5740,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7332,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z581,Z4942,Z581,Z581⟩,⟨(R (R Z1603 u96 96) u127 127),Z5383,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2485,Z5825,Z2485,Z2485⟩,⟨Z3574,Z7684,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),Z5043,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1954,Z5483,Z1954,Z1954⟩,⟨(R Z2687 u36 36),Z6853,(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3789⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4764,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5193,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2198,(R (R Z5680 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z450,Z4866,Z450,Z450⟩,⟨Z1367,Z5301,Z1367,Z1367⟩,⟨Z2339,Z5762,Z2339,Z2339⟩,⟨Z3373,Z7437,Z3373,Z3373⟩⟩,⟨⟨Z620,Z4963,Z620,Z620⟩,⟨(R u97 (R u65 Z1704 65) 97),Z5401,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨(R u121 Z2538 121),Z5848,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩,⟨⟨(R Z807 u96 96),Z5080,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1995 7),Z5506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2715 u100 100),Z6890,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3827⟩⟩,⟨⟨⟨Z287,Z4788,Z287,Z287⟩,⟨(R u7 Z1139 7),Z5218,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,(R (R Z5699 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z7237,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,Z4886,Z503,Z503⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5330,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2401,Z5781,Z2401,Z2401⟩,⟨Z3445,Z7471,Z3445,Z3445⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4998 u36 36) u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u97 Z1802 97),(R (R Z5445 u36 36) u100 100),(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨Z2619,Z6489,Z2619,Z2619⟩,⟨Z3691,Z7795,Z3691,Z3691⟩⟩,⟨⟨Z924,Z5113,Z924,Z924⟩,⟨Z2045,Z5545,Z2045,Z2045⟩,⟨(R (R Z2770 u118 118) u125 125),Z6914,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4808,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,Z5721,Z2252,Z2252⟩,⟨(R u28 Z3091 28),Z7273,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z551,Z4913,Z551,Z551⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5365,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2450 u127 127),Z5803,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3506,Z7602,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),Z5017,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u97 Z1908 97),Z5465,(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨Z2661,Z6760,Z2661,Z2661⟩,⟨Z3739,Z7828,Z3739,Z3739⟩⟩,⟨⟨(R u28 Z975 28),Z5146,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2086 57),Z5570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z6987,Z2863,Z2863⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4747,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z5174,Z1027,Z1027⟩,⟨Z2162,(R (R Z5666 u36 36) u100 100),Z2162,Z2162⟩,⟨(R u128 Z2913 128),Z7081,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4852,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u100 100),Z5745,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3318,Z7367,Z3318,Z3318⟩⟩,⟨⟨Z590,Z4946,Z590,Z590⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5387,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2489,Z5830,Z2489,Z2489⟩,⟨Z3591,Z7702,Z3591,Z3591⟩⟩,⟨⟨(R u32 Z770 32),Z5048,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1973 u118 118),Z5488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2693,Z6859,Z2693,Z2693⟩,Z3801⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4769,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5199,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2210,(R (R Z5684 u36 36) u100 100),Z2210,Z2210⟩,⟨(R (R u57 Z2948 57) u61 61),Z7185,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z459,Z4871,Z459,Z459⟩,⟨Z1387,Z5308,Z1387,Z1387⟩,⟨(R (R Z2346 u110 110) u125 125),Z5766,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3380,Z7443,Z3380,Z3380⟩⟩,⟨⟨Z635,Z4971,Z635,Z635⟩,⟨(R (R Z1734 u33 33) u36 36),Z5406,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z5855,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3645,Z7731,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),Z5088,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),(R (R Z5524 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z6895,Z2719,Z2719⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4794,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1146 7),(R (R Z5247 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,(R (R Z5705 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7243,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z519,Z4891,Z519,Z519⟩,⟨(R u28 Z1410 28),(R (R Z5352 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2409 63),Z5789,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3454,Z7479,Z3454,Z3454⟩⟩,⟨⟨Z679,Z5004,Z679,Z679⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5449 u36 36) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2634,Z6581,Z2634,Z2634⟩,⟨Z3708,Z7810,Z3708,Z3708⟩⟩,⟨⟨Z941,(R (R Z5130 u36 36) u100 100),Z941,Z941⟩,⟨Z2058,Z5549,Z2058,Z2058⟩,⟨(R u63 Z2827 63),Z6935,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4814 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 Z1197 32),Z5269,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2261,Z5726,Z2261,Z2261⟩,⟨Z3105,Z7278,Z3105,Z3105⟩⟩,⟨⟨Z555,Z4919,Z555,Z555⟩,⟨(R (R Z1499 u89 89) u125 125),Z5369,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2454,Z5808,Z2454,Z2454⟩,⟨Z3527,Z7632,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),Z5023,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨Z2665,Z6789,Z2665,Z2665⟩,⟨Z3758,Z7838,Z3758,Z3758⟩⟩,⟨⟨(R u28 Z979 28),Z5151,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2112 121),Z5575,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2874,Z7017,Z2874,Z2874⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5179,Z1049,Z1049⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5670 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2923,Z7119,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z368 71),Z4856,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1291 28),Z5292,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2310,Z5753,Z2310,Z2310⟩,⟨Z3337,Z7382,Z3337,Z3337⟩⟩,⟨⟨(R Z596 u92 92),Z4950,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u97 (R u65 Z1689 65) 97),Z5392,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨(R u128 Z2500 128),Z5838,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3596,Z7712,Z3596,Z3596⟩⟩,⟨⟨Z780,Z5054,Z780,Z780⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨Z2699,Z6880,Z2699,Z2699⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4775,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1103 82),Z5204,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2219,(R (R Z5689 u36 36) u100 100),Z2219,Z2219⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7195,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z482,Z4876,Z482,Z482⟩,⟨(R (R Z1391 u89 89) u92 92),Z5317,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u62 Z2356 62),Z5771,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z7460,Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4977,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u97 Z1746 97),Z5412,(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨(R (R Z2582 u18 18) u54 54),Z5863,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,⟨Z3661,Z7779,Z3661,Z3661⟩⟩,⟨⟨(R u82 Z903 82),Z5094,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u71 Z2018 71),(R (R Z5528 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6899,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R Z5251 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2240,Z5712,Z2240,Z2240⟩,⟨(R u121 Z3047 121),Z7262,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z538,Z4898,Z538,Z538⟩,⟨(R u28 Z1418 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2428,Z5793,Z2428,Z2428⟩,⟨Z3469,Z7484,Z3469,Z3469⟩⟩,⟨⟨(R Z699 u94 94),Z5008,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1894 u33 33),Z5454,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2646,Z6709,Z2646,Z2646⟩,⟨Z3716,Z7816,Z3716,Z3716⟩⟩,⟨⟨Z950,(R (R Z5134 u36 36) u100 100),Z950,Z950⟩,⟨Z2072,Z5559,Z2072,Z2072⟩,⟨(R u63 Z2840 63),Z6942,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4838 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z5273,Z1212,Z1212⟩,⟨Z2272,Z5730,Z2272,Z2272⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z7286,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4926,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5374,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2463,Z5814,Z2463,Z2463⟩,⟨Z3534,Z7638,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),Z5033,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1935,Z5474,Z1935,Z1935⟩,⟨Z2670,Z6814,Z2670,Z2670⟩,⟨Z3763,Z7845,Z3763,Z3763⟩⟩,⟨⟨Z989,Z5155,Z989,Z989⟩,⟨(R u121 (R u97 Z2123 97) 121),(R (R Z5653 u36 36) u100 100),(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,⟨Z2878,Z7030,Z2878,Z2878⟩,(R (R Z4489 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1002,Z5161,Z1002,Z1002⟩,⟨Z2147,(R (R Z5658 u36 36) u100 100),Z2147,Z2147⟩,⟨(R (R Z2899 u54 54) u64 64),Z7059,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4843 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1227,Z5279,Z1227,Z1227⟩,⟨Z2281,Z5736,Z2281,Z2281⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7296,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z576,Z4937,Z576,Z576⟩,⟨(R Z1600 u96 96),Z5379,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2478 u64 64),Z5821,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3564,Z7672,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),Z5039,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1949 u54 54),Z5479,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2679,Z6837,Z2679,Z2679⟩,⟨Z3782,Z7851,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4761,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5185,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2189,(R (R Z5676 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u57 Z2936 57),Z7145,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4863,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),Z5298,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2321 u61 61),Z5758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,Z7433,Z3357,Z3357⟩⟩,⟨⟨Z605,Z4958,Z605,Z605⟩,⟨(R u97 (R u65 Z1700 65) 97),Z5398,(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨(R u57 Z2518 57),Z5844,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7719,Z3619,Z3619⟩⟩,⟨⟨Z799,(R (R Z5076 u36 36) u100 100),Z799,Z799⟩,⟨(R u7 Z1990 7),Z5501,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2710,Z6886,Z2710,Z2710⟩,Z3824⟩⟩,⟨⟨⟨Z268,Z4782,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5213,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,(R (R Z5695 u36 36) u100 100),Z2224,Z2224⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4883,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5323,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u62 Z2365 62),Z5777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z7467,Z3428,Z3428⟩⟩,⟨⟨Z656,(R (R Z4995 u36 36) u100 100),Z656,Z656⟩,⟨(R (R Z1788 u33 33) u36 36),Z5429,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u82 Z2602 82),Z6041,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3677,Z7791,Z3677,Z3677⟩⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),Z5100,(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨Z2024,Z5542,Z2024,Z2024⟩,⟨Z2761,Z6910,Z2761,Z2761⟩,Z3861⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5259,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,Z5718,Z2246,Z2246⟩,⟨(R Z3069 u127 127),Z7269,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z546,Z4910,Z546,Z546⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5361 u36 36) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2440,Z5799,Z2440,Z2440⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩,⟨⟨Z705,Z5014,Z705,Z705⟩,⟨(R u97 Z1902 97),Z5460,(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2658,Z6744,Z2658,Z2658⟩,⟨Z3735,Z7824,Z3735,Z3735⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z5140,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R Z2081 u100 100),Z5564,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,Z6981,Z2855,Z2855⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4744,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u82 Z1012 82),Z5168,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2159,(R (R Z5663 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u128 Z2909 128),Z7075,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4847 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u96 96),Z5283,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2291,Z5741,Z2291,Z2291⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7336,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z583,Z4943,Z583,Z583⟩,⟨(R (R Z1604 u96 96) u127 127),Z5384,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u128 Z2486 128),Z5826,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3585,Z7687,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z751 71),Z5044,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1963,Z5484,Z1963,Z1963⟩,⟨(R Z2689 u36 36),Z6855,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3793⟩⟩,⟨⟨⟨Z184,Z4765,Z184,Z184⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5196 u36 36) u100 100),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2200,(R (R Z5681 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u57 Z2945 57),Z7166,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,Z4868,Z452,Z452⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),Z5763,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3375,Z7439,Z3375,Z3375⟩⟩,⟨⟨Z625,Z4964,Z625,Z625⟩,⟨(R u97 Z1706 97),Z5403,(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨(R u121 (R u97 Z2541 97) 121),Z5850,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3635,Z7728,Z3635,Z3635⟩⟩,⟨⟨(R Z808 u96 96),Z5081,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1996 7),(R (R Z5521 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2716 u100 100),Z6892,(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3828⟩⟩,⟨⟨⟨Z288,Z4791,Z288,Z288⟩,⟨(R u7 Z1141 7),Z5225,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,(R (R Z5700 u36 36) u100 100),Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z7239,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,Z4887,Z514,Z514⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5334,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2402,Z5783,Z2402,Z2402⟩,⟨Z3446,Z7472,Z3446,Z3446⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4999 u36 36) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u97 Z1803 97),(R (R Z5446 u36 36) u100 100),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨Z2620,Z6521,Z2620,Z2620⟩,⟨Z3692,Z7796,Z3692,Z3692⟩⟩,⟨⟨Z935,(R (R Z5127 u36 36) u100 100),Z935,Z935⟩,⟨(R Z2052 u36 36),Z5546,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2771 u125 125),Z6916,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4809,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨Z2254,Z5722,Z2254,Z2254⟩,⟨(R Z3092 u64 64),Z7274,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z552 28),Z4914,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5366,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2451 u127 127),Z5804,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,Z7627,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),Z5018,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u97 Z1909 97),Z5466,(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2662,Z6761,Z2662,Z2662⟩,⟨Z3741,Z7829,Z3741,Z3741⟩⟩,⟨⟨Z976,Z5148,Z976,Z976⟩,⟨(R u57 Z2089 57),Z5572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z6988,Z2864,Z2864⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4748,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z5175,Z1032,Z1032⟩,⟨Z2164,(R (R Z5667 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2914,Z7107,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z365 71),Z4853,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z5747,Z2295,Z2295⟩,⟨Z3322,Z7376,Z3322,Z3322⟩⟩,⟨⟨(R Z593 u92 92),Z4947,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 Z1614 32),Z5388,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u128 Z2497 128),Z5832,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3593,Z7704,Z3593,Z3593⟩⟩,⟨⟨Z771,Z5049,Z771,Z771⟩,⟨(R (R Z1974 u110 110) u118 118),Z5489,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2694,Z6869,Z2694,Z2694⟩,Z3803⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z4772 u36 36) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5200,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2212,(R (R Z5685 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u121 Z2955 121),Z7191,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,Z4872,Z460,Z460⟩,⟨(R (R Z1388 u89 89) u92 92),Z5310,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z2347 u125 125),Z5768,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7457,Z3382,Z3382⟩⟩,⟨⟨Z641,Z4973,Z641,Z641⟩,⟨(R (R Z1735 u33 33) u36 36),Z5408,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2560,Z5857,Z2560,Z2560⟩,⟨Z3647,Z7732,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5090 u36 36) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),(R (R Z5525 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2731,Z6896,Z2731,Z2731⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4795,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1148 7),(R (R Z5248 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,Z5709,Z2237,Z2237⟩,⟨(R u57 Z3033 57),Z7244,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z525,Z4892,Z525,Z525⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5353 u36 36) u100 100),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u63 Z2411 63),Z5790,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3455,Z7480,Z3455,Z3455⟩⟩,⟨⟨Z680,Z5005,Z680,Z680⟩,⟨Z1871,(R (R Z5450 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2635,Z6589,Z2635,Z2635⟩,⟨Z3710,Z7811,Z3710,Z3710⟩⟩,⟨⟨Z942,(R (R Z5131 u36 36) u100 100),Z942,Z942⟩,⟨Z2059,Z5552,Z2059,Z2059⟩,⟨(R u63 Z2830 63),Z6937,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4816,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u32 Z1200 32),Z5270,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2267 u36 36),Z5727,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u128 Z3114 128),Z7282,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R u28 Z556 28),Z4922,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1553,Z5370,Z1553,Z1553⟩,⟨Z2456,Z5809,Z2456,Z2456⟩,⟨Z3528,Z7634,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),Z5027,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨Z2666,Z6790,Z2666,Z2666⟩,⟨Z3759,Z7841,Z3759,Z3759⟩⟩,⟨⟨Z980,Z5152,Z980,Z980⟩,⟨(R u121 Z2115 121),Z5579,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2875 u127 127),Z7021,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4269⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4756 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5180,Z1051,Z1051⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5672 u36 36) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u128 Z2924 128),Z7120,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4857,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1313 u18 18) u30 30),Z5293,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨(R Z2316 u61 61),Z5754,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,Z7392,Z3351,Z3351⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4954 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u97 (R u65 Z1692 65) 97),Z5393,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨(R Z2502 u110 110),Z5839,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3613,Z7713,Z3613,Z3613⟩⟩,⟨⟨Z785,(R (R Z5061 u36 36) u100 100),Z785,Z785⟩,⟨(R u7 Z1981 7),Z5494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2701,Z6882,Z2701,Z2701⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4776,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1108 82),Z5205,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2220,(R (R Z5690 u36 36) u100 100),Z2220,Z2220⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7197,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z485,Z4877,Z485,Z485⟩,⟨(R Z1393 u89 89),Z5319,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2358 62),Z5772,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z7461,Z3422,Z3422⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z4991 u36 36) u100 100),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1755,Z5413,Z1755,Z1755⟩,⟨(R (R Z2585 u18 18) u54 54),Z5864,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,⟨Z3663,Z7781,Z3663,Z3663⟩⟩,⟨⟨(R u82 Z905 82),Z5095,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u71 Z2019 71),(R (R Z5529 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6900,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4801 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z5252 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2241,Z5713,Z2241,Z2241⟩,⟨(R u121 Z3048 121),Z7263,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4899,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1447,(R (R Z5357 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2429,Z5794,Z2429,Z2429⟩,⟨Z3470,Z7485,Z3470,Z3470⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5009,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1895,Z5455,Z1895,Z1895⟩,⟨Z2649,Z6713,Z2649,Z2649⟩,⟨Z3719,Z7817,Z3719,Z3719⟩⟩,⟨⟨Z952,(R (R Z5135 u36 36) u100 100),Z952,Z952⟩,⟨Z2076,Z5560,Z2076,Z2076⟩,⟨(R u63 Z2843 63),Z6943,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4839 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1215,Z5274,Z1215,Z1215⟩,⟨Z2274,Z5732,Z2274,Z2274⟩,⟨(R u63 Z3228 63),Z7287,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u28 Z565 28),Z4927,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5375,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2469,Z5817,Z2469,Z2469⟩,⟨Z3545,Z7639,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨Z2671,Z6816,Z2671,Z2671⟩,⟨Z3775,Z7847,Z3775,Z3775⟩⟩,⟨⟨(R u28 Z990 28),Z5157,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 (R u97 Z2126 97) 121),(R (R Z5654 u36 36) u100 100),(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨Z2884,Z7031,Z2884,Z2884⟩,(R (R Z4491 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4736,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1003,Z5163,Z1003,Z1003⟩,⟨Z2151,(R (R Z5659 u36 36) u100 100),Z2151,Z2151⟩,⟨(R (R Z2900 u54 54) u64 64),Z7071,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4844 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u96 96),Z5280,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2284,Z5738,Z2284,Z2284⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7298,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z577,(R (R Z4940 u36 36) u100 100),Z577,Z577⟩,⟨(R (R Z1601 u96 96) u127 127),Z5380,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2479 u64 64),Z5823,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3566,Z7682,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1950 u54 54),Z5481,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2681,Z6838,Z2681,Z2681⟩,Z3783⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4762,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5188,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2194,(R (R Z5677 u36 36) u100 100),Z2194,Z2194⟩,⟨(R u57 Z2939 57),Z7153,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4864,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u28 Z1349 28),Z5299,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2334,Z5759,Z2334,Z2334⟩,⟨Z3359,Z7435,Z3359,Z3359⟩⟩,⟨⟨Z609,Z4959,Z609,Z609⟩,⟨(R u97 (R u65 Z1701 65) 97),Z5399,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨(R u57 Z2522 57),Z5845,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,Z7723,Z3620,Z3620⟩⟩,⟨⟨Z802,Z5078,Z802,Z802⟩,⟨(R u7 Z1992 7),Z5503,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2713 u100 100),Z6888,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3825⟩⟩,⟨⟨⟨Z269,Z4784,Z269,Z269⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,(R (R Z5696 u36 36) u100 100),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7223,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z493,Z4884,Z493,Z493⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5325,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u62 Z2367 62),Z5779,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4996 u36 36) u100 100),Z657,Z657⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5443 u36 36) u100 100),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6057,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3689,Z7792,Z3689,Z3689⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R (R Z5103 u36 36) u100 100),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨Z2030,Z5543,Z2030,Z2030⟩,⟨(R (R Z2766 u118 118) u125 125),Z6911,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5260,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z5719,Z2248,Z2248⟩,⟨Z3071,Z7271,Z3071,Z3071⟩⟩,⟨⟨Z547,Z4911,Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z5363,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z5800,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z5015,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u97 Z1903 97),Z5461,(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2659,Z6749,Z2659,Z2659⟩,⟨Z3737,Z7826,Z3737,Z3737⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5141,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z2082 u100 100),Z5566,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2857,Z6983,Z2857,Z2857⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u92 92),Z5170,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2160,(R (R Z5664 u36 36) u100 100),Z2160,Z2160⟩,⟨Z2911,Z7077,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z362 71),Z4850,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1233 u96 96),Z5285,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2292 u100 100),Z5743,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7346,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z585,Z4944,Z585,Z585⟩,⟨(R Z1605 u127 127),Z5385,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2487,Z5828,Z2487,Z2487⟩,⟨Z3586,Z7700,Z3586,Z3586⟩⟩,⟨⟨Z754,Z5045,Z754,Z754⟩,⟨(R (R Z1971 u110 110) u118 118),Z5485,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2690 u36 36),Z6857,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4766,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1076,Z5197,Z1076,Z1076⟩,⟨Z2206,(R (R Z5682 u36 36) u100 100),Z2206,Z2206⟩,⟨(R u57 Z2946 57),Z7171,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,Z4869,Z453,Z453⟩,⟨Z1385,Z5304,Z1385,Z1385⟩,⟨(R (R Z2344 u110 110) u125 125),Z5764,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3376,Z7440,Z3376,Z3376⟩⟩,⟨⟨Z628,(R (R Z4967 u36 36) u100 100),Z628,Z628⟩,⟨Z1712,Z5404,Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z5853,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7729,Z3642,Z3642⟩⟩,⟨⟨(R Z809 u96 96),Z5084,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1997 7),(R (R Z5522 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2717 u100 100),Z6893,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3829⟩⟩,⟨⟨⟨Z289,Z4792,Z289,Z289⟩,⟨(R u7 Z1143 7),Z5229,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2234,(R (R Z5702 u36 36) u100 100),Z2234,Z2234⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7240,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z515,Z4889,Z515,Z515⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5336,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 Z2404 63),Z5784,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3447,Z7473,Z3447,Z3447⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5000 u36 36) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u97 Z1805 97),(R (R Z5447 u36 36) u100 100),(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨Z2623,Z6525,Z2623,Z2623⟩,⟨Z3696,Z7802,Z3696,Z3696⟩⟩,⟨⟨Z938,(R (R Z5128 u36 36) u100 100),Z938,Z938⟩,⟨(R Z2053 u36 36),Z5547,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,Z6923,Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4810,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5264,Z1182,Z1182⟩,⟨Z2255,Z5723,Z2255,Z2255⟩,⟨(R u128 Z3102 128),Z7275,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z553,Z4915,Z553,Z553⟩,⟨(R (R Z1497 u94 94) u125 125),Z5367,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z5805,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3521,Z7630,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u97 Z1914 97),Z5467,(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2663,Z6762,Z2663,Z2663⟩,⟨Z3753,Z7834,Z3753,Z3753⟩⟩,⟨⟨Z977,Z5149,Z977,Z977⟩,⟨(R u57 Z2095 57),Z5573,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2872 u127 127),Z6991,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5176,Z1044,Z1044⟩,⟨Z2166,(R (R Z5668 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u128 Z2921 128),Z7111,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4854,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5289,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2297,Z5748,Z2297,Z2297⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩,⟨⟨Z594,Z4948,Z594,Z594⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5390,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2498,Z5833,Z2498,Z2498⟩,⟨Z3594,Z7705,Z3594,Z3594⟩⟩,⟨⟨(R u32 Z774 32),Z5051,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5490,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2696,Z6878,Z2696,Z2696⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4773,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5201,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2216,(R (R Z5687 u36 36) u100 100),Z2216,Z2216⟩,⟨(R u121 Z2956 121),Z7193,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z478,Z4873,Z478,Z478⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5315 u36 36) u100 100),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 Z2351 62),Z5769,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4974,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u97 Z1743 97),Z5409,(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨Z2563,Z5858,Z2563,Z2563⟩,⟨Z3649,Z7775,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),Z5092,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2013 71),(R (R Z5526 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2735,Z6897,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4796,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5249 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,Z5710,Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z7247,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z526,Z4894,Z526,Z526⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5354 u36 36) u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u63 Z2413 63),Z5791,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3456,Z7482,Z3456,Z3456⟩⟩,⟨⟨Z683,Z5006,Z683,Z683⟩,⟨Z1879,(R (R Z5451 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2643,Z6661,Z2643,Z2643⟩,⟨Z3712,Z7812,Z3712,Z3712⟩⟩,⟨⟨Z943,(R (R Z5132 u36 36) u100 100),Z943,Z943⟩,⟨Z2070,Z5554,Z2070,Z2070⟩,⟨(R u63 Z2836 63),Z6939,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3876⟩⟩,⟨⟨⟨Z334,Z4817,Z334,Z334⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨Z2269,Z5728,Z2269,Z2269⟩,⟨(R (R Z3121 u92 92) u122 122),Z7283,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u28 Z558 28),Z4923,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 Z1554 32),Z5371,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2459,Z5811,Z2459,Z2459⟩,⟨Z3530,Z7635,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨Z2667,Z6791,Z2667,Z2667⟩,⟨Z3760,Z7843,Z3760,Z3760⟩⟩,⟨⟨(R u28 Z987 28),Z5153,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 (R u97 Z2117 97) 121),Z5582,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨(R Z2876 u127 127),Z7024,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,Z5181,Z1053,Z1053⟩,⟨(R Z2186 u122 122),(R (R Z5673 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2927 u118 118),Z7121,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z370 71),Z4860,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z5294,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),Z5755,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,Z7396,Z3352,Z3352⟩⟩,⟨⟨(R Z598 u92 92),Z4955,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u97 (R u65 Z1694 65) 97),Z5394,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨Z2507,Z5840,Z2507,Z2507⟩,⟨Z3614,Z7714,Z3614,Z3614⟩⟩,⟨⟨Z788,Z5063,Z788,Z788⟩,⟨(R u7 Z1984 7),Z5495,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2703,Z6883,Z2703,Z2703⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4777,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1114 82),Z5206,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2221,(R (R Z5691 u36 36) u100 100),Z2221,Z2221⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7198,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4879,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5320,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u62 Z2360 62),Z5774,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7464,Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z4992 u36 36) u100 100),Z652,Z652⟩,⟨(R (R Z1764 u66 66) u100 100),Z5415,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2586 u18 18) u54 54),Z5866,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,⟨Z3665,Z7786,Z3665,Z3665⟩⟩,⟨⟨(R u82 Z908 82),Z5096,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u71 Z2021 71),(R (R Z5530 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6902,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4802,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R Z5253 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z7265,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4901,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1461,(R (R Z5358 u36 36) u100 100),Z1461,Z1461⟩,⟨Z2432,Z5796,Z2432,Z2432⟩,⟨Z3472,Z7486,Z3472,Z3472⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5010,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u97 Z1898 97),Z5456,(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2652,Z6723,Z2652,Z2652⟩,⟨Z3722,Z7818,Z3722,Z3722⟩⟩,⟨⟨Z961,(R (R Z5136 u36 36) u100 100),Z961,Z961⟩,⟨(R Z2077 u100 100),Z5561,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2848,Z6945,Z2848,Z2848⟩,Z3880⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4840 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1220,Z5275,Z1220,Z1220⟩,⟨Z2275,Z5733,Z2275,Z2275⟩,⟨(R u63 Z3231 63),Z7288,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z566 28),Z4929,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u63 Z1566 63),Z5376,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2472,Z5818,Z2472,Z2472⟩,⟨Z3547,Z7659,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1942,Z5476,Z1942,Z1942⟩,⟨Z2673,Z6828,Z2673,Z2673⟩,⟨Z3776,Z7848,Z3776,Z3776⟩⟩,⟨⟨(R u82 Z997 82),Z5158,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2136,(R (R Z5655 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2885,Z7033,Z2885,Z2885⟩,(R (R Z4501 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39539 ok39539)
