import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 8486457131592242069548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13691871426) (lf 1008922871877861460) (lf 13691871426) (lf 13691871426)) (lf 7584194667)) (node (node (lf 918828892453707908) (lf 10469212171) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739125925) (lf 8486457135990288580660) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 1080987063388291168) (lf 117112149942421) (lf 117112149942421)) (lf 679987)) (node (node (lf 117108525670547) (lf 117656804737110) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661720085) (lf 9150539923744552026166) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909840411) (lf 1103503968053215306) (lf 52232909840411) (lf 52232909840411)) (lf 2105533)) (node (node (lf 8117288054694580748428) (lf 9150503880653881835548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7231862348601457147924) (lf 7181475939) (lf 7181475939)) (lf 3162407))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 9150593961442522431532) (lf 125906229436549) (lf 125906229436549)) (node (lf 990904631520952460) (lf 1026938369496268886) (lf 990904631520952460) (lf 990904631520952460)) (lf 1080994217999302828)) (node (node (lf 1433735) (lf 12080021515) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1080962874132348980) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 1117019159479009382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958549)) (node (node (lf 10256777044238822162438) (lf 131948912394251) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 1026920777712959542) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241820701) (lf 999907975236206600) (lf 6241820701) (lf 6241820701)) (lf 141303889133792)) (node (node (lf 10805829787) (lf 1026906484061798428) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 1032298) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280612) (lf 8191327228716233981974) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 100067638165556) (lf 11879637157) (lf 11879637157)) (node (lf 13893198023) (lf 117656200757334) (lf 13893198023) (lf 13893198023)) (lf 131957436235950)) (node (node (lf 5436219409) (lf 737287) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 1035926878798266420) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076770979996205891734) (lf 666609718919331852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986667575)) (node (node (lf 118757994446996) (lf 8264952078723155656732) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819259563) (lf 123158993305676) (lf 12819259563) (lf 12819259563)) (node (lf 69825364451407) (lf 666609717644263436) (lf 69825364451407) (lf 69825364451407)) (lf 3326217)) (node (node (lf 10805829789) (lf 9150395803058917769260) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 1117004865827717196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 999890383721447462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1117019159478976602) (lf 5839151123) (lf 5839151123)) (lf 140753663541484)) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 136351656640566) (lf 12282405043) (lf 12282405043)) (node (lf 1777879) (lf 1103512761998884906) (lf 1777879) (lf 1777879)) (lf 136905708437720)) (node (node (lf 33537051025429) (lf 112160655638556) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 14362034262) (lf 12685058205) (lf 12685058205)) (node (lf 53332287299617) (lf 8781415867995595816972) (lf 53332287299617) (lf 53332287299617)) (lf 3162395)) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 14497136836) (lf 8265105231896812109908) (lf 14497136836) (lf 14497136836)) (node (lf 66528037642343) (lf 1071978764487688286) (lf 66528037642343) (lf 66528037642343)) (lf 3457357)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 954857687458938924) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 8855464092651374805076) (lf 44535388921869) (lf 44535388921869)) (lf 7584194661)) (node (node (lf 647185) (lf 918828887084204043) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 954862085505450036) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 1080987064327864416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007251)) (node (node (lf 14295474325) (lf 7114276875) (lf 14295474325) (lf 14295474325)) (node (lf 1098977826827436180) (lf 8412679167994082541622) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357895706) (lf 16442523728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1941725)) (node (node (lf 8117414157133615890572) (lf 8855392004271011168284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 15033417824) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 7453250299084138692628) (lf 15504023779) (lf 15504023779)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 8855464070661142249516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097415308) (lf 8412724221582542372950) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 69826572574823)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8486511179185817124916) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 1117019159881777254) (lf 122610110881943) (lf 122610110881943)) (lf 2007253)) (node (node (lf 14429642899) (lf 6715389547731715719196) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322647) (lf 1035927976967716918) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 5903624713299868942348) (lf 15101304989) (lf 15101304989)) (lf 3227907)) (node (node (lf 10671579287) (lf 1080949679992946716) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 954875277229064268) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 7453250307880231714852) (lf 125909316706469) (lf 125909316706469)) (lf 3277107))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 1360036) (lf 8412535051706494795828) (lf 1360036) (lf 1360036)) (node (lf 16040714439) (lf 1026943867054456922) (lf 16040714439) (lf 16040714439)) (lf 131407076245678)) (node (node (lf 96767761850508) (lf 15301640199) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030849709) (lf 9150666023434607001652) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 999876090942701580) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975)) (node (node (lf 14496825492) (lf 810733703289798684) (lf 14496825492) (lf 14496825492)) (node (lf 104466222563482) (lf 131955086458956) (lf 104466222563482) (lf 104466222563482)) (node (lf 123710025162911) (lf 7010456379322219577356) (lf 123710025162911) (lf 123710025162911)) (lf 3162383)) (node (node (lf 15100813469) (lf 7822239236948668891180) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 8855464088253328293964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 7969903260431649685546) (lf 135805726941383) (lf 135805726941383)) (lf 3162439))) (node (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898341) (lf 918833286070501428) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 8456585306) (lf 14430134467) (lf 14430134467)) (lf 140753663541424)) (node (node (lf 7748434236364146507923) (lf 112156226453515) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 8265060179407863906358) (lf 1499315) (lf 1499315)) (node (lf 16711885013) (lf 134701986414640) (lf 16711885013) (lf 16711885013)) (lf 1007707)) (node (node (lf 85837127663781805736280084) (lf 123155772080156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1432179319744348190) (lf 14362165334) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12986944727638820388896) (lf 7453367388276404027404) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293467)) (node (node (lf 11476983971) (lf 11543756844) (lf 11476983971) (lf 11476983971)) (node (lf 1769670) (lf 8855401042256591503444) (lf 1769670) (lf 1769670)) (lf 1621361844068098150) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 963864885371519020) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947140) (lf 9150621005030519259220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693613)) (node (node (lf 647199) (lf 1008900883591462956) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 963869283418030132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 1035953267077333092) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 99516339626117) (lf 123152416636939) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309043) (lf 963870384271835190) (lf 4228309043) (lf 4228309043)) (node (lf 6510321755) (lf 134705073422430) (lf 6510321755) (lf 6510321755)) (lf 69826438225983)) (node (node (lf 4228128799) (lf 85769021243420) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 136354743648356) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 8781541973183208931348) (lf 15504007331) (lf 15504007331)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3441003) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8855473077860397006892) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (lf 69826438291535)) (node (node (lf 2214731789) (lf 13690830855) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1008905281033994292) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 1117024657439916144) (lf 118211661586583) (lf 118211661586583)) (lf 8121147495)) (node (node (lf 100615985488019) (lf 8855211860285916020764) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220161174) (lf 1116992771199942710) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 14966579351) (lf 1116978477951549468) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 8855392030659290234956) (lf 13758931077) (lf 13758931077)) (node (lf 9003074083391570215076) (lf 7969903257133114802212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 116560312827956) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502292496) (lf 1117015860944044122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856913457)) (node (node (lf 3422724115) (lf 15435874315) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 116560447045686) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 1103503964563554326) (lf 123709622509781) (lf 123709622509781)) (lf 2039929)) (node (node (lf 10671595675) (lf 7896026204447548293148) (lf 10671595675) (lf 10671595675)) (node (lf 1548349) (lf 14227816532) (lf 1548349) (lf 1548349)) (node (lf 123160269275294) (lf 8781343810401557757964) (lf 123160269275294) (lf 123160269275294)) (lf 3293455)) (node (node (lf 1335331) (lf 9150404810258172526636) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 9150621000632472748108) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 8781623053369664536624) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293511))) (node (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416805) (lf 918833287144243252) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972369477) (lf 8486529217773582450784) (lf 48933972369477) (lf 48933972369477)) (lf 974947)) (node (node (lf 46731190509573) (lf 112158642372619) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466515) (lf 9150503894947532996662) (lf 1466515) (lf 1466515)) (node (lf 1843417) (lf 134703328591940) (lf 1843417) (lf 1843417)) (lf 958525)) (node (node (lf 88521223397517) (lf 131951865233436) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015575691422) (lf 15033172058) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564942040) (lf 909804097522712588) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522845)) (node (node (lf 15235113123) (lf 8265060173910305767468) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1026937269984641108) (lf 58829979639883) (lf 58829979639883)) (lf 61030076801099) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 1116987273641672748) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849541) (lf 116556689129556) (lf 121509793849541) (lf 121509793849541)) (lf 16175177901)) (node (node (lf 1302673) (lf 1080958476085461003) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1008905279020679220) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 9150666049822886068324) (lf 52232775720983) (lf 52232775720983)) (lf 1108019663920054450)) (node (node (lf 7822230220957683957892) (lf 125351439925259) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309015) (lf 8412724203990356328502) (lf 4228309015) (lf 4228309015)) (node (lf 6510321749) (lf 765688905285599240) (lf 6510321749) (lf 6510321749)) (lf 14093884496544365527102)) (node (node (lf 6375596059) (lf 8486511165991677591580) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 136354877866086) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139264581) (lf 8781650059574266019860) (lf 57731139264581) (lf 57731139264581)) (lf 3506477))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 94566456573996) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (lf 110621361578709332299202606)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9150611980239078457396) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 134705073340424) (lf 135804116066455) (lf 135804116066455)) (lf 8523800663)) (node (node (lf 7896026205551422750854) (lf 7527082315773431414812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120623157) (lf 1116992771602710582) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911)) (lf 3211529)) (node (node (lf 53328528777233) (lf 7822230229749414133804) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 855775195645329446) (lf 61029942616103) (lf 61029942616103)) (lf 3277113))) (node (node (node (lf 145136138895364) (lf 3424633) (lf 145136138895364) (lf 145136138895364)) (node (lf 11745468587) (lf 125356405981236) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 1117018059967332442) (lf 1728595) (lf 1728595)) (lf 13577312605488510992464)) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 1103490771497566246) (lf 15101272279) (lf 15101272279)) (lf 13872496543863466164312)) (node (node (lf 1286173) (lf 8486322014807327686684) (lf 1286173) (lf 1286173)) (node (lf 1548469) (lf 14227947604) (lf 1548469) (lf 1548469)) (node (lf 53332690018385) (lf 7453232280287582666764) (lf 53332690018385) (lf 53332690018385)) (lf 3227927)) (node (node (lf 3422871587) (lf 117659287601196) (lf 3422871587) (lf 3422871587)) (node (lf 127008023044291) (lf 112158642618444) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 8781650087062056714310) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244363))) (node (node (node (lf 774704907479523460) (lf 3441023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421238059478307602444) (lf 7896161325630509187124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 1026943868799320160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007699)) (node (node (lf 10537312403) (lf 1080980466318344203) (lf 10537312403) (lf 10537312403)) (node (lf 3557187605) (lf 8412670160794827784246) (lf 3557187605) (lf 3557187605)) (node (lf 52233044189259) (lf 1103512763877933126) (lf 52233044189259) (lf 52233044189259)) (lf 14020074998952721350716)) (node (node (lf 88521223348365) (lf 918820091930968092) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 16107044954) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909216) (lf 8781325800401094754324) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3277089)) (node (node (lf 55528357404707) (lf 9150503889449974857772) (lf 55528357404707) (lf 55528357404707)) (node (lf 113813212455107) (lf 1117009263874228308) (lf 113813212455107) (lf 113813212455107)) (lf 109412288176133265261412394) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 954857686116761644) (lf 11611185315) (lf 11611185315)) (node (lf 13826089154) (lf 8855446078252865290324) (lf 13826089154) (lf 13826089154)) (lf 7315742821)) (node (node (lf 139275) (lf 85769020735499) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 954862084163272756) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 1117015860944126048) (lf 119311307415701) (lf 119311307415701)) (lf 111830139851395718072385586)) (node (node (lf 117110136283283) (lf 117654858416139) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 954863185017077814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 50033349713947) (lf 134703731245130) (lf 50033349713947) (lf 50033349713947)) (lf 2007277)) (node (node (lf 8117414157133615939732) (lf 8265096193911231774748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 15033253984) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7305649324896429572116) (lf 7181492323) (lf 7181492323)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1008900882987483180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 1035945568885227606) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1957999)) (node (node (lf 1695879) (lf 98963160465419) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1116991671688183860) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 126452293779558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958517)) (node (node (lf 10256777044239291965446) (lf 136347495776267) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 8855464076158700388406) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 999917870841004040) (lf 6241755165) (lf 6241755165)) (lf 3162371)) (node (node (lf 10805829783) (lf 8855464061865049227292) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 136355548954736) (lf 14295802051) (lf 14295802051)) (node (lf 107598678058756990325784612) (lf 7453250302382673575962) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 11812520100) (lf 7527091336166825705524) (lf 11812520100) (lf 11812520100)) (node (lf 14966972619) (lf 9150666042126304673878) (lf 14966972619) (lf 14966972619)) (lf 1080995317645164718)) (node (node (lf 10805715085) (lf 737291) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 1080962874132480052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061472918) (lf 1103478675124649996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130791)) (node (node (lf 118757994446996) (lf 8412526031313100505116) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819259547) (lf 125358016593996) (lf 12819259547) (lf 12819259547)) (node (lf 69825364418639) (lf 8781316788803793485836) (lf 69825364418639) (lf 69825364418639)) (lf 3178765)) (node (node (lf 123705863954589) (lf 810742499382820908) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1008918473831350348) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8781650069469870669862) (lf 131407143526599) (lf 131407143526599)) (lf 3547567))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 12080627764) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 126452293746778) (lf 14430150867) (lf 14430150867)) (lf 1153054011731837104)) (node (node (lf 14161207443) (lf 1106046) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 12214845494) (lf 1482931) (lf 1482931)) (node (lf 16711885015) (lf 1103490772168654896) (lf 16711885015) (lf 16711885015)) (lf 140754200461528)) (node (node (lf 33537051025421) (lf 116558702215196) (lf 33537051025421) (lf 33537051025421)) (node (lf 12684992669) (lf 123159664394326) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 7453277316283856453644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195163)) (node (node (lf 11476967587) (lf 11543593004) (lf 11476967587) (lf 11476967587)) (node (lf 14497136836) (lf 8412679184486756958292) (lf 14497136836) (lf 14497136836)) (lf 66528037642341) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8265105209906579554348) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1026937271729553492) (lf 42336231399437) (lf 42336231399437)) (lf 7584194637)) (node (node (lf 253963) (lf 954857688062918700) (lf 253963) (lf 253963)) (node (lf 8707709976289488486564) (lf 963869282344288308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 1117015861346893920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007219)) (node (node (lf 12147925125) (lf 131948912263179) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 8486466144289054965814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584816600607743361050) (lf 8255242320) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1941693)) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 7231979442191768993812) (lf 15369789635) (lf 15369789635)) (lf 3162411))) (node (node (node (lf 873787397950718084) (lf 3309929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144912192639614982) (lf 9150611975841031946284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 8486511197877514797142) (lf 1695823) (lf 1695823)) (lf 69826438324327)) (node (node (lf 927837191354318982) (lf 12214255627) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 1008905279691817012) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 1117024657037197418) (lf 119311441649815) (lf 119311441649815)) (lf 2007221)) (node (node (lf 12282224791) (lf 94568469331996) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 8855473083357955145782) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 6051198665889813790732) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 12819095707) (lf 1116978477548781596) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 8265096220299510841420) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 7969759141945038684196) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309875))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 1441958) (lf 8855256909476329340980) (lf 1441958) (lf 1441958)) (node (lf 16040845519) (lf 1035951066443415642) (lf 16040845519) (lf 16040845519)) (lf 1974385)) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1080962875072053300) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 134699570495500) (lf 66526426882133) (lf 66526426882133)) (lf 16577781943)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 104466222497946) (lf 136353133035596) (lf 104466222497946) (lf 104466222497946)) (node (lf 123160269340878) (lf 7305604284502109274124) (lf 123160269340878) (lf 123160269340878)) (lf 3211535)) (node (node (lf 123705863938193) (lf 8412535047308448284716) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511622) (lf 9150611993433217990732) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 8191264189316566958122) (lf 135805726941351) (lf 135805726941351)) (lf 3211591))) (node (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1117024657037197402) (lf 14430134419) (lf 14430134419)) (lf 140753663525040)) (node (node (lf 1220629) (lf 1008918473160097803) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 1777877) (lf 1103512762401538096) (lf 1777877) (lf 1777877)) (lf 1007725)) (node (node (lf 85837127663780156267462668) (lf 125354795368476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1432213954964668446) (lf 131955757547606) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 123710025212065) (lf 882782499758440460) (lf 123710025212065) (lf 123710025212065)) (lf 3375389)) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 1769668) (lf 9150548947436481200212) (lf 1769668) (lf 1769668)) (lf 1621361844068098148) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 9150548925446248644652) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947084) (lf 1035944470984310868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005)) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 8855401024664405458996) (lf 1433647) (lf 1433647)) (node (lf 52232775721043) (lf 1080989262411546724) (lf 52232775721043) (lf 52232775721043)) (lf 1859795)) (node (node (lf 117108525670533) (lf 1080987063388209163) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405351) (lf 1008906378532306998) (lf 3691405351) (lf 3691405351)) (node (lf 6241869909) (lf 1103512765488545886) (lf 6241869909) (lf 6241869909)) (lf 14093884496544902529118)) (node (node (lf 6375612447) (lf 1080949679992815644) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 15301853284) (lf 55531042021443) (lf 55531042021443)) (node (lf 1035953273856082082) (lf 909808493958610964) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3457387) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9150620983040286703660) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 8486529212276024311894) (lf 7449747535) (lf 7449747535)) (lf 69826438291503)) (node (node (lf 3288473613) (lf 13691314252) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8486529193584326639668) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068487) (lf 16442679400) (lf 135804653068487) (lf 135804653068487)) (lf 8121147479)) (node (node (lf 118208171532435) (lf 9150359765465805717532) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107986125593821334) (lf 100064014712886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3482023)) (node (node (lf 14966841503) (lf 6715425585324827770924) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 9150539935839179931724) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820014244) (lf 972867686445547556) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506485))) (node (node (node (lf 1188959098322862084) (lf 3252619) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58826892337187) (lf 117659824472116) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396716465226540220432) (lf 123153758814298) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856716849)) (node (node (lf 1812127763) (lf 868359) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 117659958689846) (lf 16174686353) (lf 16174686353)) (node (lf 14564384981) (lf 1103500666968145956) (lf 14564384981) (lf 14564384981)) (lf 8121147497)) (node (node (lf 10537361555) (lf 819740900128636956) (lf 10537361555) (lf 10537361555)) (node (lf 4094074925) (lf 123159530176596) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 7453205258689818394636) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326223)) (node (node (lf 2617548835) (lf 819749698637578284) (lf 2617548835) (lf 2617548835)) (node (lf 14430101703) (lf 1035940072937799756) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365720846502) (lf 972886378143219782) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342663))) (node (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 8855355988668131672116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734814781461) (lf 1026943867457142880) (lf 46734814781461) (lf 46734814781461)) (lf 974931)) (node (node (lf 46732801187861) (lf 963886877550231636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 918834387998048310) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 134703462613062) (lf 16711950553) (lf 16711950553)) (lf 893021)) (node (node (lf 121506840682651) (lf 136349911810076) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 15301640282) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 8781559983183671934988) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 8412634126500250615852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1035944469373599828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076604459) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 8412724198492798189612) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (lf 15906676941)) (node (node (lf 1433745) (lf 1116987273641295883) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1026919677798596660) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1080989263351119972) (lf 48934106488855) (lf 48934106488855)) (lf 2007157)) (node (node (lf 1237015) (lf 1080989262411497479) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 8486511180285328752694) (lf 3691307031) (lf 3691307031)) (node (lf 6510321741) (lf 909804095508938760) (lf 6510321741) (lf 6510321741)) (lf 17249018097)) (node (node (lf 4228112407) (lf 1008892085552283676) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 15436071014) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971973) (lf 747680008495218710) (lf 59930430971973) (lf 59930430971973)) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 9150666019036560490540) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1035945570495938646) (lf 6375989319) (lf 6375989319)) (lf 132507192058063)) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1026919679543509044) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 16442523656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800631)) (node (node (lf 10805764245) (lf 7822230220953321111580) (lf 10805764245) (lf 10805764245)) (node (lf 20938407988) (lf 116561923440716) (lf 20938407988) (lf 20938407988)) (node (lf 69825498701903) (lf 666609716033650700) (lf 69825498701903) (lf 69825498701903)) (lf 3227913)) (node (node (lf 1297054836638056464) (lf 8412526040109193527340) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289221) (lf 963882478899740748) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8191246172719034187814) (lf 57731273252903) (lf 57731273252903)) (lf 3162431))) (node (node (node (lf 145136608681990) (lf 3449251) (lf 145136608681990) (lf 145136608681990)) (node (lf 11611234467) (lf 126455917625396) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 125352782102618) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510992432)) (node (node (lf 12013707411) (lf 16107044875) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930391) (lf 134701315325990) (lf 136904298930391) (lf 136904298930391)) (lf 1153058410315284696)) (node (node (lf 18143888236557) (lf 819740901202378780) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548461) (lf 131955623329876) (lf 1548461) (lf 1548461)) (node (lf 53332689952801) (lf 7305676342096147333132) (lf 53332689952801) (lf 53332689952801)) (lf 3277079)) (node (node (lf 6644097059) (lf 11543461932) (lf 6644097059) (lf 6644097059)) (node (lf 127008023109831) (lf 9150666036628746534988) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 8781623067663315697738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342667))) (node (node (node (lf 918820095555379332) (lf 3473791) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292645) (lf 954862083089530932) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974708232082422267924) (lf 1035951066711900256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007667)) (node (node (lf 12147925139) (lf 1117009264881107028) (lf 12147925139) (lf 12147925139)) (node (lf 4094074917) (lf 8486457137089800208438) (lf 4094074917) (lf 4094074917)) (node (lf 51133398278219) (lf 134703731048522) (lf 51133398278219) (lf 51133398278219)) (lf 2105589)) (node (node (lf 121506840682645) (lf 8265060165114212745244) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 16643981402) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430691488) (lf 8781343814799604269076) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3326241)) (node (node (lf 55528894275619) (lf 918828890439909420) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263389532354) (lf 116556688998484) (lf 113263389532354) (lf 113263389532354)) (lf 109412288167125515646877738) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 8855392013067104190508) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (lf 7315742797)) (node (node (lf 253969) (lf 11543830572) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 8855392017465150701620) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 123153758896224) (lf 121510330671253) (lf 121510330671253)) (lf 2023669)) (node (node (lf 10537312389) (lf 117656200593419) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675319574692) (lf 963870381855916086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608357357961290) (lf 118755510911056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2007261)) (node (node (lf 8117414157133615939724) (lf 8412670146501176623132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 131956428636256) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 738671708118220820) (lf 7181459523) (lf 7181459523)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 1080981565830021206) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129856929895)) (node (node (lf 1433759) (lf 1080962874132037639) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 98964502954036) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 9150666050922397696102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2040053)) (node (node (lf 84023517546408279781031942) (lf 9060728938) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 5534689831825006821388) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 12819112095) (lf 1026906485403975708) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 16107159664) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 8191327230915257237530) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 11812520100) (lf 7896026217641687826484) (lf 11812520100) (lf 11812520100)) (node (lf 16040714443) (lf 1080981566769725526) (lf 16040714443) (lf 16040714443)) (lf 131957436039342)) (node (node (lf 11879456909) (lf 15033491552) (lf 11879456909) (lf 11879456909)) (node (lf 1369155862660497424) (lf 1116991671688314932) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798001593970114710) (lf 134699570298892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130775)) (node (node (lf 14496743572) (lf 810733701947621404) (lf 14496743572) (lf 14496743572)) (node (lf 12819194011) (lf 126457528238156) (lf 12819194011) (lf 12819194011)) (node (lf 69825364418591) (lf 5682272791614206427148) (lf 69825364418591) (lf 69825364418591)) (lf 3195149)) (node (node (lf 15100813471) (lf 100067101294636) (lf 15100813471) (lf 15100813471)) (node (lf 12027664488512300269574) (lf 9150593979034708475980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 792726999885283370) (lf 131407143526567) (lf 131407143526567)) (lf 3178821))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 7822338320538517733428) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916739) (lf 131948912394330) (lf 14295916739) (lf 14295916739)) (lf 132507124990128)) (node (node (lf 12013756563) (lf 1032203) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 7822338321638029361206) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 1103492971191943216) (lf 15101272277) (lf 15101272277)) (lf 1040507)) (node (node (lf 33537319477269) (lf 117658213859356) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 792710507210866700) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244315)) (node (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 1622212) (lf 8486466160781729382484) (lf 1622212) (lf 1622212)) (lf 1621357445551800420) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 8412679162496524402732) (lf 125906229436579) (lf 125906229436579)) (node (lf 59928820162629) (lf 1035944469642133588) (lf 59928820162629) (lf 59928820162629)) (lf 7584194605)) (node (node (lf 385035) (lf 954857684640038923) (lf 385035) (lf 385035)) (node (lf 8707709976289488486540) (lf 8412679166894570913844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 8855473108646722584676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023651)) (node (node (lf 14295408773) (lf 8456454155) (lf 14295408773) (lf 14295408773)) (node (lf 1098981675319459988) (lf 8855401025763917086774) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584825607806998102042) (lf 134706147213392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1810621)) (node (node (lf 2214846491) (lf 1008892084881145884) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 15301689444) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 8191237155624174780436) (lf 15369789603) (lf 15369789603)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1026915281496997932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 1008923971389489238) (lf 5436465227) (lf 5436465227)) (lf 69826438324303)) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8855446060660679245876) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 131949851967594) (lf 122609976631495) (lf 122609976631495)) (lf 2023543)) (node (node (lf 14429708439) (lf 8412490002516081475612) (lf 14429708439) (lf 14429708439)) (node (lf 855784546461073558) (lf 1035927978309894198) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 6124985642184786214924) (lf 14832803997) (lf 14832803997)) (lf 3260675)) (node (node (lf 14966579355) (lf 85770363551772) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 8486457149184428113996) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820260004) (lf 765702103586127908) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375413))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 1441956) (lf 9150404814656219037748) (lf 1441956) (lf 1441956)) (node (lf 1071978770998051014) (lf 123152416637018) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856946281)) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1116991672091082804) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 76974069186572) (lf 66526963769431) (lf 66526963769431)) (lf 16577650871)) (node (node (lf 10404098780955983101962) (lf 7527091322972686172188) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103366039781530) (lf 13691240524) (lf 103366039781530) (lf 103366039781530)) (node (lf 1008928926440472734) (lf 7453178237092054122508) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244303)) (node (node (lf 15100813457) (lf 819749697295401004) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 1035940071595622476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 909820590197129258) (lf 131407143297191) (lf 131407143297191)) (lf 3227975))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350181) (lf 8412634130898297126964) (lf 33538393350181) (lf 33538393350181)) (node (lf 963886882651390098) (lf 131949851967578) (lf 963886882651390098) (lf 963886882651390098)) (lf 974965)) (node (node (lf 46731190509587) (lf 112157300195339) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 918834386655871030) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1103503967247908926) (lf 16711885013) (lf 16711885013)) (lf 1007709)) (node (node (lf 85837127663781805736230924) (lf 126454307012636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 136353804124246) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179297) (lf 909804095912099852) (lf 123710025179297) (lf 123710025179297)) (lf 3440925)) (node (node (lf 15235080355) (lf 7896125292435443646508) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 963886876946251860) (lf 1663051) (lf 1663051)) (lf 61030211084387) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1026915279752085548) (lf 12148056197) (lf 12148056197)) (node (lf 100344827939107644646129676) (lf 1080980466318524500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177957)) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 9150548929844295155764) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587207) (lf 1117018059967381604) (lf 48934106587207) (lf 48934106587207)) (lf 1859763)) (node (node (lf 117110136348821) (lf 1117015861950873696) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405335) (lf 1026920777310224438) (lf 3691405335) (lf 3691405335)) (node (lf 6241869901) (lf 134706147213416) (lf 6241869901) (lf 6241869901)) (lf 14093884496544902529086)) (node (node (lf 2080595991) (lf 1116978477548650524) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 15435907174) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 8191264177221939052564) (lf 1876069) (lf 1876069)) (lf 3440941))) (node (node (node (lf 2483200005) (lf 3506539) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 1080958476085968940) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 8855464093750886432854) (lf 5302214727) (lf 5302214727)) (lf 110621361578709332567834702)) (node (node (lf 5435957261) (lf 13690830859) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 1026919678201331764) (lf 16040452267) (lf 16040452267)) (node (lf 122609976533143) (lf 134701985955848) (lf 122609976533143) (lf 122609976533143)) (lf 8121147447)) (node (node (lf 118209782145171) (lf 774704906270769180) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 9150666024534118629430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915)) (lf 3514795)) (node (node (lf 1318945) (lf 98967589650476) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 954875279644983372) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 8781623046772594769956) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994466657705893576714) (lf 12080332852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 125351439925338) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129722695761)) (node (node (lf 3422773267) (lf 868363) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 12214550582) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 134701181108260) (lf 136903762043093) (lf 136903762043093)) (lf 8121147481)) (node (node (lf 10671579283) (lf 8264961085922410414108) (lf 10671579283) (lf 10671579283)) (node (lf 4094074909) (lf 125358553464916) (lf 4094074909) (lf 4094074909)) (node (lf 122609909481630) (lf 7453223273088327909388) (lf 122609909481630) (lf 122609909481630)) (lf 3195157)) (node (node (lf 2885984291) (lf 112161729380396) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 1080976068272013388) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 8781623065464292442182) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162443))) (node (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 9150503893848021368884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133264076869) (lf 8855464099248444571744) (lf 51133264076869) (lf 51133264076869)) (lf 974899)) (node (node (lf 46732801122309) (lf 1008922873824018516) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074931) (lf 7896161326730020814902) (lf 4094074931) (lf 4094074931)) (node (lf 2040025) (lf 1103503967784779846) (lf 2040025) (lf 2040025)) (lf 892989)) (node (node (lf 86322065875085) (lf 10470015004) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 15435874394) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 8191327223218675843084) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211553)) (node (node (lf 1351717) (lf 918828889097732140) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 116555346821204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 109412288176133265261609034) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1008900881645305900) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849485) (lf 1080980467258097748) (lf 121509793849485) (lf 121509793849485)) (lf 15906676909)) (node (node (lf 1695889) (lf 12080021511) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1035926877187555380) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1117018060370149476) (lf 52232641372183) (lf 52232641372183)) (lf 991349)) (node (node (lf 10256632915856606773254) (lf 1080989262411497483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8855446061760190873654) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 999881586956746760) (lf 6510321693) (lf 6510321693)) (lf 17249018081)) (node (node (lf 6375596055) (lf 8855446047466539712540) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 16107044970) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731139018789) (lf 855766399552307222) (lf 57731139018789) (lf 57731139018789)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 1080958477025542188) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 1080981565830152278) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 3288604689) (lf 14362402902) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8855473082258443518004) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 666609718516678668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986798679)) (node (node (lf 14563942551) (lf 7896017197248293535772) (lf 14563942551) (lf 14563942551)) (node (lf 20938948662) (lf 117661435084876) (lf 20938948662) (lf 20938948662)) (node (lf 69825498701855) (lf 7969660049559096819724) (lf 69825498701855) (lf 69825498701855)) (lf 3260681)) (node (node (lf 10625756950164884652048) (lf 810742498040643628) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 1008918473160212556) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 8191327237512327004198) (lf 61029808136231) (lf 61029808136231)) (lf 3277119))) (node (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 12080463924) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 126450951569498) (lf 6107603027) (lf 6107603027)) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 16643981319) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 12214681654) (lf 3557187603) (lf 3557187603)) (node (lf 15101272279) (lf 1103512761730449446) (lf 15101272279) (lf 15101272279)) (lf 140754200477940)) (node (node (lf 33537319477275) (lf 8855256896282189807644) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548445) (lf 136353669906516) (lf 1548445) (lf 1548445)) (node (lf 53332555800657) (lf 7453250294686092181516) (lf 53332555800657) (lf 53332555800657)) (lf 3293463)) (node (node (lf 3422904355) (lf 123156845821996) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489704943750) (lf 1080976069211586636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 1071975465952673872) (lf 62129454243941) (lf 62129454243941)) (lf 3375437))) (node (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 8265096207105371308084) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 9150621011627589025888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 811091)) (node (node (lf 14295408787) (lf 116556688949259) (lf 14295408787) (lf 14295408787)) (node (lf 4094074901) (lf 954863183674900534) (lf 4094074901) (lf 4094074901)) (node (lf 51133398212635) (lf 972888578441543754) (lf 51133398212635) (lf 51133398212635)) (lf 2105581)) (node (node (lf 103914654638221) (lf 8412634117704157593628) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 1032282) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8191075026037589147668) (lf 1859683) (lf 1859683)) (lf 3424547)) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263389532354) (lf 8412724220483030745172) (lf 113263389532354) (lf 113263389532354)) (lf 109412288176132714901618730) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 9150539918246993887276) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 1008922873220038740) (lf 44535388921925) (lf 44535388921925)) (lf 7315742765)) (node (node (lf 385041) (lf 11543085067) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 9150539922645040398388) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 9150666047623862812768) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007267)) (node (node (lf 12147990677) (lf 123151745499147) (lf 12147990677) (lf 12147990677)) (node (lf 1098981675319574676) (lf 8265105215404137693238) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357961242) (lf 134705073340496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2007229)) (node (node (lf 8117414155484147122316) (lf 8486457122796149047324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 136354475212896) (lf 15235342531) (lf 15235342531)) (node (lf 7181459491) (lf 8191093040436098662420) (lf 7181459491) (lf 7181459491)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1026915280154820652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 1117010363385856086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826572574827)) (node (node (lf 1695903) (lf 1080962874132037643) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8412724202890844700724) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1080990362862747750) (lf 122610110881991) (lf 122610110881991)) (lf 2007269)) (node (node (lf 12282159251) (lf 131949851967499) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 1026920779055136822) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 5682263784414951669772) (lf 15101305037) (lf 15101305037)) (lf 3195139)) (node (node (lf 14966595743) (lf 9150620974244193681436) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 16644030584) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304034852) (lf 7453250305681208459296) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3326257))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 11812520100) (lf 819754094268170292) (lf 11812520100) (lf 11812520100)) (node (lf 14966972615) (lf 1117010363788755030) (lf 14966972615) (lf 14966972615)) (lf 1080995317645164718)) (node (node (lf 11879587985) (lf 15033171979) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 98964503085108) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 972854493581082636) (lf 1777753) (lf 1777753)) (lf 16712130743)) (node (node (lf 14496825494) (lf 9150395794262824747036) (lf 14496825494) (lf 14496825494)) (node (lf 104466222563498) (lf 13691076684) (lf 104466222563498) (lf 104466222563498)) (node (lf 123710025162959) (lf 6272586616372495335436) (lf 123710025162959) (lf 123710025162959)) (lf 3326221)) (node (node (lf 10805813393) (lf 7527091331768779194412) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 1026932872340865100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 909820588586516522) (lf 127008828350631) (lf 127008828350631)) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 7896125296833490157620) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 136347495776346) (lf 14295916691) (lf 14295916691)) (lf 1153054011731837104)) (node (node (lf 14161240211) (lf 112156226453511) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 918834385582129206) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 134701986218032) (lf 15101272277) (lf 15101272277)) (lf 1007723)) (node (node (lf 33537319477261) (lf 10469720092) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216672815) (lf 126458199326806) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600452128) (lf 7453340366678639755276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277083)) (node (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 14497136836) (lf 963886875604074580) (lf 14497136836) (lf 14497136836)) (lf 1621361843598311524) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 8486466138791496826924) (lf 12148121765) (lf 12148121765)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (lf 7315693645)) (node (node (lf 385055) (lf 94564040146955) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 8486466143189543338036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834291348) (lf 9150621013826612281444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023635)) (node (node (lf 14295670933) (lf 1026943867054456843) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 118755511042136) (lf 1810525) (lf 1810525)) (lf 1153055660864929980)) (node (node (lf 2214846487) (lf 1026906483659063324) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 131956697071716) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007363) (lf 8781532965983954173972) (lf 15504007363) (lf 15504007363)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1035922479409578028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 8855446079352376918102) (lf 5436465223) (lf 5436465223)) (lf 69826438324271)) (node (node (lf 1140957193) (lf 100064014286855) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 9150593965840568942644) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 136347898544234) (lf 122609976631447) (lf 122609976631447)) (lf 8523817079)) (node (node (lf 14429905047) (lf 774704904928591900) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161190) (lf 1080963973644107830) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (lf 3293443)) (node (node (lf 12819095703) (lf 9150666010240467468316) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 954875278302806092) (lf 15369609413) (lf 15369609413)) (node (lf 1099004218327990436) (lf 792723701350400036) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1080987063388209242) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 112162400469046) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 134700107366420) (lf 66526963769429) (lf 66526963769429)) (lf 1117028512710705334)) (node (node (lf 10404368998033136959498) (lf 7822239228152575868956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104465551409306) (lf 117661971955796) (lf 104465551409306) (lf 104465551409306)) (node (lf 123160269340830) (lf 8191048000041778364428) (lf 123160269340830) (lf 123160269340830)) (lf 3260687)) (node (node (lf 1008894837821505680) (lf 8855256905078282829868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430036163) (lf 8855473095452583051340) (lf 14430036163) (lf 14430036163)) (node (lf 135805189808295) (lf 1071950177185366058) (lf 135805189808295) (lf 135805189808295)) (lf 3260743))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 8486421107193269551156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 136347898544218) (lf 1744981) (lf 1744981)) (lf 1007735)) (node (node (lf 46732801122323) (lf 1080976068271767563) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466531) (lf 8855355989767643299894) (lf 1466531) (lf 1466531)) (node (lf 16711950553) (lf 107760394567748) (lf 16711950553) (lf 16711950553)) (lf 1007677)) (node (node (lf 88521223397525) (lf 10469851164) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 14362329174) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961569) (lf 8191264172823892541452) (lf 123709890961569) (lf 123709890961569)) (lf 3490077)) (node (node (lf 12013887651) (lf 918828888023990316) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1008922871206723668) (lf 58829979623499) (lf 58829979623499)) (lf 61030211084363) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 94565114265644) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939109294114897932) (lf 1117009263874359380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175177933)) (node (node (lf 1187975) (lf 94565113888779) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 963869284760207412) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 125352782151780) (lf 52232775721031) (lf 52232775721031)) (lf 1728691)) (node (node (lf 117110136283269) (lf 123153758814219) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 1035927976699183158) (lf 4228309031) (lf 4228309031)) (node (lf 6241869853) (lf 666609712007053320) (lf 6241869853) (lf 6241869853)) (lf 14093884496544902398014)) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128261) (lf 131956831289446) (lf 46734412128261) (lf 46734412128261)) (node (lf 59930430972003) (lf 1071938082557263892) (lf 59930430972003) (lf 59930430972003)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3539307) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 1116987273641803820) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 1026938371241181270) (lf 6375989323) (lf 6375989323)) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 14227767303) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8855464075059188760628) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068439) (lf 16442327048) (lf 135804653068439) (lf 135804653068439)) (lf 8523800679)) (node (node (lf 118209782210711) (lf 98966515908636) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1080963974583681078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034719) (lf 7305577262904345001996) (lf 53332690034719) (lf 53332690034719)) (lf 3178761)) (node (node (lf 53328528793629) (lf 7527082324569524437036) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543813) (lf 963882476483821644) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616135) (lf 8781650068370359042084) (lf 61029942616135) (lf 61029942616135)) (lf 3211577))) (node (node (node (lf 1188959098322862084) (lf 3408249) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 123157382692916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078755344) (lf 1080989262411497562) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129454063665)) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1103512761596231716) (lf 14564384981) (lf 14564384981)) (lf 8121032793)) (node (node (lf 86871888846994) (lf 8412535038512355262492) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094009373) (lf 126458065109076) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 738667311682322444) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 2886000675) (lf 116559775957036) (lf 2886000675) (lf 2886000675)) (node (lf 15503909063) (lf 1117004865827848268) (lf 15503909063) (lf 15503909063)) (node (lf 1108012517094375590) (lf 999907975907491910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238057828838834188) (lf 918833288486420532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632900) (lf 9150612004428334268512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007715)) (node (node (lf 10182836931262867980292) (lf 116555346771979) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187621) (lf 8265096208204882935862) (lf 3557187621) (lf 3557187621)) (node (lf 52233044189267) (lf 134703462809670) (lf 52233044189267) (lf 52233044189267)) (lf 761917)) (node (node (lf 121506572230797) (lf 7822338307344378200092) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 868442) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564941984) (lf 1071933684510949388) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244321)) (node (node (lf 29140078338083) (lf 8855355984270085161004) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 1080980466318393428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 109412288176133265261609002) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 8855446056262632734764) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 1117009264277127252) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906480301)) (node (node (lf 1302663) (lf 12080701492) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 98963160776756) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 1080990361923174502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958565)) (node (node (lf 10256777031044682629126) (lf 1117019160485757030) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 909820588183601160) (lf 6241820749) (lf 6241820749)) (lf 17248952545)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 16643981418) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304280644) (lf 891795196571336726) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1116987274044571692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1117010363385987158) (lf 7449862223) (lf 7449862223)) (lf 131957436235982)) (node (node (lf 5436088337) (lf 14362001419) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 9150620987438333214772) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571222) (lf 1103463281961631756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986798647)) (node (node (lf 10738647188) (lf 810733700873879580) (lf 10738647188) (lf 10738647188)) (node (lf 12819341483) (lf 13690945612) (lf 12819341483) (lf 12819341483)) (node (lf 69825364451415) (lf 8191020978444014092300) (lf 69825364451415) (lf 69825364451415)) (lf 3293449)) (node (node (lf 1297089471455674384) (lf 8855247897879028072492) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377182341) (lf 112157300310092) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 972868785957175334) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309887))) (node (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 95669055742114) (lf 131953475846196) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107619411) (lf 1080990361923141722) (lf 6107619411) (lf 6107619411)) (lf 132507192107185)) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 11289650596080848748562) (lf 131953610063926) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 16711885015) (lf 134701583761450) (lf 16711885015) (lf 16711885015)) (lf 1153058410315284696)) (node (node (lf 15944730714125) (lf 9150404801462079504412) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 14228111444) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800609) (lf 765688909446594572) (lf 53332555800609) (lf 53332555800609)) (lf 3326231)) (node (node (lf 87650737709102135901454371) (lf 125355869110316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564253893) (lf 1117004866230616140) (lf 14564253893) (lf 14564253893)) (node (lf 66527500755045) (lf 1071975465952804952) (lf 66527500755045) (lf 66527500755045)) (lf 3391821))) (node (node (node (lf 918828892453732493) (lf 10470088732) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 95119232770189) (lf 8412670159695316156468) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 1035951068054077536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 811059)) (node (node (lf 99516339626131) (lf 1008923973335646294) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 8855392018564662329398) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 999910175803162698) (lf 52232909905995) (lf 52232909905995)) (lf 2105565)) (node (node (lf 6936696433977169445004) (lf 918820093004709916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8781370836397368541204) (lf 6913040483) (lf 6913040483)) (lf 3195173)) (node (node (lf 55528894275589) (lf 8265096202707324796972) (lf 55528894275589) (lf 55528894275589)) (node (lf 13826097355) (lf 8486511196778003169364) (lf 13826097355) (lf 13826097355)) (lf 1941613) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p35761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ca2d7c6a70b5d16c635385b0891f1aa4247448b8d52122a243c6a9090d1236354848c860f1aac183430d8d560c32182c6ab06091b7635286dc8dc31a943704e378d8639da6f3c6ab1c6d1e5e0278de680a73b64029405b8ac2016a0c0c8470f2d05fe0c0870d02fd1e7e30f828a8db7137c36286da8f1b1e7c3c64f238c3e107a1eec05107b91efe40687be801f0c6c00747db8f821f6a4bfc40912fd1d8643087609e43009c1e04f1f834602aa78ec02907813c6e09380e89e330f5c2604e918d76381a281c2b50c9113f628184fd1c0d1d3e0608e90812b1d3c04a4f1789e215ea3a1c74300d53c5622480aa9e2701147534f118ca6114a787c7c90e6d3c363b187ca9e1713c42b84f09813a01e23e6c7cd01293a4e14e8e928faf218c3eb4749855202aa02bc045012a1d24430873700ae001474a4f0785a202aa782c03d00f5015602280549d630254758811e80ab015400383c49d9b013c15580aa80b7016c76681be9e07155c2284f018aae115277fc31d001d3bf62f88e069df700bc0354ef9817210d43954eb9885a011475c4ef7808a0f1a77ac0950e9221843f284529de7111420147538ea60252778c557037d3ba677484249ddf10141ff4eed807a01e2775c045023d3ba61be840287ef17cc1fb472b808a1caa773c74901293b96022805a9d2b3a541144e419c820b12425c86910961a0a771c73b0f413a36746805a9d6b011402a4e9f808a00cc02a47878ab61152007c0451d6a20343c38227001e001474f4eb5808a1cfc3ae8eb48f9b1f3411647bd90761ef23c8c80d0f213b8615786489dbf065c02f8ede8f8f214c3e347d38f821f4a76fc369029a1efc40687688e871d0c04a474b8e96025276ec2af0cc13b6e1d28e109db33b340dd4ed78a22117c299850684ab018412a47478fd61f043a34eab81e62d62142c0c5050a3aaa76ac6f910ae21a443347358e6a1fd2769c877100721a4401485990b621623a8c75101291ffe3ff881510f91fbe43487ee9da308e419747178d7214e438b487390ea21cc73e4ecf88961542745c0991d151e2e430878a8f07214c3c14ecd8eee1cee429873a9d97011c04a8eb102493b263c6879f05851d1643187449d8f3a3c1614e078d061be470388489d8b3b0438b4ec38d3a39f4760c6f91c0e21ca75dcdef102d3abe2d08e9d8d063a7440b4eab807601e23e6ceaf0f051e060248eba8e871d2443087428e6300f403e47258f021e1c39287310e6e1f44755474d8e9a0252395c0950e921d34392872b0e6e1f34755ceab00ad3afe42987cc9d7b1e1c40687d09d77075c1144eb986f20f1a75bc379093a0f323acc047017202543a4874d0e4a1cac39b87591d6b014c001811c8f3f218c3cf4ead9d5a0252759c8530eb13ac63ac8eaf90a61d32756c74f1c7204723d2c7310f493aae00383c68eaf21843ab4ea9808e00c405b8ea780a63a3604a8e8d0e6d1d9e41d87668eab1d543c04ea5832a0472751c8610f011d8e43187628f9321843e44ea1812a1d8c431874a8f0b06ec04a8e8d0ee51d6e3ad883b0f093a7e08e80530eeb1d5c3aac8610e6d03de0dd80f70eea218c3aa4e9d90ea212274dc7310f0d3a6615b83329d2f21dc417c869105d3a563c380950e621d42749c1d7044d3a461608e8f812a1e74746c8610e913a2e01c8078908b196c399c73310893a2635787151be337c436c4e8793ae132c4ec4e858d520eb429584868dbf1aa426a86de83db07ac0f686989d071a9427486da8e6b1cd442f4e81825e0cca73fc06d085139f63578e649cf70d840838e6d8d560b8418345678df2159c73688669cf31b1c72d4e778d4a1c6c36d4e759c5a00aa739c6bb0e2d39c61ae81071cdf1a9417183069cdb21a44074e6b838e39a608481829ccf1aa423184d70a5a04242444e658dca1c5a731c6a905c6043c183484d909a1a0a3b6c76d0fe3216c3f84801900221d43b54e618d4a1b0c36e4e5f8fda397643a88009cb71a9436d4e598d06201442d884c8ff321d43fc4e5786920d2c177825e8f5f216c3d74e55804a009c2c94e538562097a728c6d91c9f158c408c85910b62042726c6a70b561c242434e4b83ca078c1a64e4986920d340f18e478566097a722c4b5095a03a2261c3830985390e220838308051b8e38e86e29c831e04430879c9c7f0d6c1a64e3d888e06c425a854c8f7721843dd4e3b8f9e38e641d875a9c6f0d6417183049c6b069c2a84e33814600aa718c69f0b4e38be37c881b10b621aa716c1e503ce1a62715c443080538a6362854a9c4f198433582af1c4b112c0554e238a4e1092710c68d0d2612fa70fc1a70a99387636186e09c3714d42b34e198a4e10a270bc6a50dc5385605281ce9c27031c16a44c388820fea25ec4c30d1e12f22a7c6ab042e16ca2a5c54f014e152a708c221041a00aa707c52f0e1d383628a86e907de1814705c5051c131be44008e0790ea2192702c6e90c0a0fbc2fc4e0390ae206643488189c031be43cb884710d937fe293870e9bfb08e41994dfb8d2e1a3c0d481ab066137e6374851507de142a6fbc5cd1bcd37d628885069be7037407381829be321546f7c87510e537b6073815697d32fa460184cb185d2fa626684cf17d137ae1ab89e49bd31194233802a9bcf07a4158823e9bcb1444374853308be14126f1c60b0a36104236cc69d0db1) (ReplayFast.packedGroup 6 0xf1a80bc653058940560d480df0271404e2fb901186ca403e1278346a01b202443e8807105a189c2fa862d8ce21c4a2a0c5410c5a1c4a0c4c52f00ee0622371c4070ac513ce27986e2a01715fc2d0500988b6132423c50078b82203440b4fff88b63ffa757c6f50de21bbc2bf8eaea00b1bdc26485390e2e400e2b29001902621f27ffc4c90e2e11e43f888789ffb041c1834ffb8a4a1c3a7fcc525090d3fde3638ff58e361b727f9c6270e293fc624386930b553fbe4168fa49fdb0acc1b84feb8d1e396a7f4c59f1fcf206c4184fe58e361c3a7f1c6150cd53f8634a85b09fbf1fd44324fdd8d8a396a7edc7e108293f6628885649faf180c7b54fd58fde20642cf867d08ed3f4e29f850c9f4b18047d24fd1843a0c2a7e7c2e3060d3f3630385f9909e208c2fc4fcb825e3f2636684c49f8f1b341984fc587663f0e231848a9f83031c2b881a71c4d3efe38f870e9f7b1c7c2bd4fbb8fe211da7dcc8491f6f20b42fd4fb588c612227d9c2e106113ec641187929f5f13942434fad877216c27d5c6cd025e0cc27d4c21d1bcd3e9e26385709f4b189c2fc4fa386ca0d227d0c4e107d53e7e41187dc9f3b1b340978f9b89c212fa7ccc80f0ac53e5e366812f09ae12fa726c3b31c993e562c6802a9f271c2c38086609f2314d42844f8f900a3e363f884789f170ebc2144f89889e182c2094f87822612327c2c58d0b1600aa7c1c823109d3e062678477071a10a27bfc06300c218042fc4f0785923c1a7bec35b0e1d3d8e2898f629ef7072c0e180aa9ef304242444f7781e605aa7bac79b04ed3dce10b83049ee313942b84ed59daa1b627b7c7e1100d3db60f1825e9ecf018c02e8f669ed7018c0308f649ed321644184f67889e104a7b2c5810bf53d8e22e850a9ec30ffc201837d1c313d7e1bc8f549bdb111c0d084ad1bda072c2a64f5d85320da27adc0331eb302e475a47bf8ea21efc1b44f578a5206227aac3c71ea73c3c75a4f518c3e109a7a7c319023915e627885738af21bfc2b94f4d8dc6073a7a5c6991c5a00ac2c5822280a706440294f4983360c7408e4f47827212a40a44ec384c607547614f4589b215c22e4c59d1ae1170e2e185c90d313d0e296870e9e830eb420f4f3f855a0b521c3c387070a1a6279ec36106091d563aa82289e7700c402c4f39907220142824f3785c20c1279ac44707b93cce02681af01553cc63a087eb08a93cbe18b8e929e3f013478f4f2d8afe1692795c37105d20d32712c1b31c493ca626984631d093c9e1ba83c49e4b035c09c4efb80260f1a77bc44b1ded0ca619483210d3118de14b85b90ca218da712c2bb1c490a2618d8ea4850f0a24143870e9df312740924ef78576191a775c37b07b93b9e71682229db33a6c39f8ee49d930aec78a4ec5875e16aa761c2951d92095a0bec17d00f13ade71785a49d530094070830704453a5672e85049d131cec7724e73861e0dc21bfc38106fe1a626faceb50eea3a926f5c2bb06e11e3e05c82950062098c0ea825710e21e3a6f1c7e310c90cd6366832e865b0cb4348833490eb1b5c19e48718e763ad202dc04500b51d0e02e874290df012474a47cd80921f32436c6e51d8921ae0318ef88e4b012c3924869831e3aa23c3c4310f0d0fde03183f690cf10dc75b48638dca3b0a430c18f1dd5216e2178ef690a7017477d48518dca3a22426c6e51ce5016602280588bfb1b9c2fe45f98dce17e22fdc6e70bf517de37385f68beb1b9c2fa450d8dd21432284c6e90a11141637485048b471a7c2d145a58d3e16920a6c05f0299089e024822680d70174035425780c2095a0a7c05f029d0f2602583c8878f012c1e343f580c60fd21e2c04b07890f3602583cc8797012c1e5422b809208aa117c049045d08a60248228845b01241164125808e049208fc047023d048602381208247011c091411d808e04721f9c06307e501a602e8068908f113c6f143038d460c0a23dc6a108f511fe350847e88fb1a8423e44798d4211e2389c6e50e25142e374850a8a0f1ba4283483d8dd237d223bc6a108ed1c5637287148e331b9438c483b9bd625c22d3c69f0b4d167e34f859e8b431a7c2d046db8d4a1b6a41cc85b1099077e42d81de8ffb216c3fe481b90b6206a419c86910a11f7e43487de8e53214c394482990a620a240ac8611dcd1c8e43087228fab218441c47c390c21f523dac7c30f691e6e3e1879a8ee31f0c3b84813902a204a404c81510111fd640a87f48fc720543f1476f902a1dba416c8471065209e42388268fc3211c3f0481d908e20723bec8750ef9208e43a882c901b21d441147c18f8220f23f5c7c10fd51cbe406872e9057203441542df90760b7a3dcc83b0f711de641d87788e4f218c393477f90c61dfa37cc8710df1219643786f890a3219c37c484f90ca1be2424c86d0df11eae43586f88d07214434147a9909e1a0a3bec8490d050b7e3d482de8e5f1eac16f41df8efa077a00ac72f00291cb639680148e531ca400a47278e4e0052391c7230029014e05b804500a53a4e0248e929d4b034c0238ea49cd714b47354ed78dd23b5a38bc6e50e2d3a0e3618e828dbf1b1436f4e6f86b239ba731c3591cc51b8e35286e29c3b1a9470e45ad8d4e16b2184c6ab06110c2e355830a9bef013c6fb423f809e08fa244c6a9091104e602681388b571a9c2d545b38d4e)) (q (ReplayFast.packedGroup 6 0x1c2437e857109ca22ea8b2c05f00c614c428488c2a2c7160446648ef9cba142a13ac6e70d46018c03083531f9a018c02e80611c0209d4329889b90921f8420948899112186c45a4889919a17fc02e8061113623bc444861712422264491cf6b03fa0d4c7ba8836911323bc2ff805d00c222240fe835311da09dc7d88f6a91df186430f88ee9137248c44d861f1169248e35185ff00ba01840fe835304ee1e6c8b185ff00c201740fe835304ee1e4c4118f6b0f2a206c37e85a10bba178c4688e611245226e35186fd0bfe225c3738f6b0b0220c4416881b22ce226c2f19164a2d30ba4197516789ea385a8b2c84905f616828b1c6770df1458635c8712a2bf134c243515d905e210432d515b89c212f28acc359068d05f6061817ca2af18242cf51559eaa08aa8a9c6950bad22b618d88aca2a302e4392514f8eea3ad28a6c6970665452e17183590691452679281488e4b3d543925147889606cc2a850d383ae434a8a2c03f023125e62898978a2870e5481d5141a282450c3058609178d450e8a08c930c1e2f528a0c6010c0a180c5e444a38996116c25149798a42147c4bc513f86aa0d5c4e0513d8a4a122289dc6bd0d661ae46545139818e15ca89bc34d04f6392289ac56108a944ce0e982a3044d44c634c837f225f16440154df18d5e37c4389512d8a32133c82e4e5383d2394a895c2a3062e1f32894c4430aa13f861af8fe083b714a41b1871f03b5449e8938b5309962e1a893c4c9099a2d72320c1e1047d18fe31f80a90c81401e2bf8dd30c52401a47fc60f0b3d23ce47f88f5099a23ca47fc4cf099623fa892c2d91c0d21c62de8870a24714ac246504d82e201ea815c51308ba11da3c8d02b0ad1095612a87912099356602e80631ab144860ce911f893a047a19bc6cd066d44762d5911b8d26123288cc6290b7d445e028804d0d261a3426251158d2e444e34884c490a71014429511183ae21ba3c0c29d0f01076e30c870e83b3076c0ec877ca21f1df442a510d8b02180c2d0510b8b1216b2884c6930d1a1302707c6ab1c1d441e2bf859ea20b0a8c77f45d98bb21a342ea51038d5e1c4a880c61f00ee10a2824c195209143fe0fe86110b4d3d5600980051ea943f607581b5027d43ee30a85aaa1f314444364dd988b611da6ebc6c721e5370e77182c29a470d9419b4d2180a2013423184c09a3b01440268d231a3a126c6904dbb89ea1b8427a8dc10d86385c38d8dbb119d3706051809f0aa11d6e117875b024936ee05180a100a2013c2da86471bae37046dd85b71b85375e87c8dd70b72376287cc5bb0b7a378287bc04f009a1b1c87ac2e9066506261b181889c1f0d847074fe18c3a08747f08304a1e7013c02682e1066543c6028804f0f9f16242eb40558e7a1f3c02a50ef83223d72876c775024543ae14b886e8e4b1c9411450e98d261a5c0f950e784be439617490e386b60d22438c2a504511f6643887e88f8f007401180291bd2122a1cec42d080e0fcc1ce87c70fb1438604e809b0c911e160c88784a1bf01e403e90dd86ba383a86dc501029d4366061817100f1435e23490d587161a62869c29d045d199633286fd0cd13dee7bd90c2a1a3212441685f4a19f20b440350cd90ae20642cf50cb8d621b62864c463218f1b3434c50c58b02167a861c5290aed43060d29026a17b180429a90bd0cfa19cc85fc5f51d2e1c4a85ec5350c0240346f150bb8d5e1b62239c67d08e616927ffc5191ffd105e1ab8416a17316242d550b78fc6207a20bc61300ce21243f08416a16b1b3425d50b38c12189c2c08fe90be942c617381030615378e28885350a09211e28d8de3108d42be31285830be942b61b1861f00ee0a32855c3a5076e00aa3b6c16d0eda11f2790c0191e4142a601e8080a14f1d5475a50a58ff21282851c6bf0b06381a850c57f0d3e381a7ddc38d1f75427e8158564a13b3f7c804509b89de396a26dc4db1fb942660fe8302a12f0e5484ac68321271fd423b50918c2a1c3a847c3ef1bc942362978424a11713ac24450898c461c52843c4e1210b0f5c1f347b1903a1ec2841c0eb030d42063648f18a0ff14942688fb4a0fb1be43b8816aa0f716042d0507987de17d283bc3ef0a0941d61f785fa8fef1ed43fb507390921ccc32c4845908a2122838c849103a167a837c82d0bed3d7e21a8f5ea0db3e0c2fb506b9d821c52834c45d0a6a3832833c7f508f1419629a85068e6b1cd423c5063907221e2830c45d1f1b3e343d5505f9fbe11da82ec69d0db2215c82dc819106619dc2d050598eea047282bc6e50c0e18ac4198877208507be0f781f10d31415638086fb05de414e34c81f1069941466f284cd0a66413e401880f0ac9413603082950ea1412e2b68552a093034c75850478546067c3a6504582160c321c2c4b1070a0f72821c6b70e29410606381a5015540fe06381a70155374e304900a90e721cc42a4dbf9bbe36fc2de8dd2a07b0f3c0155035809a40d281dc5810b4940e620484071a693d4e7a983c4a06f3b4c283503580a212f2819c0c31a7540c62178f5307953b0e2f98ec2a05f173411f502d832a034c0a6502b90262192814c0bb085a3ac2813c2b30155409606680d31a4d3ac60238eb0a047010c01550218b1e407e3658698a03b027404d86448f1b0a54160878d04a9406e2d8861b0c3a020280cc43d0b6e) (q (ReplayFast.packedGroup 6 0x440437a90c9235f295452c8f631f6f16047db8806a35b1a2c8714f7b85663dea8d5c4cf08fd45268a48146a3530b6485151a78c4a304a8d2cb5f1f062d6a2fec5830c5617f28d1c6270bc637c284ec6e70d42269464d80f30c0242722f6c5ed0e2546860f185b0a33f078c2d6519d8fea217c85d519b89de15c28ccc62710a1465e8038c9d1f0632628cad007186a3e0c61b51938672252a8c8cb9316fe25ac0798fff16c9463e5ac8ba1170625bc0798fff16d14636416900590f61c520b2ca57126e294c7ff81652009462e1de821f0b6146261d783e49f071b947c151878d4645628c1c9af01e6306a8c0c69d0d422a1a8bfc629208545ee0d080aaa01b0ef42144fefa2f240343739007109231d47f78c78a2ef45dc8bcc35512d145de5bf86a3200d3dae2668f6a9f731b9c7dc5175898e1b82560c601109220b47d28889158145ce372883310ae42ea804cf692195302e80486e72192401c4248c0b1fde30228b8cfe70b4145ae3008c98a2b3401c3738b93171e3e0e7d286011f05450e1aa896ea26b215c36c51198d42440652e900714b1436e15a8664a19329441aa8962a17b29fc54190af8d3e401a83ec355200d412e19c8956a08f2e44820c33915b1198e15a8662a0771fd42ea5017a02e18244d04afd86722bf2818c33912b940be1d88428a02f180430189a2a01b18043018c749ffb2d643738ffd16a9402630086031811401e3738ffd8c0616047dc4fd38d420d54079907c9f5f2e7c7c8c33915b93dd6655860919293dae31485391be13d9e15a86449eb729743018a589e9f133c2648a948bf31b9c2fc4f478dca1b9c5634eef88b6428a3b6c5210ed9105e29184169d5306c47a3405b8176016a70dc0d71d51374e05d91349b9b17748034dcb8d6e446202ac0bb00a9371e14c82c4873b0ddc1ce4da98182405a6b4c049208d358e05d90309ac3180c8a144a38d66128a6adc627217935660cc90da9aab1aa48644d1f8c02403268dc2ad208134660d3904a9247066c7a7492188be3f4a48cc5111f21243e3058f6692171c7c33548f98c2e19aa3c3c0bf0f0d0fde21c83f690cf012c433489b8a22386a44cc5251f5d225e0d69128912b06b40ab48938a5e4402447c6032075222630090ae8eab0d847fe46698bba374a32fc2b9205d18860d98dea8bab146480445c985c6456226dc71d09b509d601d8222837b09d44508889080a1a8c2ff85d50cbe1b9c0de87550cd2188402e806100c6357444485ff0c3a0a0448e8d551ed620d43f185c9082919a60de875500ba018c30c80611aba228437e888f1aaa078c12f82b5055219a2447c6150c3245aa3aac8a104ea1d540de8889080a020c006800100ba01844478893088a11046b08d5b1a323ad439b87c92032357a449c8a11dde2222447c3ff0152097c0148400911b16f439241bd914209d42ea865f0dce222420286a30bfe225c48c81bd0c432264310835322f106f60de87090dfa030c2bb80c50cbe24642ff806300ba018430a888d1b96371c6d3855b1126248c487488d8136394c12f81e3048d06f632f89191112101438485ff00be018c398807d007206f444c862106a645dc403890b0a163d8c22c848d11f106f6444840500fa00e439887090bfe017c0318615037a0d4c44a8f6b111e20d4404850b1ec61164246888c837b101403f81590dce1a8c04180010116017c031805d00c224846e58da31a3e05c46d38eb50e7a1de40de855b11352486202807d0076006c72991809233222438487030dfa17fc031805d00c2187430c8287050624746d48f6b106a1f8c20a859d1b99225e45082751112101444b809d07fa0df41c183e4912f222420287550e6201f400e83fd08820f923ccc69706991d5630c88da8cbf222438485ff00c601740308921112e18541a9891903fa09dc3c987991cba1f8c20a838d072a23dc32f891109d6121c23189028cbf1c2437e8f708bab09d445085ff00be018c02e80610a6245cc2ea8921112e185448c81fd04ee1e4c72e85091211175645082750a6245cc35185ff00ba0184373917f0baa197c0fa86f91eea45c232fc06100c636a402e8d5d0d4622248ba84050eaa020401c865e8eab018c030805f1b4601746ae81750cbf0bfc6c445d5914209d48bd86a30a6245cc8ba8e530baa026c12f81e305a6091a2eac8a10d4609d4298917322ea394c8bf917b0c2a002c046806300ba460c6ac85d51ac6091c0f1822304be35c402182b51a3635a46b98f5b0b721d522eac05f00ba018c6a681ad1ca6356432f82a91ae235cc12f85b9004207c44688749088e17528c2c44b056a02aa8b5d16b110d460e7298889080a01f400d803b2303097c1548246a2ff2284444840522fb110c1ff517b8d462224298917322ea1b9c20285ff113218848bcc84922ef018c02e806103021f844168277082a17ec0fa838d0afa16ba8bac6e70bfe187430c891d1f063daa8b9c353112e45c62ff805f00c645c444c8615112a3dac41a88090a12223a8b8c5ff00be018c30e8619123a3dac41a88090a12242a44bc9210c32225a8b7c44f0ac509d613a88a0a2db1b94374890c84eb09d446a516b83fa2332481c06312063794484516583fa09da8b1c4eb090d09d62ff888904ea458c30e8886a2c722242ff806300ba01848b185fb106a1f8c4048f67082a459446688c7072a) (ReplayFast.packedGroup 6 0x7040554fb7a17a1bd41278a5d243229448de83630a5e3f9403b83ed14aa11747db920b241a295a905c52f15762ac42c085fb241620c27dbcab9159a3edc557521b8472176290cc4450806485e1be8892a42b071c0c250bd84b642f4909c363223301dc44983a9223248460518402a41f16ac1c584029f0314bc7c051198a5e0ea41de802b02a603e40c34f8190ae1fbc7c050bd849e0fb488c90bca41b117429791c5100a482e3f88f80a413202443e8712a40f0e3444952038d8a12ea8ffc47d234b1fd440f519f880642761c58c0b86fa16aa331c2a90cc526960f8919e8de3111433045f9849e0fb44d285f90de24322541ca7b213a2a0a378c6f118160d548a191cd12ce268c8fd896c9afb117426791c5232a2012605c6f114ba298c52a89a323f6296a560d1b714c117e66be824f07da2b0435185f9234a2d624c9c33915fd17e656086a31afa264c4d2824f07da302c8ff92030c023e0c2fc862523f62e6a901ce4323f647dc5bb845d2406215c3f78479240b03cc4b75203972a48062f090caa3ff0fb45ce8ba523f61a8c5bc89a3172d302e351824f07da2e8c5cf86e70c023e0c3d58fb913621ebc3f8857d0cfa19fc0798c0aa3fb1a4c34684ba93471adc31585fd1346401641683652009268e22e86e70b061adc2fe8831106a20e440482d713463d8a560c3ed049e35f44c989a523023d1c52e8a5f158247ee1d790b8a3db0e342d551c78c52178442851af8352037c0ab51978d0211e28c3c33915bd397e33f8c0b860611f40fa838d0b6126ae6f28e5f0ba926964c98d7d1c86093c1f689ab23f646bc351919718161a8c3739187134a47344b391c712d5465e3519197236f0d544b951af8c0246048db8a631f4a189c418882d10f62984357871506ca1b9c52c8a55235e160422e814b23d947ee52f8971230f0d548c349ab973a29745ac914313562e348a186a30c12178c5d0917323ef131c2658b69097a0ce40978adc93571a8c7ba8caf18ce26ac372845d01e61eac3f891f588f211f426391df871a0f8a4d2d0071f0626928eec4d90975475e2228644a397131c25d51c79f4a1abc2c0845d10620bd441c51958fe20bf423c50d7995e319c37291f09f1f471422e84cf1f1d42768e38a889fdf2a6c6ad8aba9f6f3edc8e24c578d46401c4b549a9a1ae100a4c9cd7d1c86477405180a707f247ec4d48992985b0e3423e49a9875e472a4d1c14b21c5264e38e86ff04b60964721824f07da268c214806500ea00ac4d491df0d463fbc6058c2d23ae264c5c74c2d8d464734803909d232a11ac8f349a994ba2d648a186a305e22e843728b9d135231cc4cd8c4d0c1211744278fd31cba052c28290e30a7e0dc47fe8c2c93531b948a186a316ee471440488650c122e324d1c71d07da0e344d491df0d463fbc60591f523ae264c4d18c5701e647fa8fac6a30dce47348038c9b134a316c30091f4935329745ac91430d460e348fe86e5135231cc4cd8c4d23ee32024d4c38d228626a48fe50178afe17743049070935326a45bb86e50d46471422e880510121fc4432847d01e6405a4d4cc65135247fe8e2845d1cbe11f28fec6a3195a31a44d68c970dd247da8fdc6a506b6390c3878419239547e610985b29fdf1a8c7f751f78c1247d6079845d23e73f7c23e51f19c1247128f7c14b06ca47b641c82d721c547ae2c18fb8a3d31adc3148712a38f2a146ad8a7c93271a8c3018581200e17ec1aa8835238e264a8e7d1cf1829479e36291e589be12ea8f1c37d239547861b78330a3bf295c5318a5f1ab629528eec40306fa390c8e551db8d8617428eccb9d0c522e528ebcd5b1f0647561aa8966a3a70d544b851d18d4a1a6487186c706e1473e3148c0c935326a40798c14a39b0d544ba4d979afe36642ad8d96a39713d41f04c0f8c4e18ac60751c98c4e18ac55e4d7da37e35f283ec6a312ea41f45c951c79012471622e8de2a38700ac17891c188d61a628dfc445235946f638f8660a35b0b3c332505188ba41447b15101953e2aac5628ac708ba133c6f190519cbe11da80dc53f18553ff623581351f9135f61678d7c9f5f1a447fa4d7d88060df41c585ab1afa09fc8de4d7d86b6096c20191bf20360e2401182591c86093c1f6829100de107405591ad1afa06d486081a321c6439c34884c51ffa3ebc8e091769ffb295c52a8a6120a2294a6bec3ed0806008c013801d0232406c1ad91bf0522107412c806f015646b4127910106de35f47d786a31ffa0b6456c907d129535f61278d7ca203096c12c824f21c6439c16b8d7d1f5e3ff63519177220243247fe51018dce1a8c880896712e625d44b5845d0d5e160472c8de2a2031a8c1aa9007208d35f68c08a5d14aa24dc52c8a5714c6440429a900702ba05846be51ad86b61c7c8dc870f218246b28e0c6a32382401c1aa896712e641444b251c196e62e448288b64a0370b3c80d91bca37f1c6c33551bd88060df48de4fe58d4a3f928dec42923771bfc33551b7a19242f2880cf5b235e294280dc403004e055c0d0814b003a0df41c5824f07da019413f841d203644048dc91b723761bd41aa917712ce25d44b58fb7123146ee351900723632dfc4b58b9316aa46c45b951b98e3e15da8dbd143236546d672e8f62a36725bc5c18ba116b22ddc8d8c919100320047bb5101849e23e438d918114ba)))) (q (q (ReplayFast.packedGroup 6 0x495e92b8302a4cb177c86552638c0a49863018b42a4bf18143018a6ca4bb11fc23c838d0d020c0c0fa85b2a4b70b3c109828aa4b318ac52d52578d0211f292ac6050c062f2a4bec6050c0625f2929c7f508fd49363598b6ea4970ce457152498c56220a90ec339159d35fe0138d7ba15616ac2d9838b043e00aa0adcd7b1afe056c6a14ab78d420d540798fb90cfa2ada902c4450ccd47ae85585aaa3631ecc3da87f50df219e423e519fa15e2d1c1ca860f240a1a8c23f87f510ca1b945d04c5796862e3435186e70c0a3ee4432867d0fea11e40798c56a32318148f5511398e213246194fdf859e19aa7c5cfdf08fd3d6e1749020883314e484f42c9888a19220b2c1650592106492580a7241d0b260b282c9014e467a20ece43004e3ff420180a906e10b2620e85f906b60b240b28157004e100c2228f8b08361994605c2850b6510760b285f906b6008c1a3834b0d2a0bbc178921d181600aa0b2c5f906b6059420e8f2b859e0a3272cc1571e5505960b2871f1e1505961ad8fe50bf2390c1f6924b014e100c1c4918f02ca432452886a316b21b9c7ad8e5917de2ff46028c0715ee2f842c086030d5e0b6422f8e069cb31a8c72c4f5b9eb606ac0d7911306993d6e1a3834b0d2206a42624e598dce2d445aa8b5f249a14d4301836510ca0d2c404814b0a1105962fc835b2496029c201837d085201941c48fe51c860fb435081651cb249248c891b106ca06ac0d7834d0d2213147ad519186b63f942148065232146c6924835b0696052c8d85191a4921b9c1ad91b102960d2c1a68365035e1a4426292530c064642929c6a110ca213c4048def249e4714928c71716c1493e5be8de516dd49269249178a3631a848d691b12367188c4414e598bf2450c72c518f85d20dbc1a34e59814e100c1c4835b1c8639641b281ab035e0d3434884c5231d39661ad80a708060df41f6834b029610a403291b282cb492c053840307120d6c2fc8e431cb20d940d581af069a1a4426281649cb30d6c7a38fe507da0d1c16b8a5d14ae1a8452c858114c2295453186af08ba39648e2524b86b617e4925834b05930d341748deb06e20b24332524ba496055a926cb5116aa2d7c5ae85350c061abc4364f5b96e22d8c5bf8b890a7e1ae47ad524b804e46fc201524986aa47344b98d7d12cd05960b28a569eb7180c43641658d4229545298a631eb614d435c816510d9491e1a392458356055a868c6e70b02180c47bce2f0b41228e15d866491071b9c2c0860321a1200602f805d1212228c44188f7228620047b1522581324892921c3ad1125490636485daa47f0424246523d9bd2121c244837d020200aa91dc37d090600ac0a98186a47315f42d552378a560ee4214827f0b6548d629f85049cbf37a472f52338d7214fc436523189d648c2800d0010ac548c612d8023245e37a4742522f8a560eec03a8428a45b029c1b8522b888a1992914c5651023204436c522796ee37945b45143a2862972912c157013a487e0138402984314e4610521d803200748acc157014e100a7c3c52b07763e1a7f7c69d0d3e2ae27ccc8df124b0ce44544901920214e44924e5f89d63a1255bc6e70d421eac7dc87af0fe215f472f4aa18152100a541c8031f3117e62fc83ed156e2a848ac8a8322322d6c5aa8fef16bd3d9619c8ad0950745645508a83049e44641f6921d243e48847b28fa517253d961f686a31ec948765bc8b7d1fde2dca90bc33915a9475e9108b72a2b32a841b1852f07da45645ad8b5d16a22d7c9138d5b16a5456688c8aa115061a8c12c8e43049e0fb48eb9217243e48747d28f65a2b22e3c37a8f64a43b2e943009224a42f1b9c3518b7b16f22dcc5be85811f4a20c490e85dd16ea476c2ec86930472479c56a8b6105b21aec22d883895432a845ac52118d02142a906c3af11252a86550825b00ee008c1f68b77241a48445c1520da41a2e82908c1c90312041407c9217005544661b1825b2231008e011921095432ddc5ac825923ae0d8c2978e4307da2a845c18b9f244f1a9438e870e954311745d08535238a201440488030fe221f44078aa1173a2e7c8f48b950d8613245b491e724471a4c2e850bd88d200aa7dbc47f08ee0bfc2394ab78bf22a0c12d8e43049e0fb49099219156e3edc85e9223244e2d5403b83630a5e093c30185810bf620d4416880910f648a48de8b52a45314d46f189191bca440c22c814b169e18ac0c3818516ae1b2409d84c4a44f01dc1f6921f241a48842978b7f039246e2911cb5f07da487c91186f5244b17ec2c08b92a4471a8c8038b92a17b0d8c2978fe516ba0fb490f90bd2443180c7b250bd86c614bc7f28b909f9704bc8ad4fb7a432096c9098fb716a2390c8de824f07da42f437a8b7116e6133c2c085fb1062465422c845b06722d847e58ad4a17b1a8c12783ed200e2dca7dbc3630a5e3f945bd4ab78bf22ddc5ac9219237a01dc1f68ab7174248345c14ab786c614bc7f28b9e9543159423c81b501d60622541c25b242642f437a824f07da3edc52e8a8315422adc90f8a7f150a2a247f78a86956f17ec2c08abb1f4a2ada550ca9b15462a845528fef8bc64872541c3630a5e0fb4352870f0e3a2a0c52a921f0bf616045538fef156d487e22e807706c614bc1f68831106a1fc44048f630296061c075920708f9487690390b2a417) (ReplayFast.packedGroup 6 0x4a3c63e91c518c110760ad852102b22a740b2816106aa03cc35083ed083a26ac38f85270ae246e42638a15251a1b9c3508a2b18b2181c8304a158a4e49d47f2840315363d824d5c35501e6148435083ed15764a3437386a107da2acc4d586070f56213c3f88823251e198431185f50cfa11e42638fdd1c6e444a4d5ca15143626ac36d8a0c95770d5407986e70a421a84380871b1566180c80387ab109e093c3d78e5d157607f418182d7069a052c7b18b7a957728648e28a2095671b9c3508c77145631642bbc60723e110760ad852102b22a740b2816106aa03cc20e8abb193a2acc35292750aed2aee1aa852125512ade0fe90d095671b9c3508e4307da327462d8a2d18f249d422e86071356100c3d58c3707121fc436291cb08f1107638d8ba682b714840ac8a9d02ca05841aa80f31c860fb48bb815b0c461114201801d071242745c9841d0a4e3d848dc8a0b818601e220ec02706aa03cc373852102b21a848208ab30c0e3f343d5884f049e1fc44118e59251e17d4383867d1eb611e42678c7082b7390c290816101e60d5454e815902ca45dc1f68abb213a100c054809d014e1bc494986ff0e021c7c55b815b0c0e497426392bc82b705640e780f31c862784315815b04be29b4178834d068e036406f841d1b2236646bc8d97093a282a0adc1590036009408c807902ae056a55bc35501e61b9c29081590d4227a430387ab109e2adc3f88e5d049e29b400c82f100f20d34214814b071a3d8c8d58c52a2ef1b9c35086030f561ebc3f8929113b611748fa5069898e0fa255dc3ed1576198272cc2e9069a463c0ab4c578c0e277a55dc35501e61b9c29086a10e021c7c82082e917262acc303884f1cba2aec127834d02963d8c5b94abb8a421b9c3508355109e208c079815922ee3e3c8eb4ab3942a3e3c50d4a9d87fe10040548029004e2a7412f8445014e02a40ac8162953b1004013802907fe111405380a902c20564011835b14da093c54e866107da1c7c38d8d7b06aa148485781590d422f2c5d38c5920d245da54ec15907fe100401380a701520d6c536837d07162a7438f8aa7859e481254ec3ed0b560d54290824f215e056462b84cf22ed15de29384031ec21c3c54d85768d0f1a1434385d085933b741644a9b803a05f2537c5270ae1268e16b834c82c31b9c29081590d420fb44d1860302c205949428883109e188c72e8a6314aa4714330871f14ad05860ac83ed07fe1004054809d014e1114013801d06fa01ec08c8161049e058e7c98a6c82c3148491090af106a29544048f63149e05840b183951a6929b60ab8e5893471b9c29081590d42390c1f689a302ca4a14536884f1cba208c537909d0806111437892930e3e298c9478a9d238a2aa2537c52115362aec22e91c50a0a2a9c29f85270e3e3d145464a6d8c0e26d24d1c6e70a4205643508e4307da0ffc20080a9014e11140138389134629bc942909d109e2a6c55d8a6d1cba208c22e8e0d238a4a3c29f8aa715662a3436491dc94df10040138029004635ec52c49a382ae1a84302925f136e29dc534929306b629bc4d1824f1cb339641a552d78c46199296ac49d1a7d4b4e41892d19036402a965c6e725954a6e1279220a5330d5407985212535480e1aa80f30a424a6490152718a423d1c93852cf8d020c0a929d253103d4b3629c8712a597147c94e52c9867227124aac51912a94b1e169866aa58b180c30389baa58739843244f958b6616b41de8f94905320a43a64edd9dba19aa770cee10cd54b0634a8e48a57f1b2c199525d8dca1a8437c88650f6a1fd492e52bd875e0faa95dc6a7075e10a42d585b30d261a3401d8f4aa0bf1a8482f52b9955e2a5438b8acca56f0d4c49552b58a3225a27d8c5810c06223c1c684290cc219ac0328623057a17d47d88278a5670314332521580da4852958c1fd0c221a845d08b830dca133c8cbc7ab0f5e1fc48cb8302a55f1b3409784bea55b0ce459052ab82960d941a74dfd825e37f2954c6a107da4a32953cacd0c562afa952c2d3059602aa92cd25914c545a67299168a16f105485b85a4a537019c94d52a3898e0f82950c33916054a7e15e86649d230b64748529d872a181435088650f56401c3f1881b082a09ac6b0529b8d4207f41ca91b1082a0c0c3f0867b109143561c490d4a4072f1c35089f5144e28e451b83950dca21943fa847f08fa131c22c845b2406284294ccbc701e60d5435089f5144e28e41ca86e510ca0ce43fa89cd08fe11f426384cb08b242d45085297947e4a3c5195295909220b49475293a216176412086649853132c2678c28a5231a840fe90d106061a0436b8478a4ef180c93b528f8b0618ac2fa49b78c0e18144db528d91064a2e3118660a5131c6c33052878e363982844d0890cc14a161ab89b4a5070d4c4eb52819036358293fc339125149f67f38d60a4f70b6418152798d9645a25e3cbc70c22183c4fa4bc7944e184c5e352778c0e18144f95271937a0d5c93846638cc6097a93ac71b0de149ce7008276a4e31a844de8ab514e2184c1ca898380ce21943f1841492f72d4c28e896292ef25ec93889770a36260a938c51d0a462eaa4bdc51f0a3214844bd526d807601ea4bcc97924d949be4c58523176549b659d852312c549ae5ae8f659eca29423d8c7b1060549a6167828aa4cf207c41087b50fea)) (q (ReplayFast.packedGroup 6 0xba41a74f7b8152029c1fc802b06e20bc41a34f0ba44612ea73fc2cf0521365e0ad8b54925f13344974d9182b629426c7c603251e177c8044d81a51e3a5c55b4c858c2220ca639d0c518e3424c40f4c538a26150255ac45d153f116c6134a91872a2d2a4d6c615135526861c491e493374a1449b499186aa4ada4c6c521256925162978e7e925f14cc6f288050ffa20e418ac31509411bc6289851f14d1056e0ad870b0c32185c1ff8401015200a412f87090de246e40538027039229b2378c15b0c2e100472191e30de1200657991a917a51bc60ad8617073610041be86150c3217fc72183ed0de232143728a9108ba20046c88a1d178631cc1a983952546417a400c39b156a44041ca8a708de3056c38586190c2a185c1ff8445080202a4400839b014e1c0c014825f07160e247218c7104a33d6c1b8834702bf1a442e8415b82b6057c4c6841c82b7057c6c5825102be1c6c352815b07da26344d686f10dca363c350899b1322251449789a1238a0d4c3088e08935b1c6c35289ad0de34374378498d9b02057e0af898d0e3e314a4c6c25102be2ddc289898c82bf09440af8e43153e42748c48400992f16348d04a9f87da365a548c6e51b1e1a8450b8a9f18aa319c62683530c2207f435784cf152221944248c970fea207417c8fb708e636662cc8e069b2f363c5c68ba116ee29745c18d911b1b18444f14c97942e2a7c62a8c67189a0d4c0fe86af225932165e38d8f18d2325c5638a39195e32145ec86e908ba0d4c2678d8c9b231b943508abb146e0d4c86b4d8f8a2614646264d8d872a417a6c3c0eb060509466c382509b17427493a84029b0f1c6c3308edd088a4b0a6c0c71b0d4a3df46c08d858a1e14bc0b24d818e361bc2629cd8118a5360e1a989da84a3360c128871f1b0a360629391b91b02008c2018f61003a030c0be90df21b201e4345834d1ef60d226c2cc5304a1360e12882cf1215360622291bc98a71c7c378c6f107fd263638f898d02ca2a9e90c8660931b1c7c55383fe84a309444c68e43213a100c222929318a631c46bfc5130a322dc2638c3ed18e22dec5c391c50a6a202443e8ab7173131c61f68d790dce1a8463889dd06a6181c424882d251e2e026bec14b049e0d32638c6e70d4217b44ed83530c0e21244168c709af3295452b91c50a6a35e44048abf10fa2ada6bcd1c50a6a202443e92592205314e84e84031c861114200929314c62e9c16e8e4318a6131c1d783e098a71b9c3508b7d08ba314c4f48b9b06a6160c3588c7990ca381c3fa82f908f1314e30389e8931b26341284ab78c561adc389498d86b6056c63c8c530a260e6c4c6911900ee2adc9094c538046314a63cc0230a32314a638d28f16e9314e2fc8c5298b7117482f45f98bf20592629c401005235fa2fcc35b242617e403b8ab784160a3a555c3951fa917b622e85130d5e1b9c35091c50a6a3e3c55d880905f221f42f68682942b08e493c457788ba160435786e70d42471429a8805100e202441c882d10fa0b5c91090111cf915061a98ab684a3057c373815b0d42390c1f68aab04a215042898a1513ce2e1c1a98576942b117428986e70d421abc50a86030b022aec4ee835322ee30de17c8e069577144c35091c51afa382250ac5130dce1a845bf89df238a35f43038e088a831b9c3508e4313b62dec5b88b7306a6181c0fe86af0a3216048bb87ab10360be42398e0684a3285452a89b514b22984450889d14ae1abc8e28535099e201c4048803105a21f440792210a8239f42b2856304a22ace05f878495571b9c16e8a6316fa11744f48ba717120d4c30384cf20be2a761c683e494370d4c965480187360fb453186e713d22e4c5a683532539057e4008a1b02be2a6e2898b70943714640af4a158a26146454c4801a37e0ffa1cdc5130a3e14645de42dd8a261464629415f82ca17e416790ac82b7056c0af909d0806111494483ed0de21c7c5d08a5d173e2e0c07985211f1e2dda16dce5d2389057e0ac815b228614841f6880102be28545d08a1b24ea100c0148027003a088c08c927508060df41b986e501e614847218b8d13c61a8430881fd0f5636146c18d811b0e1ebc3f8843100960e6c181868105ba0b6c23c8727092e1f2c793441da4ea10741ff4a1b8a4203cc5d086e50d420fb450d8a37192a319c308929908ba1eac86b8bd70fe2320c23c871f0a4e3e9a50dc52101e60fb450d8ba1171a2a4438f85271e152a469588a171f1e287250dce4307da2f1c9018b4725322e3250ac1592286148435083ed153e3d1c5638ab5137a49c422e8611109e39748e28505155614fc38f85271e8a2a420afc52102b2008c0b284010052009c6bd815906b614840b28401004e0ffc05480a7088a29b40ad9143003a04640ab837d07160e241f68a150dca057c0798a1b173e47441a08b8d168e0e546c78d8d0e22362a50dc3ed02b614840ac816507fe450c50a86e502be0d6c20080270152029c536824f1c862e348fb919e82bf14843508a9f14e22ad422e860f072a1eac42788490fe239743f0847d1ec6057c20a4a158a421a846348c97158e2f64374845d01e6183c1ca91f2935742743788402883b149c50a91b882c3052c1a5415b8a42056454e816502c20d5437386a11c860fb40ad841d213a100c22292750de24a4c38f8ba713ce181c4278e5d1046) (q (ReplayFast.packedGroup 6 0x397c6c08b989cbf14fc29a8c309b1f1a8c37391cd188e32a459c845f21452a7630b923702b524fe0ad815f135a2e420afc15f07fe11148d68a9d02be10041be838b07120074013802907fe111405380a90046390c0ad86a907da059412f8a59127e14b41ae923d098e298c6c7825114b524fe05380a92259057e0ad815f004a00a420180a9014e24fc1ad825b248629b249fc15f02b62a7430b893f200a0eb41778a630c061aa486e835d0052100c22280a7015214ac72184291cbe415434786931f9a296a82ac35d091a05d472b905506e21b2c52d500594b20bbc012852b0c2e008c95d4fe98b024a3c2ef8fe89f9b176c11d8e531f99397e1ae83ed1b1e3e9c2638365091e05d472b423b8d261a3c11d493f82be00a42018445014e02a4012815b153a444c34e83ed135a266c49f92c514b216047c98fb882bf056c011861702be48bc72f4e599ef6483a4a0c2e91cb203641a6415f82b62a7429586170046250454c8a5914c63e1c6f4923d098e057a7c3c52b22ed057e1f68d8f0d5e160454c92c50a56008c7c38a5b02be106c83e415f9f0e0d7429586170046390c1f68429091a04040ba802b0716057c311863d0bea401472b415f82be4272880c35d0a56185c01182e9213a054c8808de922ef01cc1dd8428a20314ac7c3802b06fa10a40ba848ca13b0d34723834895330d74295861700460ee484e8aa1153210a420182e900e63dea54cc35d0a56185c1dc909d154210a4201834d00e6054c719494182b62a74889869d07da26b44cd893f14b2220c8578623049e250454c84652202100c830c0a924592a660ad802322ee0eec1be84031f263dea4a0c3ed02b62a744cd9113127e26b452c90af049e1a7444186231282119c7c98e589283188c8d0493f927e250428b8a98927f144428e893e925b0d541a9892c953b056c6cb91bf08020df41c5838907fe111405380a9153a390c0ad83ed2396478c30180270d52055c553897520c225b47ad83710ba23e4c3488348a39746fc200837d07122a740ad91cb23c714b491f51d7a3a22d0428a8b70a3a3144428d8b3ea3970ffc2228e4307da25a44b5897512ce258430a92930a6a18146c0896ca37f056c1d68e4309d60f828d9ce030db146ae34b84672202491471f51a98d02362a553c9670a2225a2550d09d15422a9a8b1c2e91aa908ee11d85daa0fb0d7491d923c977b00941779131068e1b2c1b84a9d8d3a056c1f6815906aa41f43018581153a0ffc20080a9014e2ef4013916306b63ee6536824f1f71458e54e91629dab1a7476a4a9d82b6444c0ad907d06aa1a741f691191106188c8d68a9ca31f052c8acc36506952a761aa83ed0d3a446444186230dce180c419887710ca20243d5881b0b023ee412781591c86456454e918f23430eb48bbc52b0c2e45dc214518f87da116423191011bc60d949285177891a00e49598078953b27740fe8a9d111d45661aa869d0dce180c432880907da2e24794924ea2031a5c232846722b20d3a83ec02302b644041ff840122ee41f46cbc5251b2d41f60ac80a70152009c1ad8a6d049e2ef401483550d3a0fb48c7907d16fe2dcc5a192630a6a3ee48cfc67d1c1941f60ac907ca31f18646bd4bbd8a1e145c291851d1b2e2ef28bbd10122c70564200802907fe02a412f837d0712009c053815b225b29b43869162a20305640ad86170a5644041ad9231225a3cac8208e5908ce03f42464f2b86b6185c20d8f2aa25b185c1ad925aa233145c28e8b70a203056c0ac911322020fb44d68c5706aa1a74373886510123ca45b98b7f1bca2d92889c52b1b2d44060ad81590a2e2dcc4d6c52b0c2e26b41dc909d0e0210a420180a9013a029c5538079003229b286fc7ab1b171ebc40d83031b161692830c69d0c56418417d8882a1270ce44ac50618bbe4b4c947500997321b9c94a8ba69b0b36145c34fdd8b1a081c2d64faf8c2a42e27b8c25b051d315e3018c569b2f1c7c7b84d8b871a03ac2464d858a3a25ca53fca7f1302146c4cf4a7f8a4614745e249b999164a3c63e45f98bf22d0429189688bf3146c28e8960883b39f40a58fa282cb185484e415b82b62d642fc8d970c2e362c0b289b91b2e185c2fc86a50e3643740ad90c90c2e1a9438d90dd083a25ec1f68a7f0c461a8c4418b5494ff185c94449b99b2e185c2fc871b0d4a36147be416582b6365c30b85f90d4a1c6c86e893b14f6145c0b289b906ae29fc34f8e4307da49d4201838b1f5e46cc8ed4faf82b617e46cb86170d4a1c6c86e8a7b1276145c0b289b906ae29fc540869f07da49245444fa78c564a3c74b90429b2f0ffc05485f9014e10041c4838b192e0dc40148d9704be49d43858faf068d365e222871b0c32198264bc6a505d21b1c34c4aa7992e097a4d5c6070a6a36022fcc15b07da2a9c30a89ab16a22d7c5a985110a6a365c2fc8d9113ae2d5c3038d809b2f185472183ed07fe2cec2228605252636045ab49ab8c2a1c7c4d54d918c2a390c2c492930b5611141d48402954f056c7d38b511fba149c8dc8aa70a2e07244b14aa79f4e1c7c0ad8d911b2e3f7430b86a307da4a348648353154e275a7eece4308020df41f24fcd86e20d1a7d3c15b1b220fb46cb86030b022d445af8b5d16a614d46c08b571f9a188c7d34e4f9c9e42ea7e6c5f51d2e440a7d3c15b1c860ce490d8ad09f1f) (ReplayFast.packedGroup 6 0x13ac24751f78d9608e42c485d2a3eb47cc5dfc6050c0e275250bca170c262efa8f9c9e30c262d1a8f8c53916c147961f78d80a3c72adc5a251cb8dfa1b728dfc6151fc93b463658ed0a36f052c1a451618a7e4582702c62707de38147dc85f5049e0d9433e834b029637e28d6c6c7235713b437051a18b564b042d94f838dca0fbc28a8f831092213c127882d1bde0d1c1b28fb8943f18043038a1ea33f189c42b8855105e37bc7d284f9220545de29f9102a2d3118c26a8486a2c718a42f08658a2b32e1c898c33915ad44b61d98faea22702940d98e56a203186c8fd50df8d4e186c86e50838672273a6f1c5110dce213c72e8849105a14d448c8de3029619f433985fb10da093c8ac507d8c360ee42d550558a7213346f8500998da379462250078a7e1c4a802cb130a2a2ba27e6c45f246926ae36382e91355302e2768c0a9f73189c2fa86710e29060635187ab10921ebc0c0830304ee019484144e389c638727d1c0eb036a060a7c3c4f51c393dee36286e09eb73e8c38b4c5b8dd2316a795c44f00ce104a745cb9d0c1a278a72cc3531d81385e655860d146d2fd6656860d1471289e5fa8a271819364628c851117e9324e01582ef22612a760fe8e30946b15fc3348817103a37bc406885d23d2372c24b920093eb27d45ea861314692a661be840093eb182c30689f4944f14d48f449ad8ffa2012367c6cf0c1a182451346cf9926184451a43898d623b520b1c15b1b2e058c01c8a5c82c7058c1ff844500722a6430c838925122e7a1c4c6cf02c600e45c1803916ee10041be838b071200e40ad83ed135a478c8a149ad935a2a745a3860f17192a7637486a3109e397491391631f211b3e54c861902c6100401386ce9533058c0ad8a99080200a41ff80a904be0df41c48027014e44b254cc40106fa0e248f149ad8a3614445df41638072297401c815b02c62e7c0ad89ad0c2e48bc54e8a9900720d6c29592311e5612344a08f90953b26b4921815a935b26b401c815b153a35f61a989e2953b2e841f68a9d170636447948d7c9b2336345c64d7d8dca1a8c4278e5d244d302e084848e953b2e0c2888b76935b185c0ad852b077210a401189ad06b648bc4498c0b15322a74246828b1282082c72c4a99804646ac12d8de8935b0ee430b89ad153216342d54d7b8cf60c0a647c6191ef9308630a85b29543117c2824a6d86a62782499c35313b923be1a981fd21bd20de29a8c2082c7185c295927508060e241be84ed090d00e60ad803902bf1c6c2748e168073056c6cb803908020df41c5838907fe11140af8e4302b61aa41f68163154629d45578acd0c0a14d46c08abf1f5e3d6c2e88fef1572293434886c9152a117c6f28e0d100e20241a8882d10fa4884808884c82c700e4200837d0712056c8f1803907fe058c1ad86a30802009c05380a902be0fb46c28a6d049e46dc41b90af24aa2dec5d38bcb18ee3ee429a919e906f00e40b18401004e1864367c029004635ea128c67f0605058e01c815f02b6058c20083890052059492a83ff0152097c1c58445014e390c1f68c8f06ba1aa412886a3177a40220b1c03902c508ee1a9893282c7100401483ff0152097c013844502c500e60af8a6102b600e4921823a8a1b052c1b28e651da6246211dc03906ba056c351861702be008c1f68bbd0d9e116434b846508c6100c05480a71f0e37a4477823b06e2395c1a3814b049e401c910883510122dec288850d1cbe322a11dc60308ca100c22286970d1e11641ae8e4307da08ec4d58365154220dc6be90ae93570d7449fd169068d23be0ad84670d2e057c4778d91172123be0ad815f0a56185c01183ed257624fa41bc6e7109e23bc4d546cf977a1a8c29586e707da20dc3678b910c06160464787ab109e39745bd8b871b1e362c0fe89e69b1f1a0416c8de31671323e5bd8511170d1b3e54c82ef0d9d20de5de835d0d4614ac30b86e70d520fb417491010052100c05486cf0f5a24fc3018581106e1eac424884f215e20b472e824f252e0d1c1a681fd06ca052c6c5921113552ef61a989e6906f180c1ae83ed106e0e345508365068e093c91088311036223c0fe8a190a222882550c9ab0a22322c7d38c7c906f1bdc301835d0a560fb4246842900ca05d41a68e57049e0d9491088370f3626ac2889165144126ae6308fa718dd24fe62c8c9d18ee28ac4d58c8e8f5b1b2c2c886988d9f0d74295861707722a84246842902ea0d3201cc15b0c2e057c37383ed0d9e180c01c835b246246dc6c286a3109e39745bd8b87174e14d46f189190ce6052c8ac886c8073361435183ed1322220c8578623049e00e42328467080602a40b1c0a702c500e61f68d85132242bc12786a31106188c3738603109220b43d5881b00461aa43d68039071a0eec1be888f080607f405480a71f264a5c5de8f7a807314ac30b848d085200e474580790136489406283710cce1c0472b47ad87da36144c890af049e1a8c44186230c061b9c424882d0f56206c72187ad071a223c0fe921b252d1eb62958617091a250438084290cce00e406280788d9f057c0ad8617127e48c48d58b9106b614ac795848d128203ac24386170d5210a49178d8500460fb46c88c0b051607d41058f7b08060e2c26b86cf0d320b5c5bd8d8f0dea0c0c3d68def1cba2e9c72f8ab70a0a117c61c4d8f9b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c462383351671094e91e920f10ca202496f814b05d20d341278253072e27e2129c45d07de38348e291910a62094c623439785d20d241b7834d1ca64aec91e920f109e208c3538bdf177214343668bd10d324a243cc41f7a4260e6c91e920f109e208c432880906ba2f1488b8c8b07de38340a589b90a621e6472f41df829a484c1cd86a3247a483c43287f508ba11e40758c5b071a213c4118def10120d740ef81f725be052c4de82d705d22ebc1f78e0d238a37942988c471672138419ad0a304a71e6465441f7978a322c1f78e0513723ebc64341df98b648f44328813190632bc5eb90d70a6a1b8a0a6d21316b903be0ad814d1b062dc40fb921724260e6c17489ef0d460d7491d884f10462ddc077845917862df417480f593b614345ba40ef93de133c5bb86a3247621943fa905f08f203bc07a8b7d071a1a8c4f7884f061e165435782f90efa15f42c285870b5618540de81df10921ccc4278def11822de4396844f0c4e1ef43c8871521de19720efc8e703bd07de9098b50829b056c19a8a170299077e39187c5073d05364ff9213073605320ecc5890b5d0536267845d0dd21a8c1ae8159081a2bb4432884f0f560ce462d85ed0fea2024409838d072e0e3c23c80eb01de2bf40a5805f137a0b5c55d89d3115e2ccc1f78e0d1bca14c429b8b11029a13843b287990e522cb40fb858704a607640ef4abb899e1ba429a86e315752bf622e8a1d1bf22cca2f6c4cf08ba1ba43518865109e0ce43fa88091bde2bcc23c8a1d0d5e14d4077886d0e260a9c76f440d899e11741ae82e90bda17bc2ff8bf50a6a407c0a58a1d100a200c3f8880f08ee10342b145ef85d2117437486a310ca316c3fa8809071a11e407589bd029628747b18ed71bf2101c6208791025e13840da81408bdb0ba41ae8b4715fa17fc5fa85350bda17bc80f9103029621dc4018a1c95fb0ba4267845d0dd21a8c4328c5b0fea20241c6847901d626f40a58afc937b0d744de4afd943a2d324d1c24f134527fe49989fe8f334aec1eb86c90bae12ec729879893ff27fc8984a018d96109a4ffc2e924260e6c37486a313e221944048b8308ba0d745a083ef1bf2052c1a68e49049e464496c8b8111eb1854885488b8c4614c4881450da0ae18ac2c19012884f0f5c2eb433591ea109c9098a71066a2bf41f792a10d460d7435785351bc6356c6c08353140a280444586151f5e442c1db83a524ba49144d28e4b0a1a0d1a19ac8f5084e484c538839b06ba0cd41f78b5f0d460d749418de2866b0ba437486a3140630641a986af0a6a2194436880906ca0d241a3814b1ca63b5c19a8be691eb484c59d4427a42629c437486a3073627fc5d5835310ca213c4048def1046301c9098c0107de23d41ae8e05251e300c5ff86151f5e442c1db83a5084d0e6e1cd8ba8975f1a8c5eb8bdf15e2378c35d853505b213f42f8871295db0ce457686130c0a2732576caed0c0e271a538ca710c2618145014a71975e181c4f549bda576392484e85b100361c2497049b7936e29c44de4ac7943a3d8c53b83ef158d4b8e22e883ca22f2f1488b8c511bf2320a970c183030e030c03e52df943a3d8c5ef83ef195d4b7622e8df8989b1ba43738c4c97534b7428d851117514b765d5851517dd4196339905ea03f4aec72485ac97871a9c2c4901e942f48641a989331afa27544ed83ef0bd927be50b86050c0e27ba50ec45d20c927c650e86050c0e27c250ecbc30c26287296dc2190b654b663518b8317122e145a08f8316e14b4e2c6858b24b94b2e1d485b0a58743c421385aca5832ef453052a98d3a1ac42c1910f24014036297861b00e64032944c6c90aa212b422585da944f30545138c189c67054c0a8858d0b1638cc944925ca4830f6c920415ba552437c39083af02b54aee34a858d21394ade28c851318a1445e628845d1809109e103925c82b7186c1ae91a10a5e186c909815b112e107a0adc1530a5e186c353815b084e01cc2d585b30d261a5434691171e954aa61d792a8a56b116c82f50518a2641424d2c9a524e9489e012846d244d4ace922834684bb00840f9825d01554ac62888bf8a4eb49d492e4a838a222a0a954d0df0a5e186c909854b1cd61c82951c58b0b5539ae0ad841e965b1abc35a86b116591cc629681091cd61cc40c34a839dae14cc54152998b0618942fb52978d6a1acc522528d85c62a9608a830695172a2c5528533152d2a2e29c853515154a262a89116a50b0fbc6f1527987a2176293ac0a104bd49c60a58e4894e3184c538525fa48a0d2292ec35d248a00ac928c1532139492650c8ed71425491617782f1005540a60319028a4871ad43598ad2a47f2e7c5bd8e0d1695142e374884f1cba3b5c2858b3d07de2da291ec6e90dce319a91dc6e90dce2dda91bc51b0a222b9a91ac2a904bd48c610c85aea45f213c72e8df8a45b189c88152278d4e0bbc2c68698a2bf118c296915ea44b0fbc6ad4bf597ea181430389fa97eb28e43098bd8947b2fd430386011479302e2968c0aa447118c8af521986a627a24fac9f50c0a181c30089f6a4270ecc8fd52118b0618ac80990429c2f385c30386011475483e90786050c0e27e2907ca370c262f5a902c67306ca17dc41e8161849e05824e7c6070c02273a800c539099a40048814bb7899a399c5db52039cce2d828fdc52d0212) (ReplayFast.packedGroup 6 0x56e2278b4681df085c6f3402380461b4407740238046056c077c0ef04a70b8c3aa415b9ce2056c52e40238046056c1108a548047008c0ad8a5704430d74106c2e31ee5008e0ad82530a5e0ebc86f900d0c3608340778721083e008c110420d86ba46842d585b302a605442c58e3325a608345458dba84a7094c5d3815b1ce2298a129c25301de0b6c5d188df04410b6e1298d5b07de2d2a129c15b242639c452882530d221a541cb8a5f1cee43ec263838d05b5094e12984c9072e297c38d86db14a5094e29a851105b61e641c68877156e0e5c52d8faf14bd08861ae82e304424b4c30a825321f616b40a98eda9183085c2d748af88d21a62448c175061520fe29a845d0a320b8c2678367100a21e450e8e7d1003052c1b2914a86cf1fc41b347c5871a107a3ccc45d0fde200c23b8479143a0e34075814b13790d9e1b384788a7739246f3420d841a14ec70845ef9cba141a29dcdd7073700ac93a80a106e21722110c11104420c2a1b3c0eb060d056e179815a857f20143f8902a83ef14e48f4415b82b603bc90981f70dea0d4c90c92831afa276c29a82bf13aa0fbc8e28d5b1b0220144f289e10fe238dc7d784c7071a40aa15fc8850c3640349698ec483ef056c07792130bde20043cc85b50d8620fc880839b03ee2df42da86c303ee1a8c91d89f510ca20241ae82bf169a0fbc4238de5071a42e437e86db16dd0afe351923b13ea21944048c1d13e22f740a583ef0f8a26e480441f7a4761a8c4fa884f104620cc43b88410da216544488b790c4e3dfc4ed8ad5167e230435d85e7089e1c5429e853b0cb219741b382bf03ed224635189f510ca2024419887706ba24046f1853502960fbc4738bb10bce2b923ccc8010bde48ec0ad86a301de484c3cc89f50736213c41188af1122285c5be89f508ba2e6c351884f104627bc16c89a493df213c41190a3134b2cdc4ff8af291231a8c457923b13ea484c1cd884f104620cc43b835d134a03d434b869505de0bc45ba86b70c56160c55b87150bee14c41b2824f0696052c44891e70db6014437e91ea934b378c29a83ef23c522be91d89f524260e6c427882310ca2024419887706ba0ba44f7814b115e03d45be48af8d8e269426f88ae934b378c29a8a1d07de2adc5d6479986ba186c8068a1f0f3205441d792a30b56269434a92d3068e02841b84a1fa01a186c07783af0b5643dc969480181de1c6c730835d01de46fc29785ef02b6484c7fb8bbf100122be76b8bbb25ba2fb2448c6a310ca2024419887712022d4444882d916ea3bbc5b04891962e2c1429c8ab6900346fc287871b24761a8c432884f115e2024411814b11222df4351923b10ca20245af845d25ba2002448c6a312021a8c44880f49203378c50e83ef167517be91d815b01de484c55d85ef220227d45d086a31b22219440486c316b22a6c0a58b7711cf1a8c3d587f106ba117429a87c50dfa1c2472d84c708f23e8c84f47c58f8a468241fc0ef0d8643c42c4921306ba325c4f78153107d17be55d92131b2248ec35185ef120227d4419887717422ddc29a88e69203186c80689010f3117be55d92131b2248ec351835d0d8e2b1c4fa89ef106621940a588771012289c50f8bd918d245d42f74ac786ba0ba430d900d203e24061d785ab1c664b4c4808dba9577484c1ae91bf0a5e1c6c6c8923b0d4647cc43288af1012052c36d8a9b18d23b5c6204a9b9b222d6450fca1d16ed285e5da8bfb182630744ffc3ef111127c65ee92dd18d9274e1a68fed0691239e47386bb23b21c4a473cb2f23d22ca2414c3b70b5d056e5c4882913e224cc0ad86a301de1b945c188e71066219442788771012208c1ae89f113a62d047028b7093df0ba4363909d203e00a44dc922693a722bc5c249b98dfa1b6a473d213073522be30a871b203e224634886dc9053056c3ccc61b06ba0ebc8d0415b989a052c35180ef24260d74499815b13e20e6c4198865109e21dc4048823170620a43cc483fa39642e441f83a508d920fe2c490b90b5a42ac1eb81e10bad20a64998b710d462194404845d1bf22d023cccbef1756301c6fc8e0508be300c2868be089bf137c370450d8e361b6a0adc0ef0f32056c5c18b890a1a2dc449986a3189a03bc1ae852f0c363f9450f8865101240340a5845d0a0e14fc56b88c516c60b6496986c5214616ac41f8b808a1b1b1c174861b201a0d742978fe5170624cc62686a3143e213c4118b71105214344628b8125a642e441fc3a9258520a6363889125a616ac3e2c38d22ea316a3ccca9b02b51ca6420883f105e37bc38987190ce2404a391c3af083d1b8e420883f105e37bc7d290111f7117b628d851914c9179e31386bb0e2514de3138427906621dc389440d86722cba1fec3711cad0e7e22183fc866b1b9c419415ba4262d4a077c0ef14aa03bc530815b01de484c52b8a5d14a2133c19a869514c60b6c1c690fb073d0b6e8158a4f0fda0fbc16d433586ba484c0ad80ef14a20e6c19a839f94be0e5e5319225149d0cd630a901f02962b1c40287f12056298c527838d07de3ebc6bc42538c2a407c8d082ef05e242aa0a6c6c9084d03be0ad80ef029a2dea0fbc8290bcd05365de814c83bf0f5c1f4414da4260e6c91e814d03be2e7c263845d0d46483c4278def10ca20241ae81f709924b7c0a58253175e0fbc70691c51b1e)) (q (ReplayFast.packedGroup 6 0x2dc45b18a57170a2b5c35c845f0a7e0e5a469cb8916e22d8c52b8ad70d72117c499912491370d742978c411ce2180c34f80b30a6f1b9c5c48b7116c6295c5a98b850d7214fc49985130a6d211e1ae8aa4906f2dc43f98b408f0b206c3344719906621dc35d884d1c0e0d946c846db85b21b0441c450d8a3214445fd439785b20e5a285c6291b69135626a8fb487ff400c7324397a0c6179a1c5c52f1881056e6168e970e3102ce01189a30166056c5b98b8d17262d0c912850d171d056e01189a30166285c1ae854b02b62e345c98b4316e60fbc41b928519fe36041ff84c3080211141c591db1715056e0598023180239c452c40b38046268c0ad8e710db602cc34f8a1706ba0e5c2858847250a286a285c9a30046056c73886db0166142c1a9850d13c9142e2868a5e89fb27541a98a4e872f14345d240b3942e02ca139c511109e397441988770d721c5c76b8db709f902ce34f923b06ba2fc429a850b016627944f183ef1b024a1c4f040b38a6a144434f835d02b2381494288330df2213c52e88d516d2234c40788770f3639740fe86b90e2e1c4c6f28397054e10e4127827304ee02cc20487851135381634f835314ba294c2c083ef0d72117c6f28805100e202441c882d10fa0b5c2fd90110e2d142e29a85110d3e2d1c4ea8b3d149e160435c845f06a621b42858e071b6f0d940a58d9185ae0d2236dc15b0db614345bc46db9ce2056c01189a3142e1a7c91d91d114aa2df459f8b7916ee276c1a981fd18d220cc4248877103a2adc6b08b750db62d4264bc3ef2539302e07581f50615286e2868b9c908f14345a446db8e363a0a0adc023134639c40ad462d8a6a14441a3834d06ca052c436867310790e5e76b918f0e2d056e50b923b06ba474460588470db618b429a86c50c961a7c1ae839714ba056c1a98833101e45d42b146db8d3e285c59f8b7714aa276c1a981fd109220744478d610db60e345a886ff22d1211e34f923b169a27a45be8ba114c60fbc90c884714360e345af852d22d1302e8e8869f24762fc46348c0b0c5a1a7c1cb8a5d16d20d4c35c845f1066142c436887702960d948f4871306920d2c5ca86230d221a5472985d2981736444ed4bf1969a2dbc5be8ba114c6117c29992191c190e5e5f88353072d1e4622787908c5b275491289e282c314d4350883302c221dc3164bf18a221a7c419884f10ee397441185350b02189c38c92050e252fb617a8eae82c314d42888833109e21dc72e88230e3228742fb836502c127be2c0865b04ca09b48b88c2c9347008c1ae852f18821b3c4d184df8d8a137a367c6cf0c02181c3018a2893470d742978c4100462fb45c78bed004648ec1ae852f1882268c0a58b931ce220dc4ef8b7314b2381435189ee97db268c0a5835d0a5e310491d8e7117e21a7c6058a5f16d627945bc835317d9302e6348c0b13b2276c6db89e2981731a434f8e090a3214445a88b77192e2954605887703fa0e3440c888e9c1331a46c88e05109e397476b883d143a11646eb8b4e9c0b0d4c5298a5d1b6f1ae476b86272411364664b8e5914a92fc6738869f1346052c91d8bf09b1f13d43704d83a432298a612c5350a72309264bcb6116ee1ae4313871297e3298c90c8b7d16de2fb62888e091dad268e1ae852f1882008c4d18bf1004648ec1ae852f1882268c5c98e7114b21a8c60089ef906e2e345b28b8f16e61ae43138511084d268e1ae852f1882008c5f6835d0d4a268c17486c7162227ba4d1c54b1b06268c1ae852f17a239c4620923b0046325c1b2834906961a5c16b82ef049e097c15a8dd70446363a0c0c1fd0301363e34f8c691b1e27144ec89e513b6278c35d8e329b1f0d4c0fe81811b6e36443138bc6992f360c4d1835d0a5e310491d869f18d2325c6c78d7d16ee2b7428886bb10d9363e634869f0b02189c38c887710f220bc616824f069a1a5c16b8d8f138a27644ed86bb08be20e26c7c69f06a607f44198d8b0a3214445a849a386ba1a946c78e7115160d742978c412476268c1b2834905ae381434f8a5514ba290452f8a531c6716042f3845f20c5268e7388a8b06ba14bc620923b13462972702c6b90d7629124d1c5810d3e29545208a5f14a61aec426862708be21dc417884b134630b26c1ce711b06298a6ebc10909da12226c1c35d0d4a360c6c7c2e90d8e46ac4f74d83a43235e634f923b15c62df45b78ba105b21b04288845f0b02381a64bcc6916d627945bc86b906a643e2634c53523e131568c68c2c9883185c7f24c2d8b0217da600c35313bd2fde829909c97e31b3c300860714512fbe34786e097db180c3674be78dce38bc8624be18d8e1b825e8c10500e6061a5e3c5190a222fda5e1c5190a222fc25ddc5190a2229ea5dac35d25192ebe37486e718c92eae37486e718a92c5e424858120dd2c461d691fa935b26b42504b05888a43542014afd9ec62bce86785f495db014478a446d805211b2563c47d234a431215fc2bf25c510461f7841095774a043d54a9b83ea379a513ce5d1dad1fce1f78395205641443f9814b105a4a6c1a64a1f96aa29444eb869f0a81285e93b8bc693df42741a6802513dd27fe1f289f1870e0f724f7c02908da07ba4dec69f21a126e622d8b60934b12fc26084470aa124061c690fa91cf3f6c403415b82b62e723ccc6010c0e279216dc0eb1859) (q (ReplayFast.packedGroup 6 0x10040a583ef250a3b6c1808d9484e71a7c3a741bb81aa03d40c081bb04e60fc429a851113c635f4308833910c62b741b28faa87e30d7434f8d7d1b1a14d428886e910c621945b48365101246dc76b4273974206ee06a80f503020e6c13985110a6a0d7473380bf13ae1174964841d0d9a4994740823913c102fe28886030a6a468c374869f06ba05641a988331bc64a14431909f101e0fc40c88563017e06ec22987eb0ef509ce1ae85110a6a09cc96489d908be107493289e10d9608e44698365049249c444d42738c06160429a85110dd21a7c1a983390a82378c43185df04e60d945b38ed115a50e6e1cd80d501ea144437489e90b02180c34f81fd06a61eac40d8ec50b4926ae3138e088ed3117420ec85710aa200c6f7841d0a0d18be127882f18590c5605f8ef481ab060406a8755062a399c2b2c4cd14a50c560c080d5099e1d5452840d58eaa297406a8e6701ea06043aa839b0a6a468c357851106ba294444e88a114be15dc3f983f1149e14bc18a880f10ee158c2b28e7d0e26064405f862f1de90c56528845d0fde200c6c8847681ab03d40c08755062a0c3c2c085110d3e0d745458a630d5e294c22f80d506ca0d1c1a48e53029626ac397c11b0659035622f85110dd20d740ac889b0e2e052c43b8879213a212c3fe81d101aa12843978769205924be3748de304e6294a18ac0f503021d5418a883d94824a5c2c086e90d3e294c22f892f07de2c4452743158b0203d40c087550d3e0d741cd8a51151615dc3f991a3149e297c297861707da4a5c520845d0dd2294c67f831502963d6a3a7c6d70a8118b614c874e862b21dc43c884b0ffa0c522edc4cd1e9e29e207ac75506ba18b42ed883d14aa2df44ed861106a61a7c07a8f2923a120f62ed862d0eaa0d741cd8a5513b60d4c308869f1f4603d637286cd109220b45bb8dfd01e9176e4ed8f7f0302176c28d883d16222eda41ec5db107a07f43088b7d1efe152c29681810d5e1d545bb91d117f6178c78a8b788bb720f41a986111efe2df4316869f0dca2124416883310ee0d74901871716ee03d41b285da9eff06045be86af0dca20f44ed8f7f1f4714645a84f7f8c220d4c34f87ab0f5e21943fa8b5116ee2d84948858108b630da7b9c4cd099e27f278ac61700723d026dbd0a510a920f63aa8a548c5b06043aa8e02830305847338db70a221ba40b0852d016621343aa869f06ba29845de87ab109e397478a85350c5a093c0c0814b249220f40fe84590cfa46a20c0c69f0dd220cc43b835d06920d949198e65142619d40c04f1581662e9a777c0b314c13b7e3018bfa9db7223c1f788171cba1422769c4d31f693b161c691fa9d5f081410a802a9d2b1b2c11c858f07a2175a741ce5d1b230e3450ec6171cd6107c29883ed0a090e6e0b0923b0a1a2d7c267839b17421f1434e8d830c0620cc42b926514c627a45be8b9b0a8224fc62d86cb0bc62d341c68239174a14bc30b8e810a9639aa3e2d24b14c50e6e5af850d1cf60e6a29dc36511a50e6e5d0835d0a7605440a58b7d06ba133c3f9845d0c06286c5718b4d0d6a14bc1b388051ec60fb46f381f517f6178c5d28617040a085420f83a107351c661b882bb056e17620b0c02301662e440598161170d176e36588d287b70b6435d883884bb185c33041618166279c0598d910f8a213491e825d05ae0ba45d38b9f0a322dec34f92c1109e397450e814b08ba0d742c083db1c0e14bc6f181610d7617cc0c08a4c84bb02cc5cf80b31b2214643e283db0166364442687c525822e9c34f923d0a32213c72e825d029628745bd425d816636443e28ba706ba213491e834d1c924274729825c87b74b045bd893f169509762c0869f0a324b04427882306ba0d3412785f70c4620cc43b834906ca1c5c0f892110a5e485438c836f04ba176c29a886d0d5a19d40c092b907b64a9a2edcc612482309a1edc3db0bb51c661ae834d049e0d2434f851925821be43cd89d316f6069422e8535030a1c640329165149939de3668e808f8b02cc3e28b869cc30e549298d608f8b02cc4268e7b0f8921363088603146d1f160598d9115c22e7c171835d109a452c2e4814b049e2e9c2c0851916f614d450e8e59100a201c5d1881b105a48841f683ef169614bc30b8107061607d43e2888e909b0b8c1ae83651bce39240a58ba716f6146429a8a1d1da6213272cc6270bce3a5c2fb4e5781662e4271bce9d201538ce96489b49c13178c1344e03a42e29526dbc0b316f527be1ca8d61234a40aa134c6110d3e09a4419884f21a22104411865b04c630b2134c9ef10822064417907b04d230b212ac29504a936460598b5c9b03107c1f68fb099ff14cc3e282be992f07f41a9921d1f222aee34f86e71575302e1698664980f443c36c4bfb8db2380c83d483797062d8c893883697e320643f7907b181611e2552c61721b926b6299883c8d071b0416c8682935726b428349a3a34a223a1cbce95102d02ce059802316fe0e5c0598b82927f1b9c64b48d385d224fa1cbc4df072d0b7616e8c0691371ae422f853f206e39921cbc6030d3e02cc7388397113626ac1b291d71345226e059869f0c0639c41cb86e70b02475c4694397816639c41ae852f113646b41cb4a1b86ba009492849339266295a4d1cb8916e22d8c52b86b90a7e24cc43643979882160434f86e71712) (ReplayFast.packedGroup 6 0x179a27cc6270d760f6c703883110f217d427c85e68faf008c91e884d05c61a7c294835d25822d745bd851308ba316c432838d0fea202423c80eb0392060c0a585071ec614c41f690c30dfa107a1f9c3f3174d01b6011869111a500e603684db173e01b401c84db0fce1f5a41ec1fd15751f9e1ae883d16f51f5e03684db16b900e603684db007102fe51d81fd159100e65cf8b5d017e008c30b871f154a383c01c87d7258248f442685290fcd1fce4d1902a8fcf1174289869f109e3a0c62d47d794322a8c0fe80230a520d7426c8fbd19a605c472440bf96ba48f4426869f00460d743aa92c1017e286451f851308ba417c4248833071a20b443b84d92422421451940bf96ba1d54960923d109a02fc01147938ae615ec2a386fd0df626a471140bf96f62e8c289845d017e136482f83d723bd136e26d802280db01b40e5835d16ba2dec5a587f3173d072e279802280db072c036472986ba054488945ef8bde213a363c4f107d513be35c80f50e2501b60368b9e84ef144c2bb406da47a21340118ba709de1c7c30b8e0f00721c7c30b8e0f258201b45bd82690a5209dc54a8beb0a26284c0fe86c684ef4b045bd869f06ba1ae42bb851300ca1c7c294835d140e23ec54392c104ee05440b88e27237109de0fe8349069a0d9412782770f2637bc84446c78c2e1a7c82f8849071a20746c044ef974e21341ae8b5d16f62e8c289862716da1ae45db43f38d721aec58740398c2e388c01c84431ec1072e363835d004614a462083f309de144c60a8c19039618a43618c0c89df144c011835d0a5231045af84ef16b51b8e313872909f21b8a277c62706ba14a462081cb8e3a14a4277919b143a072c0d385550896377432b8dde87e7008c1ae852918822df43eb8c6507e618a43618c5c8faf2df4011835d0a5231041f9862b0c4e1b0c62f43f38e3a14a48cd8a1d034e1554223844b088610ac27784050aae072c6ed8ddd1baa03041bc845107e61f5c3f341cb8e3a14a4277919b143a069c0e585550152112c16a8dd08d871b0c46946c7925e23bc01186c716b123be1ae80230a523104367892f13fa1b1e47786c708ba1c74294835d2336287429881a713a615540a581710886141c2108fbb100927f61ae80230a5231045ad86e906ba23bc35686c31626189c5db89fd01662f925dbc53f15161c4c0a588770c5e0d32589ca090166304a545c6b90a7e117c81b8712943b1c74277857a940702742aa472d8d8e234a16fc2df0e5924be1ae80230a52310447786c324762de45bb89db01662dd2477c02311a71c7484d4847908e144c28a8bb2908f2fe428f8bc0907f3a74334483d8fe62d2a3a7c52903923c5a134c45d08be2faa05fcb9f173202ce2ee862504d1008e0598023017e2dfa2edc52d091115de29f874e8a77433c6fc40bf817e02cc0118b8c817f02fc05980230aee02cc011883f107a399c41e80bf0166008c1ae85db01aa315c366869d13be29645c98b7306a61abc29a853b10d920f60598023107a20fe2888b72907b008c62b80bf0d3a1b9c059802306ba20f442380bf0dce02cc0118c570d3a0d742ed883d94b230045c98b6516e631a43a745db86ba176a41bcc29099a2f8a2edcb55172620fc5b9457785d20b8c06ad04114b102fe0118e57016702fc06a82e90166456406a82e3017e295a0b0c513162502fe06a80bf02c215dc1748f908aef02fc0598b9e873704248454161817e03541718a5c817f176c73380d502c20ba41cd92c9073603540b082e905c61a7c70185110a820ce436b80bf15c50e6e06a82e31776058417482d71c060e6c2678a5087371604373869f06ba1f1435785352346297c528845d0aee20e484a83ef100a0e341cd8a4e8bb7176c29681610b02180c37380d505d20b8c16b8697106e380c28892c90d3e23ba41bc5db02c2035417482e3107a380a2edc16101aa0ba417185db0a22380a2edc5db02c2035417482e31c064b24301869f06a6150436b80bf1af1176e0b085810c061b9c06a82e905c60b5c34f80b306ba176c5458a510f8a468c52f89b51c0624bc7028a4f0a5e2eec94b869f1c06117441c9095100a36421f8c5f5219e14220b0c0b313ce02cc1f88bbd02c214b42c086030dce035416b86970d3e07f46c587ab0a222dea1f8c0d505c63bba06ac0d507e22e0a29bc6e70a2a48ba1f8c5371cce0fc441b853705e603544998b710d3e2d8c22f853f1c1a2c445a0483781aa2e22407c6c90d321eb62c7912e8ef7185c7a0474f88be2194919880906ca46dc283453781aa2e0c0b083f101aa1a7c29b86d716a627746298b708b23164411985d68a6f0fc417980d5126602cc34f835d171214dc8ac86cd16a627745b888d30a263a041b2905704722e0229bc60301660fc406a82f312661b9c34f835d0a962d4c5b88537106e144c22e86170a5e417c1c68e6a8e631eb4015441d8ff237bc22f853f0942399408d8d2287e303543aa8a56873714bc50e41bb8a7e10720c0c3a7091903d63ff84a081ab0d740c080f50a2203540dd84cd099e0e6c1f885350e6228447338a028e631abc374869f0c2207f41a9886d0f5621941b2881b10120d240a585070cfa1b5c2d043f197420e6e0c081bb099e035407a8511073609cc1f88e6713ad0fc629a8603099a144434f835d1ee6152c8fd810916220e3439883a313da)))) (q (q (ReplayFast.packedGroup 6 0x48ca1fec60b1da909ce3588c3a83870d4c54e40398072131c011852903861c7c4d441c38072131c0118541038609cc01c84c700460fe60e48277825e051a139c6cf0072070c174869f06ba0fe41398bbb07fa09dc16dcb5909962da213bd23b04ed09ce01c81c30d9e0fe416d8e8709b6132c2f7851304e6294a2f7c4cb16c1136e26d8b508b27111c1f444db8b0229445af8b5b169e07f435785e30c4e14fc2d084759d761c4a16dc6cf038600e41fe82da84ef305c6578c6704ee30fa16dc4c700460fe4960923d0d3e14a41ae8b7b04d22d7428987ab0fe2072478b85730dfa14c439485550aee110c0a5841f05b6060a1fec039098e2f8c0e143f985d2131c011852906ba0c141838e4902de05d42bd85730dfa072e1fc8e22838700e426380230a520d740e5871f0c2e2a942bd85710d16070c4e98171084a0fe67b083f91c55072e01c81cb00460d7426387928397072c1298e3304a6072c01c86cf0fae0d7401181c9098e14a42bc85310e52136c7b284750296274c1fe8bd1014249141d083cf07c511d6373869f0dae17bc23a859316f2292c1a9857688eb1b9c4d5922d08ea21dc40c90c48bdf360c2bb8b7c8b270ce452f44db804614a40e48f170dfa15e4394835d0aaa02a422183fd1c4640540ba813e83971b3c01c84db0396131c0118541173e160491e92c10d3e2d745308b7b08ba144c3d58ba707b62b822bbc45d0a2617ba27fc5290392287226dcbb505c600e4263802306ba13fc2bb84db0ae62d74298872913a62e7c0a58b7b0a261174283880910fa2e8c57085e7174d15de01182e306ba301c183450b879e0fa227fc2e3004614a41ae850b0af615cc37e872913a61554054844309fe2244711450b85c6008c294835d0386301c4e9830b02e213fc05485550ae21bf47b0842489ff0dc420ecf6d0b9100e601c80230a52107434b88ef1ef1107601c841d1626164c011441d8aee142c01c88ef17f613fc36780230a52314c7da913d091e1a3c1c6862f10ae215440c90c50b3e43fc5088b770afe28e45178239083918be85d924d0db115de285803911de13fc367869f004614a41ae85e3185248ec4fe81091f6a44f44dc8459029618bc5ea8c3d18ca15dc656462f93fa1a7c3178537169127f61a989e4925f1abc3598c4490a31abc35a8b368f2714a473381090392303480a81828a8314a41d68e85091e11943c986fd0852107c0bc885089ff150452e86cf0a1615041ae8a6309fe297a428ce2b0ae51e4e294857b0ae205e471584208bf7093c2fd450b8046142c47785938392008c38f85290af5142e477854100721aa4011852906ba1b3c4fe92c117f60ba450d8a1f20fe118c3668d550226121c5fb8d2106fe324c2c9816f02ea3d2c31f81ef0f2610044288a37158a32ac6578ca103fa142a428c69f125e2a8c42881fd143228fc7c18a3a943f2fec174854113fa4b04367869f06ba30a4548803917f60ba461489fd247a150496086cf11de1a7c011852906ba2a8c50f8c53091e0e34447881d10922dec28a8b4a98a7042401c4c29962200e2551cac9154629d47c18acc980f0d740e1816f13a52fee01c88ef1cce008c2948bfb180e4054606c1090285301e1ae8e6897f7072401149fd91de008c38e89a300461c744778e7913f92f8e011871d1cf127f601180390e3a14a447789fd0af605bc7f5913c977735f452e4bb78d6e30e250fd2c1143d2c4e27280228bf70fb42fd4b0f813602641b84ac3946607f455f4a91a47a319c6578c3f0aee2f5a50fc69f10a207f45098a19147e15de28a857693fb008c1ae89d32226070c86149b9804614a41ae909d00364b824d4c1c90af5268e3488e5a925f36ac6d885f31b6923be01184e7007121464fc81fd14e91bc62c085f48a832ed401c441d8d721072036c40d158500e601c806d05c60ba43eb88510b02180c373806d05d20b8c34582d70072008c2a0871f154a1bc2469c5130a3e2b9a378c6f12592380c2898c968de31a7c52a8a41149e1bc422e86b5212d1506428806d05d20b8c16b80391c661a7c701851308ba234c2a085e3230d234e2c086e70d3e297c52085e30d6a301a428c03900da0b8c1748f6480db20f403648478d5e21dc844483d80461d3e38f874e8fe70ab41b847d79f222972036c03906ba1b3c3aa806d24761a7c52f8b5b0c5e2e945ce89e506a6144c22e86af0b0231e2036c0390eaa0d742f1923b0d9e1a7c317806d0a2611743f985e30d3e1f5c4da89e90d5e45cc85d8bfb06021cd23ebc5e30d3e26ac2a08a6280db1b3c5ac89d700da1f5a3f9ca5d1afa45cc5d047e78dca1b9c60c47d796b62d642f18a1e8dc73abc182462f96fa2ddc5bc84ff8c4e178c42890bb06ca215c317834689f3136484244f788ba26e2036cb5116b62d7c37185e30d5e189c85d8bfb0cb6098c8cf4039807201b427c84f689f713c47de44f980461a2c38f8aa5109a0ba4171869f258248f44238b5d09f62e7c2c084ff08ba13e451f8e9113a113fe50c883d178113ee96084fa89f307f454887f289ef00e4036884d05d20b8c16b869f0fae48f4960884709ee13ec5bd845d18b60e545eb8af117b62f7c2c084f889f729d456289c1127e2a8a27bd23d109a1a7c5038c17150e2c0460d8bf9183e0d4c2c086bb0c4e13e427f84fb09ee42fa27fc6270d3e20cc441887709fe) (q (ReplayFast.packedGroup 6 0x2f9a873c0a70df61c0c71346858d0a1a240d381a3097d3d162a38f44a1af1bec38192c6935f0f4c1f449a7934e17744d750d58df61c0c33090d188920fa2867c2cb046a092a863c7050df61c0c7e050c59c0a19827e0c90b1f823ef2747c7050df607342bd4dd781823a3a1f8c60507de14541f848898c4a375c44450c3857a369285fc6a906c63d0a852cfd52269428e30e821d2215426e6ee832ea12f084c846c61d0b59422e29583b9090d37466e8802a9c0b112c7024c5b8c2a19820d6c1ad18b5407e05c8657203d4226014802100360d74959508588c61b3409784c09ccb14d48814e518d6614cc72840f58d7203d4732507b88b61ae438b8539099203d27d6c52d1f593e5e2318f96872f144c22e8581072a23fc1f78396a0df117c83b50638c4e17da82ec61b0b65416e296848ca0af0a8c11648918d1e22422c7c6c90b22163c0155053887a2232828c52b091d41263508521106540de0188eb4a06b0aec32247a38ef21e8a76dc5151db53b8e75a8ee3058140b61bc8435078d40ae0718138a04316a47ed4e8f85363a3c616501f852a0b12809c28504fa07ca804c44107060f72801c43f0866158a7f7cacf0672293a6e1c0b91b863ad27ecc5331fb13c760218f1d04453fb62c78a911ced3fae21684529fb7010c1114fcf954a00ac07d83069f93085c2c483050e1616b22c7c58f07b2175a7dfc45b0996467423c4fbb8d3e4174338866f11ed153e08784eb09150e0630a82171fba153c2d683090702010407d802a9f73418c7324c978d56325a6ebc4070cb136a66d483171bad3ec62958428946b178451a4fad9bd2121a7b0c431033e18b2788c82710f53be610b8f369baf45fc75d86689b7b1e5c1224dbb89e221f26d2c581103a20b46eb85a0962f1a7c58b4da1852e45425ebcc950c1e2f5a6bac0c11e21347606082c308a61fac3d348f386363a4a462c2b10155225621a83790789118606f889482f3067477c40af8e7a3ad200bc01708c2227c027804d067243d4454401791be13d4026814511c6028c04f8553118a007c00b8f61023222f429c8d1d1b7623cc0268da1009e36f40a3831b02de05e46d28d75015e00bc6fa4f61813e025c0268109039e051a230c461118a3e6426684cf117a3d8445c446188c23e6646288df1b761b147d64461913e118446286d11f323eb645e853911c53e663668f9888c3231434e8051009e013444f833911521b2c19688cf11c60d943728e7d10e6471c43b85df11b2092c46582cf2312221445983530c26146c41940cd819a11842504fa386ba0d227bcc52d1ef13e0e28d916e873714b41cd4f7f88b6127a7b9c3b321f53d86051804d09ae051c71a90349eb738bc47f47698a6a1da27a9c52108fd3d46027804d0d2a1a341994f4b85ae1df239ac7350db1375e4c681f5049e0a2a48ac7ef1bb123ee36590f291e7124447988fb099224520f7c2b503de439a6e6d1cd14c536a635b8dcc985b0a6c6d4472980ee1ca2477c36111dd1bc630186f0933714b46eb498d8c0630b23bdc52b0ef525ee4c6897a932326444cd4f418c3e462a78ac61d23f13bd630190c49ddf186c7d6490f8a36243a105c61d04153b861ac8fce9d8b1a8c7f74ead8dce428a211c0471d591086211870908413a4618b91329b8f0a643a887a51b8d015602a8e3910c200440018f529d0f017c8244e839422008a642c69f19093a061eb84e107d139e6167820f049939ae34f905a9cd314543d54e5786be083c1824e338b563f748554e0f869603940ab4e0d89ce44f2704c20f1bcd0ff62f083fc9c0b0abc81f4dfd9dc219826f1c12f09c205126efc7ab0fe211e482f82f9071a48e47034ddd85da0bac36590f10b123a5485592311521376e6ed8cab0c162f5a6edc6010c0a2f6a439c8732175375609a91089ba32a445624dc1824e0cca6dac12f255e1a5c7e34db1859618f433243bd8c2a0ef496d4d55a48a00ac07c815308d635521d5c58b075616aa649cc93167e147c5a84daba2b2295a6cac32d048216b46c8c6950d1a0cc25dbc6af176d362e2e586989b03117423e4c518d96175a096c12d028d082e2c6820b0b5928e672f8a3918a135f62c68c5e9af300ac0a9925e9aab04a40744d2385d239da457c6cd115d34860a98cff81f23c6a139d13b04e5334e8a581a513a5325e17090209927144c28a8b3a94230d74508416582ca1002633c6c9238131966328c050a362eca632c5190a3e2f1262fc6150b5931768708664912f154444b8c5b83660d22629c36102a603fc0c34c2993ae14644ee4c0d9cba2462603c37d0055095e2f98256940702645014bfb8d4646025dbd13b176d2fde6e0903489df046c2774be3857619225eac49d20912f4617090c697772b5429a8ad6953f09a454f8bf8976b054c074813d03051436754813e85bb143416e4b3786662c4e0718698958b1b348e04aa585ca0b9c0154a9185d62a42551c1b1028d2a76093814095230bb40154a4b8c92199251cc539184d28de858830b05ca00aa50fcadd0c562b6a50ed25914b9286e366846b05da1a6250cc52d1bd200ac0808488942314a47df4337a28e15442a581b1066d27f603b908c937304bc19648ef820e0c32448c697065d21f60e48572826f04dc7e440db81b6037434c4793838e482a394c52f1ea117be0d8832c8a83038426044db8a2a) (ReplayFast.packedGroup 6 0xc4905873d0ef204f46949133817644ca92ec64f1a8143b61bc83c686d705ac3b58def06d20dac1539102a06f0c646924ec98b7616e469b8ec91a85374e0608d3a96270ac46978061055634c415c8d43008e0a4c05480a5018210cc32987530f8218e4388875b8aaa34fa005c00900161d6a2e5c18f032212b669283251a65004668b8d41015a00c475a87370e7e00443d28d31052a098c16186571a75004669d8011085e10cc69b85cd1a8500460638d291a7602b404c87570f9200c42da8061197e12b469b8d6310b612440088dd3011e0a7c1508d331a8617142e58b131a4a127408e8d3f061e1882589c325027203845894dd3808a21a440a8d25031a06446938d33064a4052256c0c71a5234ec018920b0b6a07d439b873f0e823a8c41587eb095a34b42e68d431a82193c2f28dd323363bde1ef8d3c895b075414e82288247345c01880c71a5234ec056809b031e49746968123085a10bc2568d391a6e08fc804830f092243b475a4123815a345c0638d2924ba34b40c7803100c2027404d8cbf1dee34dc932823f061e3ad44348737053e1d5c6998123063e0c9c24889f09def031c6948d17031e01840228d3b015a027404c8055093a40dc2488d3f0e6e1d0439d88150fd6408c1508d331a863bdc3258f019e02154a932c0ad1a2e031c6948029031e011404e83dd092240dc39b873b0eae408c0918d33061e2c3a256ccbf085a10bc2188d391a6e34fc2569008a4bb063c14e800ea4b316dc6a05217832634a490b8d16958b0adc65f802501ca496434c8ac50d9208fa92cc0cb004a124415b804f0b8a08fc18781211c721cf492c8ffd21c2389292cc1ab089202ac929c0ad185949463e4875724a20c3c19281231a4949466fb87971a6e49362da83caa49712d469f5249886634ea920c00f1a591dde90c915488c311841ae8f56878b34fc1e284971a7a04f46948193015a34ec2ad81bf1d121dda046c08d06d10f1669f812f08ae1f249208d29015a0f140038eb50e7a1de48998d3aa48340cc0e6813d1a7a156424b8b62a47302b47725231818e04fc22b812f029202b422883df1a6e40e61bc922e88a334ec0638d29015a027404c8d3520723a7c3a087eb08a2155c2ad854d1a7d48be1e38f0f9e1e3b92582c323065632fc582502380c20a7c3a64457809a04bc81181491a760224048842f085a10c42198d371a7234fc6a190091c0a115c69850239a2e0224049812f061e34ec217842d086634dc69c8d4307be402469a85b50b9a3a7c69687371d4608b21bfc37f2045489e0278cbf206e3ad4695802d03c200cc015837f1a6948761e392198b76350290bcd31018200c475a87370f920b146a1844b088a34fc69c8895093a125c692813d1a7948560188f5ea41f389496a520b81763ad2888c0c10cae1152853c061222121c600988709d8f030415290528c6f10bc69d45f3810a16e43c087890f8218dc2f98e419c8634e231bc6510b720a5c31b843f1a7e06cc76381d71a5e0acc7208e7304593b1e32885b9052e3904114486f8ca216e44378e4780c2017c69783451a4d21be14b804910de3b1c0e881d704c2391c6974eff8002002c8534457834e111c02884571dfe02aa904c063085a015a902c7371dc93bfe1eb8a0288af35042e68d2d052e16d415a8d2f00c2075c3c0886f0f121fac0d3844707ae154c2ab8d3b0cae10b422b8d759a7210142614c2d9dca345a3d3ceff1a491e766a0839f985a16dc14d8653018210bc3d0879d0f4e3afc3ea87eb20320f2c31c8d7508aa0dcc1bc8539080a34e41cf8d3e858b34c414d86530182350416287d10e7e40640038eb4858b1e9416252038c9e34ea8f9c4330176194c7988ee4a3e313840a351e796fe133c5aa44ad895a12cc0f651e396be2e242678ba6a39b0d6c8e646418c8209328efcb5d12e603cc53051db95223f1a6c9c6cd097d102e297841e880f101c6c9840b1a75101e20784071a711f6605d87d919f1476637d8660a3af0dd480c51d180860f0220dc03d0d4e1aa420d4feb8082046220dc37d083533e62038fea99bb38e439e805899b333642dc85bb19f1336666e85b719b11d1e3a38452a39b38fc0d58346a39707142b945378c0a14da8d5d1ab049541761d7905ca38b03cc23e47918a361e428e0c539093d15a62278568a37f0d4c03380f302d9377e22d8ddea36f116c26584789f7b13947de51b38766488a579c60520bd14161f7860515e614128d5c20f05a9220e34f8882a35308e412551a3a2ea21da8d0c4f517c1467e22f8506a2a71a448a9519b9a56167469a4f0d8472175c34a832e90cf219c7868d589f2b186c7ca51918c3616aa8c7c20f11dd3f9630c8fe4a31b03f409484d70289446e29583b922363bba8c5c6e70c0a148c419518792e225d48bf896ca30346cc77a499f931614644cf49858a3a14644c25119885210941c683ed21652a9e88c8aa680f70a3c062807aa2eb0d5c28e8832a2e315c43848660a2df1ba45b0516989c205228a8c3951de944ce2ad8193037d44c60fa824ca25f0ce458f51278df61c0c33547758eea0482892c33915a5445e1e984c0a22702ec05c8ce68457074c115510f85fa0bfc96887aaa1eb0b3c47c4e9d9d3a167a7a2c7050df63d1405550f39e1e016220dc41b078143c60798a74a0e315fc83850ef8e0a1bec2b84be78c06))) (q (ReplayFast.packedGroup 6 0x7bc14480a9004e015c69b85bd2255015e25a83dd0b6a015a2f9cdd310de35020cbc2890152026c06f8d2703de007c04280910332065c69f8d331c4a0adc6a18d171a5a17cc8298d368be700441e3c5f31a810a261e38289243e34e221ad0531a2d0a263218d430872007c00883c7015602b41448d2d0092037c693805f01c207bc06584351a6e1d6c72287511a7d1d6e3218d430872007c00883c7015602b41448d2d01be349c0f780cb10ce1d6a21ac6431a860a2469685bd0869190e1e386431a66038c0708027197e2f8c2da85c31a6e1de421ac01f00220f1c05580ad051234b40f784350e4a345a433c04900be1d423b3c73718590f1e2e283c68ea3066404a87671ab10f1e21582891a5a037c69381ef078e066469f844b088e350c69b888d1a2d0f1e21582891a5a012406f8d2700be07bc04a87510e9a1d9c74d8ebf10ce350c5ea84411a6e16f4438842b078d2f5606f8d2700be07bc21582891a5a012404a876710ce350c3a68ebf019634e46ac8d3f088e34dc2de90ec90cf032c225844506791f2e0cb81ef004e429c3e0c4350ef3100c69c47659de634e23b0c4b522a91cae2dc8d40845f3bec117464381be0d9407080250e56190c697472ba1c6097a321c365049e0d3a144c12705110dae21e8d1724b21caa144c0e301c2009465f823f051234dc150c5c70b9e1a62144ccbf01c60384012823f0952350c06f8d2703de0f0c1508d170b8a0dac0cc8d3f088634e469d8289058917164918d3a86d732fc2548d171a8610f42da805f0e550a8668b801f002202ac0568cbf01c60384012823f0952350c21e85b501be349c02f81ef0e56007c00880ab0332063469f8d29206640fc16242899a6e08fc12085b51a56485468b41ef85120a4c065801f002207bc6a182a705420a6c6998d2f1a62394c1a2827b1a4e34ac1668d410156345c0188d3b06ea482c69b8737088e11043b0833d9a7e356469c4125867a04920f7c2890526032c012836b0892112c2228d371a7e34e42e2823f061e07bc692849d02f20cf671d889483df009414482930b8a08fc65f80df01c60cac1928d3303de0cf214ec2ed01be0c9414e45c586d6112469b84451a720de42258d3f0512024c06580270032007c65f85b5078e1f2c3b192451ab212a40738d268a7b0b4c321436b8526007c1448027003232fc922836b0c9212a62e28d8a86d7009c14482930196004407180e708d634942018d271a7219242da85cd1a6e219c3ad429da1c6394c1a742898526007c01280111a5a0a9414b829d1a8634c469782890156097c783901c851334b41528d43088a34e42248d3706f2112c69f829d1a5e0a8c699809301960d146938d590eca3afc90e42578b720a9411487890fd61f0429e405b8062248c0088d4104ae3ad4766873d018e1de431c8d29124600441448d33032244cc02d81bf1a7e34f42ab84a90aa50cf614f8d2e85130c94587425788920dd469b40538e7a1ee43bc87370f76066c0299133067a0cec0df851d05f60daa0d4c433054e1d320c5d1111a81021e6a083751a5501661508256802334ec4918011086234fc02c8d168023345c69d8923002234b4043805f0002002469381a903563494699914f1e91021e69d8923010e0044696818b00ae0a8c69981af035634946938ee50e6e1d5c14449238176345a043c5b5002234b405380a51a8216e43248d4280b30044696818b036206cc69291051a65004679d87571a2e00444918bd51a6634fc39e877900b234a48998d3a80b3068c81b8e8680233cec3ab8059031606bc0d590c11a4a409469b8087023e350c008865ea183062c0d781ab03663494812911f1a7d3cee39b8d1717ab02e469882411e7634aa05cc0b91dc9016668b8059048234c405c8bd52409016668b8d2b0062016439b8bd5861e1d5c7438d291bea2f52743c1a303423a1c6924ec9886234ea66ec4311e252f560958d24924706c40d386399a4a37d469440b7893a0f2a043c0b7034a021c69440d38e6e1d5c49140b79a2e34cc1538df51a5206840d38d271a7e10fc05b80311a56090406980b91a6102de0d0902519ba248a043c1b31a7e10fc0d58d2700be062c68b80b7010e2f5431c8d36810f021c6a04e879d4a349a6fac1b510c3046c09f40d381a6017c0c583190845021e0538099014a027c68b808705420a9c14d8d2f1a6634c40f490c1035e06ac0d98d291a4a349c8128d3f048234ac0188eb51bea1cdc39f830f0eae20ac11f8861224216d424c8d371a7a0f7c8cd92030bc918e602f8e871e2612640198d3d07be34d22f9c0510156409c15b82ad1a5e34b4698806103ae3b2405c85f321d514f6152842b088e110431c8d3f1a7634e405d92090a7a1152879c5b721e60f2a008c1e91a5e0784695802124e21734008920f1a6d49c60f48d2f03c234ac24880290042455469b849d093634fc69e844b1c4a048c68c80c8a4cb17348aac44907b940662dd91548fab3504692830f1a2e02ec09f80c71dca1cdc3ab8ea51a4e1f5478fc2411a551f5668b82ab009e04fc1ba917a8c6b031c78f4375885e00c490587410fd61cfc41587370faa1f2405d92651a86193c2db901908aa114c2f28d631d720dd428d860f1a72105422187dd1a7e208c29c86350c720a8491052658062482c39b87c9088a112c69c8d3f112a125c24e8d3d1a4a) (q (ReplayFast.packedGroup 6 0x3a2200fcd2503361e9a006c30f10e9002e02b8d370c6e01546a180890b8a011c0248d2503de032c00580851a51002e02b8d37001a34b400f80551a86002c69f8e051a62345c90c8da0810b063c758405580ae34dc0068d2d0b8a07bc21a40478b8a015c69b80491a4a126c69e8491001a34b40058d3f03de011c0c78d29023e345c8298d42808f0124692800d1a5a0c6c0248d25092207bc06580471a860224211404780aa003469680571a6e0124692804703de16f4042874d1d7e1e0c1174085801634fc00f801100c634e42218a03015501560058d3f002202a42aa400d801634fc00682b11a5e01840f782ab1a62374c0248d25008e0adc699819b102a1dcc05480cb002201546948eb103361244778854c80ab00340248d250152002c69f80571a6e0154248849b1a3234f202ac00d055634c46e980491a4a0adc699819b056234bc03080b6801b002c69f80851a4e039c07280491a4a07bc065801f004a004465f85c5001a01546a184a90112112c11f80ab061e3b2c0cd8d33158a280a02ac00d1a76002c69f85c500ae34dc0248d251a2e01546948d1700ae34dc00f82c50482021c81f400d9a2e015c69b80491a4a126c69e84911a76002c69f85c503de032c01280af001a063c694856d01be34e408f8d431a76015c69b8049004a053c11f87d50589053e02b8d3706f217142da922e823f112c68c40df8886387a057c00b1a7e009c0088063000234e475a844307f61d042a684050fd63c0a006c04708461d4c789830f0fa6001c11f85b510b5002e0428d2701ce039402b8d37009234940128cbf093a002c696800d056e02bc187823f0952350c06f8dd31a6209046958d411a2e00c487940df810a349c00683451a5e01840248d25033a015c69b849d016f07bc0658eb0815f00340248d25033a015c69b849d010a349c0f780cb0b8a3b2c03080e0801b171469980571a6e032c0248d2501be05e43af87d31d66002c696819d093a021469380e5008e07bc0128ecb2046003469783cd056216d4044823f1a863f1c38889048017047c02b8d37015e350c2de80491a4a067424e81ef019617140058eca815f0124692819d00ae34dc24e81ef019617147588089804e018c3b24085810a34b40248d25032a07bc2e2800f1a2d02162e280851a86017c0248d25032a07bc02b836b1a6d021602f80491a4a06540f780470296021404480951c72032c01282b9047e0c3c08e408980ae34dc024801f004a0044215843d0876350c69f82b9047e02ac17680e908d6280a042cd3b047202142e285b5009234940ca805f00ae34dc02381ef085e0dac3a98d430fa602dc3108d3e810b34cc02b8d370c6e01242e28d25032a017c02381ef0196025471c80df0239015e0248d25008e02bc65f8089010a34b41328d27032a07bc02f85c50e961d8c2e785c70196009c00c801f004a00448e1814f00ae390c2aa833c84cb039407382a0823f012418d8d24810b0124692831b010902be69d842d1c81022669d802701120f7423580491a4a07bc00f8cbf015e34fc25384b3023e02440c7819b032a34a46998d271a3603946988699068a15f41328d2e869f00cc49187d91aea114a132cd171a7a248c65e8cc11a820fac7728657071a1cfc3a087a510561fac161845508a6184c13282630aba1eac40d86d70b4a17aa08fc02701120f740248d17092234940f780cb20523902057c923009234940ce84311a2e009c04483dd0922012469281ef0196047c0578eb081c30d146974089810a0c3c0248d25004a02a411f831b1a5902160248d25008e07bc06580850856111c22084491a7e34e469d8d43033a018c49187531d961fac24c8d3d07be34d46a0864f19f102160428e390e7a345c0448d2d01c20a2669881219ba63b92070c01105120aac766924901c1022668b80851c721cf43ae8e9b03de065c0908d3101120a22090c1ef02423ad20cbcf59024300141134085809234940138011197e0d3c6998437010a02440ce818f032a34fc6948d2701ca039c68b81971a5a04841ee85010b8640cc1e3c3c71a8504860248d25019612440904501851234c40f78027002232fc1ee85b50b8608b46a187890ca61fac7804197810a0adc0cb443780923494065811c869f012469280cb0336047215dceff0f990a260248d2501960a2415782ab055a0aa46a18d2d1a6634bc6a085b921a63a6c3ae8f488513012469281ef0196007c00880ab015a031c68b8d29031e047421180af9c7200040574197803e004405580491a4a032c0138cbf033a063c0ca8d3f1a52349c6f680e51a2e0a841ee84910eea3b92070cd430b9a14f206fc049206d015e22384411a7e140469c404983de032c01380df1a4e017c144819700ae350c15782b91a6234b46e9804901c20aec69b87611a7e3bcc69c8d59086e3a8215dc28900ae350c15c8d2d057634cc15a8d2f1e5e0a2402b8d43057234b402480df1a4e0abc6988dd3032e02a402f81ef004e1e0c3e0874c81c30a2402b8d43057234b415a8d2f055e34c46e982bb1a6602a406f8d2701c6038465f85b50b861f2c69b40578512015c69880df055a0aa41a7405781be0a2402b8d2d056e0ac41a7c0e1069d015e0cb828901be349c02f81ef00ae34fc21f872b1ba6429c69782b3225634ca02bd2491ba6065c2f98d331a2e065c06f8d2700be) (ReplayFast.packedGroup 6 0x34fc2558d3d1a2e34c402387e91a7610c42ac818a802734c400f8d2d052e004424880850e6e1f2475192190452004c1e440858512345a00fcd3100220014056809b012e345c0058cbf025e007c69b84ab096212e425a8d3d03da34fc11f865f07b2350c0158d41087e00b432880870109007e00280ad1a2e48143e48011025e124400f8d3f000a026c04685b50c81023621d87c90795007e0088491000a026c0058cbf095e12dc75481ed206608fc217924c802300140568d170016004409c801f1a6e023469880af1a5a0c9419583231a66489c39b87bb078a0c3c002809d00223d742e58d29039a154a057c01f1a6e48640468d31052e345c00f8d370016004409c8457000a02b4392408d803e34dc00580110272115c1878005015a345c0468d33064a34b477287371d461dda046c01f1a6e002c008813908ae0c3c0468d2d243200140568d170546031c69481910575023600280c71a52064468b8d3b0016004409c830f015a011402985b5246234e491c8b050e6e1cec6a187bb011a06a200fc00b002204e422b830f000a02b468b8045003e04f41ef8d351a76032474f84510e6e1cec69c87bb1d46402406585b5015e34cc82b808d1a5a06a45828d42815f002c008801f1a2e04e422b800507be04f406484511a7240242da8d35015a3a7c39b8ea3061e0c941908d2d1d2608ac6978d2b067e0d1489b401f800a007c042d0330291007e0028085003e34c2042cd171a7a002c008813908ae001405682bd0192073477287410fd6062c2ac8e3d1a7d012e26684cf169d007e0638148800b345c04280af1a6e34ec0728005088e112469f8d43032606746948d25027a34f42ac91f2800b02bc69b804b1a5a03940028d25033634cc0088051204e34bc09087371d4623ca002c0e71a76007c0578d3700a202140258d2d052e345c005801102720c3c09087371d463a4c113822d1a5e00142da90091dd602ac69c8d35056a048c6a141219a2e048404240e781ce34cc072801f015e34dc0288d1700220494692819d1a7e38941e341259a76007c0578d37010a345c25584b51a7a34fc2ac80470fd2062a073c0e5015e34dc0cd819f01cd03960928d2f003e02bc69b8051010a012c69682971a2e374c022801101ca1d340318d39088202ac15a8d43029e16d477f414f809634b439588d0824b007c042804b1a5a0a5c68b8dd3008a01843a680e59a2e011c04240b7831e34a200fcd3b1d9234fc042804b1a5a0a5c6e98d17016e007c69980af1a6e01442198e251a8502de0578d370016004422b8139096a3b2469f40af9a7602140258d2d052e345c6e9842f24321c92025c04b0572350c0428d3b0ca610cc1588d2f00c20adc6998293009e374c68b800b002202bc69581e10f3a34dc05b8d3f001a16d41eb823d027234940cd8b12816f345c022800b033e337440a802d0fca0392057c03104c63b8a025cd3b009e02146e982bd1a2e01140088d410cae02ac215814f016e34dc1cf8d430096112c222823f1a7e34e418780af00c6049469283251b8e34ca092c49d024a22540018178829f35040a783d51a6d053e2da8d17010a374c1cf8d43088a34e47878eb8810b34c40428d408247101c3ec83772416189439b87c307e9021e2ac8f312415021668b80870b6a021404380110b7216ec6a18d37055e2bb2043c087009a013c6928d2d024622b40438123009a004487b891f0dae34f409f8de309e2073c73d80168247021c028804f22a60134008813f028a13c40e784e10eaa005a043c1231a86345c00880871a5a053c3a48d2f0b8a3b643c04087810e004476683d51a6e063478f41798fa61d0490540879a2e05e4042cd2d010a0904695818d1a6e021c69d418d9a2e0dd469d41798246350c008814f0e9234bc2e287811d461d9a0a7c2a51a2e10ac2e287251a6e111c2208d3b1a7e34e4327920904ae06640cf81d71a4e038469941239a2e00441578d3b0156248c2158449088a112c69b8d391a7e3ae403187d11d7e3a6c7af80311a5609046968d17002235a480c8e731a65039e9258d2481cb00ac1bd83831a6a33e469c40df856a1762065cd290022064c0c68d3f1a4e110c230854c80970af46a1844b1a7e07440258923085607840f48d2b1a5e098c90b8254816f34c432b8dd3089211046a186651a7202dc0f081e91a563b0c69740b7888234e403184471a7e11246a18657085608fc05788d71bad02be0ce819f0959021e0068d3f0862248c1208d2b0062021422484411a8634e46a0864f1d6a1f643a08d350fd611542ac8ef6801b111c04280871a7a111c0278045002234c405783dd096a3494090873b016e02ac0068d40816f248c15b82b1057234cc6978d43033601840d440af86f634d401983831a721f64044c6571a81021e22383df094e34d480480331a7235040428d310cae1f62042c01100a63b3202dce890f41014e1208d2b0062031c6948d3b015a002c029879700b634bc75a8d4302461d0492e8d250fd61e1c7548d3e80a734ec0638d290b960c3c1208d2b008a02b477287370e761eec0298d25064a34cc04681a900b6350a029c0ad1a7609046958ee50e6e1d5c0638d29061e00c40918ea51a5e349c02983451a65003691c873d0f72026c006864080af02b475a405583d60c8c11f404980160044248849b1a4a0c9409c40479ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c1ed46378d461b6a310c61122c917d63018fe88be70d547bb45eb8032386a2e7c6ab17a109ce35782728b97149c78b45c58a363e222e1c61d24b516ee0618f048b73380c5bd45b79cce055a2d8c0c3209915de01f8e748adb0aac81f432b86560e1a2b4c68f2299157630a863b07aa4a4a2acc5270c361c8a2aac71f14dd15367a69148886b15fc2ef84cb086914f628d8395099e429229dc10f1da5142628c9065045d141e22c8693120211da280c51b0ad1021e2bf80870bba46940dd44bd8c3242fa25dc0230973187c86e44b78d4e424225ac6b10bbe184476a4435886a37620aeced702ba3f62259ced50db219dc86644b187d63bac1f444af8e36459a256c3631fc912ae08683b5091508ae305822a857316243e785d105721142254c6a11f19129e8158f250911126e1d18486892304240a4446189e2052222bcdb70db1114e2738f7888a3112c322444187ae3c2a21fc21320b910f628f8aaa88770f5c3648463097510de1ab860d0f5510d68d2859e8863081c11641eb8d5207aa1a7c34f0f2e0d1a211c0f31ea505a6079852102d1101e52f840395be0ce45d143fb86722caa1fac3f5194a18ac65543f58c4e18a465043cd8f8a2e9a1e5cca91962189465743c98c0636320c9c193032221ca1e3cb5f01e625d21e2c35700ce148c7008278873f0ebc87d43778afe47a47888dca86eb4314335436b8a56121a070c51501c10d3e15b823e867f06ac1b8433d93460c12198c3ef0a7617d2193c10702910c962388e06864714c48f443218ab247a218fc0110ba5021e2648086863b1a5417682eb215643ea162cd93216a04d481e42bb86ae277215ac6a11f150ac62018420854b0e5456342a381ba42f214bc525021e122434b846508ce3abc184429585c2325c39841ed879e1b3423186a9076a2a448c68e7703da00aa048cf85043a0242149c35f043a28da144c0d902ad068606c81a102ad09be11c8d2284d7138478c42658a2214d4827850684af28e464542558b6e127a117c4cf1da908b67c285ae8457113c32c422989c20f9a113c52b188107be30b871f1bfd07ae38f8ffa829f180c58b41118222053a0f4c619042239fa0ebce331fba3e1485592da83a704ac17491e083a30d7c552830a83770e5447f419d8776448a0ccc5891051065e170810b061106561eb921a831f19cc33785211f19063601f8144831716b43858f3682f33ba4214414f8436003a09ec1cd0af104961708e568247136425e4005800a35946ab82631abd04862998c44823f308c29c8c4a81cf313c6128c6c81cb1a3c34b833081c30fbc68f850881a7118c84540cb86be0b9c07f8fd081930d5c3098982816f0d5c30980670a4649ca057c6012531024e1d69050812318742d8408f8d1a1a3c726408d88be06ea044c4cb010f116c1ca851f08ed02161048f7080af267c290851d1809014e30f802280934adc9588c04808f0d743548f42805b1ba43508576803f187c4fe401394721c4a008c6950d1a0cba006c61d0426442a005cbf7002d00160028dc504d636ba002c26f04ce36b2001c0111a4a21840018005018e34c414c8d33052a34bc14d8d43052e34b4049808f002234940058d37003e1cdc92884910092127469e811f1a7d002e00182991a660a54697829b1a860a5c6968093011e0014056809d1a2e002c65f85cd1bee0c7c19389f10922489c9288736800700446928005015a345c0018091002600348194013802218e2006d2410c6e34dc68b8431086634fc6a185cd0019003e1718308800700446928003016e00148198003003e1cfc3d280111a4a065469380131c8e015c6988d17068a34bc80f8d408007004c0078d2d1c8e015c69880111a4a00140568d17008a3a9c0168003006600c42118d351a560c3c043400f802234940078d2b03a6011c39b8ea30636089a023c00f1a56345c0188052801f003c6988013002234940028d171c8e011c0ca819d031e349c69f8d292066007c39b87411d461fac0428d371d8e350c310830f1d260382042c005002234940c78d292066067469f81951a4e027404b8d17001632fc6f680851a6a02241a7408580860dec01581d11c5a08a425985b51dd5011e0238004801f00446928005015a345c0638d29031e003a02bc0111a4a00140638d29031e011e0568d17008a3a32009c0111a4a00140568d171a66066c00991051a59004e0088d251a2e00140098d31018e34a469980ad048234ac01888691d6a00240694013800a02b468b804500223494699819b00ae1d343c188150e6e004c696831d032d004e00980111a4a34cc0cd8d17008a00140568057102a1cdc0238d35010a00b40188d2b010f0784002809b012e345c005823f0b6a00ac603837b1a7221ac69b408580223494699819b1a2e011400280ad00ae3a9a023cd170066011a02bcd3300223494000800901a6011e00280ad1d6a345a009cd330026011c696405380ae0012023c0470012000418780111a4a066c00280ad1a2e416475a4047802234940cd8d17061e011c3ac8d30808f001468b823900a5004e00882250659004600880871a5900460028013018e004404280470f9234ec0088491085e48641e540878026345c1208d2b0062001468b801300a616d469d80c7002212446b18085829212ac69b40478e6e007e9298004802700440098d37096a) (ReplayFast.packedGroup 6 0x2c95241ed801607b214bc00b052d0a4e0058292845b002c116431d80160c720e8c00b03a1024600580908547002c15147ad80161eb2407c00b101d0b1600582c4992f002c7f6429580160a521bfc00b06fd31de00591da98eb002c7a24c7380163e12636c00b2385315600590e6989f002c7d6458f8016163a620c00b256530b600590c68703002c1c04c2380163f3a0ebc00b03ad1d460058750980f002c6aa479380161e4a5fbc00b180d28660058a18954b002c5524a9180162a425eac00b1d5d2496005924491ff002c92f48fb80163e52471c00b21551d26005874891bf002c81f48d98016346a467c00b1e0d232e0058e24917b002c71348b980163842055c00b015500ae005802a9167002c6f448a98d562f5244fca9b22190d9e22d84cb06cd2216264905e907f07d4886459b85ae0c222cbc57f0d7a20fa010c0210b2e166c3ac4189820e0622338c51f072a013c338867318e223fa43fc43d2269219e4338079003a38aa147c61f00ee0a3a32dc7330c12430c32d479583ea0c22371c3ef15bd11b6012846c8dbb0c640fa80eb001d173e07d853d80161b8a218c00b086112663748e0a86370e9c1b543198cde19e439a431788b612a213cc60520f1028e1858697091902863748e68812f0d8c04b409f8c121be433b85a4812f01dc30f829080a31b9c954404f8c1e14f2026c52117ed00866cc905e802f183c2bf8f5a8017002c01080a1012e013c8d582788017005c46f84f509e6002a00bc02111b2005c46780a1012e01440278279049607d416a8213119619a440e885d20d2480200bc0210142025c028804f009a454c13c824b05aa083c44f801711be0ce495f88a8802f1b0c26f80168043028c467804f00a2454c050809f00420c5c72b88fb04be1c642e44317913e028c46782790dba013c028824b059e0f943b28c51124909e602782488147028c36e8051009e0c5c4548f510632177c66c82490496232c0fa82bd059e462410b8f7321f62214459889f11720e341a9851f063609e43ca87af0fe2495c6ec80eb1bc622f213cc88500a2462445986130c2a09e218cc0a3062e22a436e804f04960b3c44283190636126427884e1002d1266028804f1b7d0c6e02890688633013c12481f5009a0cb41b28f510ad201442e78217117a232c47186112016205c40e8def10ba39f485d8499092e367a18bc0a1013e013c187824906320c5c18d431986321b7213cc27900ce3a0c43f43198bbe308a18bc04f009a0c6418b8d9a814716d405180a10c91308e46582170672227a18dc371009e013418d8db88dbb237c38d84f31f321b725f8c60317e12fde2658dd897cf15fc2ee859e97ab0d640f749bb8a4a3ef24a1c69f202d24b649689bb06ae250a498c93106aa26fa5e8c61b077214ac88e4b3783ea417258bc3b309d2396c37e86ff1fe12c4e296848e960b1a3434784e91c99036e35480db090215da56fcef51fce1bc2563c70323b12b1602e80631a992aee6fd828895571acc3578b6e94df0d6c1a34a378d9a13048848697115d27f630c890a93571394292848e915f22bc6e849a998ee327464c8c951ab631624d1c7790915268622f8b50933f2dbc5b58b6716c218a4732498396c6132c5a9493f8a2e2d42491c61f1c31247e0d281ce88ab10cc329845481bb03748a249018af6069c2b843fd8a3e132c1fe48f3949e0d544b048d797d2321c62184c91835231663a8c350a72326a456c2310485225e1af820f061902be9008f69015d0c6e18d8d9c912b49bc290851f1301223654b84cb151121d66548cb10bba3272438d24513a521be38486fd13510fc66578c6f19520fc45ef43cb87ea0f2a435c71f0a4e19ac21280c510cd087e30e821f041642aa434c6910d2a174a433c4251dda107a430c8611796184c51548618c22183c4fc4829909a28ac3038c94902b184430789d48fef1c34380870b09e23f023f4c4e507d51f9611882488fb30bb478d409389d6024a3e8c2cf0fa11f5630490a08fa71a7c5f347d18e023f8a069c4d701a51f3622e87348f972b643078ace8f8b181415a47c3825e47c23e0c5311f391eee380870b0cd5102605a84088f4725a4267896287e3160c1f8421f843e16aa216c6010c0a29ca08cc027003a046215bc6cd056d087e7c2821f0b650ade26080e5056e15a2160ca91085906fe1018211005502f605e82c10f4606fa216c6cd1d32476a204c40908591d0e2318ff8885b10b43a147b99962113c5ef47a78d421a8c52847a58d2a0bb48f547a196ae18ac5ac479d9726180c5d04789971e180c5ce47879fde2d2a3c1c7f706051e0651c8c6e8ef303f4086802a887b183c21e416986aa05a21bbc5dd06ed09ae364826a8eef1ae496647758c02418a3b9c51520dd00e62ca803887b71b941ed462186a618822f9c5210be512ae27584aa8ecf10bc79341818a5606023b2c1e720411d8e26b90848ec313c4747475f888a3d9a3aec04f11891d6e2698fc484e71b4413941a182de06821fec6b107f91d6635090948eaf1bdc8ca44438886225a3a8c35d1af11d361768b368e97180c62a433788960cda0adc60302b51cf6289893e8e631b944d5472b8c1e2aea392c6011cb11c8e28e8f2a87070e0c4d046db8d4246c232fc60318e5196630790b68c8b1a748b946438a423f4a059c6e7016518e628f8e6087b7)) (q (ReplayFast.packedGroup 6 0x3d41b28fa302962dcc5458a8304ca0a9c3188ab281eb116c29c851901e9095622d85390a321ac4770835901d60d9c2ea88790fda1ddc3fc825487ff14e43df40f581ea3ffc1ff80eb1be9174609280431715171e1d18a188b1f46942d241258bbe010c5cd86d7024913161d683ea894b1b3409784e11bc6348c0e9823107d6010415189a4824b1abc17485df008608541878b81098a2d9c0928e7b14b612945ab86a909d604248fd839b028a0ed4347846716ea015602a8d3a894b177c22d84a506a61d5c4f08879059e4b5c3bb44a58d5e177c2e341258bbe010c17486af098a2d9c5c0869d12da2a9c0928b5709d6398c52d83550b1e106629c86e5083220cc0da87fb028e12941f441258d5e177c021830f0ba2296c09289e10c220d5c06645d18d5e177c1aa85c7819a163e3018b94898b2e04097827709c23eac0a38b5706ca06d428c83ff0a6a2dd21c3c4eb021e0e1c1d187c689471864467866a89430f0c251449f922a21da066c6e50a3214e434e884f10ca21b484f8def0ff21fd40c880cd0eed047650b8991106503368db845b1bb2033424f84a1023a38ec8eb436d84b60a2a08bc36d06de02aa081c117020511be29583370912121c1d38778866f14ac23288b30ef20eec247432da58a2972195c6930b8e131212ec71f04b9091e0e28146832b1c7c30b855506ea15ea09bc5770919010e10a832b04720f5c0ca85d122a6010c2378549066d010e5008693047217441eb8ffd026e163c64e824700860f92195c215065a0caa2ecc2cf13f9174631d83d50bb10cb66d884f1065a0fa48d483d505a62364799814686573a5411c86cb05da34a419544a58786046c252432b842a0cb41b2832b04721a748d48249057a0b3c0fa802313220a142e886e50da60f243ce87ff12d22d4c4ee83c51682185c1d68fb08fff1abc34e84cd1a322d823cec79d16c61ffc5b8479d93222a9c63488628da71b945bf8b65171a25ac4ef871718ae468a2e8cb5f17422e243ce897513d21b9c28e83c5109e2d3472e877b07da493a196c2390d960cbc786832d10d21124095846f993a46a2195c215065611bc74a82390d960bb486791a904920b3c16981f517aa174401191450da6131c48f81488da70b3c4c882390da6294c52b8c5114c51b4e23782390d3a25ec3698d2d0dca34c422d8c510042277417c8a149a6325944ec80f30c22465a696c46f16de25d41e389e908b61e0c308867b1f19174611c86cb1e1a0cb41ea8d2c865708e45bf8b6518a22e4a10ac32b0ba2085213bc4d308c61d8c7338f97231a12ac13b83d3079e00ac67c88df0462092a2e8c5e308a3177c5cb426b874600aa072c3d70d9a04bc270826b1f96442407291470ba10cae19584e108a10cae10a85df0bc60cac5cb44918392124250ac61109511ffe22f86cb1a7614fc34a87fe8657285410a85df0bc634c45cb4055846a08c402a802b07460cac1f34d33a0120f92698c6cb04723a5417691a904920c7c0df8e131a621aa4275848182920fac24085769a6308542f18b85042a178c5b582150bc608e45d28b5b18a3116c29c84cd0d961ffc34a801106660d9408d907a8fff1abc3658c510ba60f0c311849f0ffe440a10ac215171d34ae26c8277039a071469582351a4534ae26c89af01550fe626c83f8842b34cc10a8d3909b211461eb86cd04723a5450081950b2237548fe802b08a20abc1f38043048d0e1e69581971a6234f4015437f85da09241bf802b070e0f9a69fc613078934f607d81448207040c0154d39971e34e469942958d9608e417686ab032e0a5269dc53f08be0cbc1998365023603d269cca15042934d62908513131d285674a82390d960bb48d48249037e0c7c496c2d5027b280c09e431f8d960ab4157831e85db0bb46e04215842a2e3a3c8c60b0f21085617485e1042a2e2c36582391d2a0ccc1248127037e008a10acb7f042a2e3a3dfc6d30dae03cc22d85d50fda37bc3fc825522051956372851d0d3a218c84f8865106606dc0dc881310ee440c80186330f7d085610a896a8c9b0d941278a6e8a7b0d5452c42158c9a34cc6f38215024a0d6435582e90d9608e419985eb0a7a1eb41c38c508c9b14742f0892d0c1a19543268b8b05d21b2c11c8e9506662e4c1378127200209240df8a0c925b17845c586d305d21a743658239142a3a541998365024e09240df892d1a6934de372906a9a6b147469a8bab106534d643b8b8d1fe62e4a698c1971a6134ce2f08b8a9a6334ac093802a940308e45004d2f888e02aa3c1c45b01e61e0c23c4d2d825602aa695c231040a09220cbc215032d34a65ea82489a4f26142908996901f1c24243446988d2203a3a1c44f082d1436173850c852f139c14b44d189a21d0a642c357190915ee38f85270af534963018da48a1b14a40e4850d2371346e1b180770a5e061268cc53521f1086e313865a8413043c7d940a386be1234051846708ca086c104802a9a2f0b1c16680aa99f3026c70a4cdd8a22394266cc149028a070409c428f86c60a3a660c1af098901fe062807e81b7116c3018f8c8017002c06d4cbf8016461265ec00b22f528de0058a36915f002c45749a38016268a2bbc00b0aed15b6005856c837f002c0df477980161de210fc00b043d1fde00587f68583002c1604871801621c23d2c00b0f490dd60058374993b) (q (ReplayFast.packedGroup 6 0x28c635986b5161528be1b18bb4818b186416787d123f2084c0628290906f20dc14549bf806e44ba2e1c7d1059e084c6de85c292ab0ce457d493188ce22e2497c9e506a6297a453c6d1080d22963688037080d203e26b84630a560c6c3ffc7791da51f3e291851715cd1e961ab89de8f0719e423b475786b2172472481ab0e311b4e82f82b508b603cc52245a986aa1e0a286c52112a912363aa81070a190e3e19c8a5885bf00dc06a422d8a262c5210bc6150ffd010e1d9804283bb1f442e14197875246420bdc2cd049904c63a68e951345049651781308247285464f8605179d03d60978122819b0ecc06640d186aa462a01bc6d3006d03362728899101e119423389a280ab146c7608776808716bc2d986930b1616343848779091900de07a805500862acc01b80cd0bc216a454040cd8b522a1201bc0430b5203d45598a310086015407a803706a23be452f40378086015407a80cd032e00dc56540cd80aa2ebc02180f502f60e341db83af019a29745498a730996116c57940cd842e049201bc04300aa03d40bd8f15032e2a4c26580f514ba01544df860702f62a4c22d8ab32392010c3ab8baf04e60c3c34e803717ba0334556403794ba160c45288a713ea29cc28f84a91c0e41b482f803703ba03441c782de832f085c0cb8fb301f608b23abcabd0b53085c0c5c197024b3ecc0c580fb18e503d607a85e100aa010c09285a916ad049607a817b024a178402a80430b5209cc5b384cb08b61d5c43c8a6d0c3a084c0eb824d024e36545ca83651fe62e6a092c0f50bc22acc5cd80f50bc22acc498817b008604943d284cb08b61b1c1c683af142a417c28f8b44824b03d455985e102f61f3c09284cb18551f3e0bd80f5156609cc2f087a5061e1f3c50a80cd17011f3e13985e112621e94021830f0c3610fc51780cd147a144c62547a58bc22d9a2d4d1f70d9608e43e78449206a426a07ac0550f4a0d4c1aa85a901ea2d6a2d4c055008613c44f289710c3a07244c181d681eb1e9402a817b125e010c5f48ba505e616a430e909703ae049c6c88b8516d60d9407a47a580aa2acc0bd87a516b601545cb8be589962daa5cbc05500862f745f28b970a3e2d225f2c04300aa2f745e6cbd117392e5e5cb8055175e24bc5b58b9d08b6160c5e64bdd8ab20ebc6994b9780aa2e5a579c51f15e528f622d84cb179a417c2be91ec8f4b01545ad805502f62fa455980430f4a2ebc4978c451912329c656845b0a32160c5e68a3d0c0a10fc5ee4bcd8d3a31e23d2c05502f62fa4559892f00860c3c3d28bcd0bfe27d40eb812717ca425c1b28d9097cb2f4461e80f519012f463028b48979b2dac0668b848f4b010c353861b20ba10fc1d78fdd0f4a08648c8868d13e30f9480489f108163c242104ab380aa010c365823923ee1f3c224903500861b2c11c909a954f0ba49084a318bc2296a517c6010c1a28ba50ac6010c162f32498c6e50dce328a2d4c353004624c20bdc12f0d9a010c0bd8219040e34ac6f184e1028e0a8c7cd8a011c69074e2d483ea82f704bc366805500861a9c3688d2b1bc613841268249028e1c8411a8e13018e18747be81d302f6073a4d1c219040e00aa434d10b1fba0864015484791660cca407c5af0b661a4c40747bf8b161634081438190d20f92098cc9f0c0e28c202ac0430c2a0e0438f8edd12160c7402a82d30c2a075c365855d047204c4055429382060a4a199c7791c1904de00c83bf0f7e0eac35385ab0d261a3409b413182620cca3cec10120b50e061c086d3808612fe1d984a589d60faa23fc4d3142a12fa1c0c04307be008c021838107bf0b3c109824c87031e74021861503ae049c1c083df13460c7442384a5027e051c263847e894b1b4c252447fa19e3db44c88977004e185434e80eb01b23e3c72483650e023e4c8aa923b07ca0e3423f48479cee1f0c12084a48f3b010c1c089910c2a075c09389a312ee3f7418e869d0b6616b4126838d1b221b4c1b2879d027e131c07580d9213a1c0491d847f88fe211c5fa82b516bd0f7e021861506ff075c00c8fdd063a1a9c85c86cb04721f3c1ef837e953b097c15490da9507276c1ab896688ff1fbc419847f14e11ffe1d984eb0ffd28560d989a49403138488b40c59e0a031462e44a5894a19924c1c0f9153908f6365863d047a174a025c04b1305268e30a89a303ad27f630a8421056210a422286ff18b5268e1cf858b0d1a41741d783eb23120bb4270824124ca199248ac079050a3172434d00908410e061708380894b33e487084a50c9120de936828c8fff0eac2d586930b1a268a3dfc5b30b5a0efc63946d38c2a1b4c6ca479d849a051c369c2d3123d1a3e1d583b917a216ac2c687788cab0274252c0a7039d08568c6802a80ab34ac2624043842a015402184a50989174685483ea898b1c7c27883e907d63bac223844922e11296695805487ff18141f7929485931c7c12e8617059221aa1c3c5110a322fca132c35501e612a212ace551435049626684cf17c901560928b7f024a2e4c12a86a90ba20494021827709d62d9426682e904ca04248fd839b028a0ed4347846700aa2dca132c4eb098a2d0c5b284cd0a720e1c46488cd061e25ac29e86550c0a2e3212ac12516fe09540928b9284ab049425288370ba20ba435888cd11922d545b2851908b6095452c83ff12d6) (ReplayFast.packedGroup 6 0x24e2532c5210a46299255ec0f3236d2ace3698ad094df1a7443287f501e61b4c8db84cf160d1b4e34e88650fea1b4c07987fb071a46dc0fa81d9161529ae01b806f114d27be58c851d12ad099657c8957131a0994584499d871a421a132c45b04c926264ce89890a3a300a4cec5190a4226724c6caf909962c22036c6e700d91eee35986b516191d4652d835512d918ee1a782488a07052406b8146894714f44b5449b80de122601b86d1080e178c06a43a189a63f0a168c3b3184103661da803f091d01be06c82cf0c3219ac37f806f049a084410181559166025e275848909d6126c3bc406f85a201bc06c8893074200dc00f852f059e025c915820302aa06fa168c2d104a601ba0aac02700321d44587815482ff00fc0bf4155804e00641b1815502a60bc44388e3f034a09fc0c242d181b201bc1b1803709460b3c30c800d04260b42251ca6b01b20b3c03781790946131c31d44a393de0932168c2450f2e0a2a0f4c4cb160d05e61b1807103d101be06c86190a06026404e84a30dfe0b44037817885a3036470482d08c770fa41f583d107810b4628180d901320b4404d8665153a1eec01b862306e218ec1278a6f03ea2632537c50301b20b44126463b9c1e29ba281c0d90a060b3c54e86650c7639e4535450381b2140c54ec00d087e03124c6c6d101aa49ac7f787d724fa2632281ca9d01b2140c73c86d713df07d401b86d101aa49ac7f787d713de380a281c0d906b60b3c3328ab317c619242818155014a055c1a54ab381b243d437f835b1cf218644d98db101562a741088925239a06b413f842582c6109254ec0d915270b3c126415586b6009c00c8c4111fe09640aa80aa951b2dbc2658b5e82670bc4235813302aa03a2320c641049529f61698fe2845b08b457c4a3197862dfa3cec6b1146104de30a852d1ee60ecc09b86930f3a31ca08fc11f0a6a406a4f8c8e321f5245634e8a490fae380c1ff8fee907b0fac27089f08a17117483b42c981122d9a10bc4e10a15036641e80d9042e1c7c1648615237a1fde6fe844909e20fa2164c217122a0a5c06c8217059224543fb84f107d60fa4790837b17aa41141e0491581b229aa10bc915042e03645398a7d12291e963d2896a94fb16745354a73a1c2302a535c03714e524563688037122a291c1e64915806e24545238990922b24544bb86e50da2036401b869d148e47d46d58a49106621dc3eb8ab70a6a380a06dcee1067e379c05280da922b036448a80d9006e29ac539c0d50bbe2922535c33f1bce029416582050cca2a746f585c894932b6c19c8a5a948f3b8419f82e306b2029414489d293fb2c6c2678afa922b185c0eb905d075e009c4fe803b1229290e18383b507462a9250bce67021213ac4e6c39b08ce33622f6c5ed14fa147c53548d391a62b42445d26b0a3236aa06cc0d90e9e222a4e5c10722d126ce1d083d107c9222e01180d88c7b252c2908ad08a1b143457b851d129d036e1448e4881b3036c01b82e306b2379c770833f1c92036431e823724f22f522cec10f09d605240a281a3039d15762ae89cb0c0627322aec6070c222c8219fc2e306b2379c2ae833f1c91157617183591bce3db41a344198792315c5c643c5803a01e208ec67d0b49036e06d8615225a44042ae811d0a1e25dc38f890b193a13c4480411d81b644b48808faf071a04744db8f470d3a264443287f5006e1b4436b926b1bb226ca08ec0db220244b401b8639006e464c06d88f5220244b419c81f5006e2a1401b86d10d3a1b5c93591f50ff5036e01b80db078a04747f78523126d04761e28a430d6a26441e28a5d0dce167406d8a17006e1b4434e811d10ee09ac52983cd09d61b5c34e8419111509ae364846307ae463425582290b2209aa521c0371481222e52b89bb1b2e222c6d883e907aa237a1e2c339078a00dc4a543c581b60f1429180371fdd0f1619c8037078a4102445cd97111619921e2c03701b60d5434e8a85142e212440e883310ee1b447c883cd1fde2a344e283c5111e0af41c692d70d8e2eec881473d831a088a2cec0db006e16745228a730e7a2994291893a8e7b00dc31cc339148916762ce80371ec9167631c89370c72297406d80370e7a0e3c2ce803701b618e452e89910e563fba2cec0db142e18e452e86e70dae29642ce899120be116c4d9ce8114a51cf65218a4913660d5c39e8a468c7318e406d8037067225344ab895b125207f41a9872a8c730ce406d8037151a1b5c0798add15b218e45674a8d938a07f456c4a858dca1b9c59947fb81e60d543d582650f5e4b3a06dc0370da20cb4935832d01b6148449b803706721dee290894a865b0eb4542877a81b700dc368926b065a24dc19c80da865b036c4c8869d067229741968f472092219442487fb0fea20747408a9315660e34026888f15192ace35a83eb0d8e0f9426383c314a6298c52b845b23812a4e549838d155b01345294a9387ca0f5c5298a590b3a013206dc03712962a4c4c880370d3a2ab41c680db14ba0cb45248f471c5e223a06dc991006e3a0406d84c70996133c0ca8b06955b264401b83eb07ca131c1eb8a4101b71a740798ae315ba2b6456986e501b52a4e01b89c5006e29040fe9040950b390c1f24a738a42147c19c8938948b29145728523129d2916290851f129928f65a1852312d526164c28d2717f9)))) (q (q (ReplayFast.packedGroup 6 0x10602083c081030a5404042e597ca2d6a170cbc717090a566f383591cda08141708e7b052a2aec84e42a1907e23ba132c5110a3a263a0cec9570a2e2c52081c2e50206067455241618a32058211bcaf92092255a040c2e304ca379c1e8808081bf14844b240c793422d3a040c33f0eae08dc06f406f91663832010c48f0e1a0c3200ac06f006e031c45380c70102008400a80370bc2484c150820d0416425c78a857d071a238c07c840d0dee1bbc52d8b8115b62d5c5ba86b505b2133c22e8758854300341eb8022841b29b452d41e9a5062942063c021002a0d44106402180de12240108327018d008603781e9004200520f4c2a103d111ae6008a588543094c2f182a10101031e063846b00de008c8c7848888d700540378021804202021f3c6f706a21da2063c1e9018e178c150c0151c121e92036c24f1c7d0086704883a802b01b400a85e3006e0354731802081db189c3bb4021804203b2078c3c31efd03b603681e90029008601080f104a603b2010c0f109e20a84010432789e20a860e4832681e3005403685e10bc62e2a036c3e705420034078802300d903c607882a1802a178407782a088c32aa428c8a8087cf03bc04083d789e2103407c82df90de075a150c0371491031e8c78022802b01bc452825307ae00dc04086ab07ce0b7c00a84eb021e16740a2814904d60264063902b0272092c1f482e705410b7e1f3806f05bd10ee27089ae87cf03bc04043d787ce29aa15cc6c907ae0ae46dd43e787ce10ec228c10f20fd10ee21d81c913960f9a21dc06f004203bc16f43e78da200dc03783e7080d10b627892bc881b072423043e7806e0f9c27881070a52060e0e48361030640540a243e781de01bc14b802105bd0d9e64d85df194d0b7e2288b8e824b134c21d4021810203c404080ed1d0204942f180211a6a2d52010c4f10bc62eac0378e8100421a743d587f10ffa2d542f186d702362d92092c06f01da13c45d78081004204945ad852112e109961ac85cf1dc1049634e87ab0fe21ff40924199835e051a092c6d700de2dac5ad811ba36e3764075838d028a0f9c08d84a081db020407680f18b1206644608fc9074a2a92076ce810102005407685e3024a2e345aa85e301021a7437387ab0fe22d945bf85d501d63b82076c06f004100560378971024a01bc7408be916b601bc04080211d0201bc5d7806f173a00dc03787bb0b6a2dac1ac801480434504367835f1cae225c172810b1366308a00ac69d0f561fc4037845b06ce46dc16b80ed01e2381c01085870b0a247448d85e510560052040c081006e29ac2f08a488103126c006899100da126c16f808114ba01bc880842d019a24e437380370d3a1eac3f88265127624f42658dd907f70e3436342658d3a1b9c88089390f561fc413242df8b121a9c26c86c907ae13e42c888e308d6150434c42658d8e3a041c68aad1ec907a62f182de810307a4040835500de25c42f0875083d302041a9835500de00dc8e981e9001a49fa0f4c5e306aa00dc825408183d229ac2f185e1010201b401b80cd225d07a6036808114d6178c06687e9075a00dc74083390d3a255c5908b0915d6034443b8b270c4e45dc58a4081806e02040f482650bc22554290909284cb01bc01b899300de00dc290903083d3020401b81e90bc225542f0806d006e1b1c84985e1006e0e3420680f30dce180436b82b483d30ce403686c7006e01bc0408ae5075e07a2040c49b220200dc31c86d7093600348808199010201bc4fa806d006e1a742788e8107d21b1c261838d04ca0fec3d583390fe225446ec894e87f71b9c6828cc712fe33f2132ce8109364404037800d13ea16d401b8ab2833308640cc41e98dae2572036c49b097e29ac2f08037149207a4036800d132101b6535806d0bc629620f4cb0714d601b4092849b126e295c52e869d0c021b9c00688650fc626d45278a5d0c021c8a036c06d14d617843a8806d06a60d5437a812514d6178c01b833904ca0034494406d86720fec0f4812514d6178c2f0803700da2c7a1fdc1e914d6178c01b9101130a180495641e9824a29ac2f0803707f607a450a833915f625644fe8b2901e61b9c3698989056907a619c80370ff63a044ad81e915ed256e26784cd15e91fee03783fb001a27d409280370ff60e344cc894f12b63a0437392b512a126661fd800d1d02049403789f514d60fec2f0803715a22a1453747fb80de0fec00689f5024a00dc0ec81f5150a252c34e87fb15a10fee535806f22820fec4c2c03714d6178c092833904cb2c843738e8104c901b621f806c92bb0ce44c2895d13130e347d0495d95fe25745778b2f01e6181437382b4930b2bfc4ae8aef165e2c3407986050dce0c5a347c61b0d1d0fee2f185e1137d049603789771332262488085e3130901b6092803700da17842f183fb0dce103619c8b2887f70ce45328b37163d01b6037803700da0fec20683390bbe07d482e8b22824b01bc01b86eb0d9e049482e85e103ea1032583d10109352a3e54084cb151d2bce52984cb14a12ace55986e71f212ace1aa833915651c8e52e80370e462b9e1f78e0295cb00dc59185df165526664c485e1130f261c28c85211331261e5ff851d130d299619c89590d3a2bec4fe87fa881b10348188a6506721a7458e8aff099e1fea532c607210524e6532893b0a3e) (ReplayFast.packedGroup 6 0xc1c04b802b090a0f3c114436da31e0144733820b02cd01b616b806c84171b446d584cf24d5059e0b380ef06da17e41058bbf0dce1ad400a86711da90db6105802285433b541b68ba88417059c7d4820b0bf21b9c35a80150da20e941504559a2f2295a1d2c6b5002a1b64105805102ce00343a884e111e621743998015042603146d982fb14ae1eec52f436d8d3a20cc117851f16810a8676a86050f0d082e02881671e2a0edc1d2820b180d059e37386b5002a059c2ac841905422dfc5a1851b1daa008c3d242a18d6a005415085f906da0cfc15d8edf08aa07d41e0810f001d0a8635a82a08ab338240b342a1802a1b6442b88190541059e00a81670ab11596864887f11e5156635a86d11b560e3c935804f1fdd059e02886b5002a399c2fc816706db1b9c34e86d91daa215c1b6897c82cf014473386b5002a1b4447986d910ae217c3ef8813067236ac1de8e03126e297c1f7850102ce17120c4c1c90311060e29284e7021e060a250cc490a2e265a1e1c10f0302040c3aa439f839215ea0aec4f122020ebc27b8558818b0034062411b8c2a1a9c880839f075e1a54346900d241a20f2044c10906b60c1c3bc405180a203bc04440b38a26259a044c15d0112005405986b50da20ce4935893714a6148426586d910ae21543f787f909e2046a059c15d019a014604486e70d6a00542b2859d01662d944b58b5508b6132c040852117161b5c5c7860100a23b5416b8e570f490c4e3f7869d08b646dc42580eb0b3502ce2ce856502ba022435a80150dae3824189872910ae1b64265896513b22dac040852101662d9a189c5810c061ad400a869d169e2d6c0408b570c4a13c4394882510ae16fc2e086d90786125418983e3071a1282394c819113d1b5e2b2815d0102131227bd00907c5031e27b80c68b3b398c2b2c15d01120054368856506720e3c935893714a6116c29084cb07f6197a2b2c38f0672022449b815d002a17ac2b289910b3a1b1a2f5c4e7227a05240a28467038a04e22b2c08902ba14942b2459d871a0eb43e985231fdd1596086815506b60c1a250c6e70b023a721dfc3b9077e0604498912282bb02240ae86b501de1282253c10f09d60ecc24587c712620082250c6e7002a1a74253804b12f61b6442b88551c121064394883306a212843d244a7821e13ac44b859d028a026425381390e1a17ac858436d8dce20cc8c5926082bb022435a80150da20ce46d5893706da1b6442b83bd080e0ce452986b50db2215c401885f10261b9c28e86011daa057470143bd8da20ce449b8dab0a3a005434e8565071e0ef454e8fef0ce2462a2b2c8190dce443464281f5152626d21dec39f0d1a1a5488083af0c2a1a9c54e83bd10790db62b28a56860f0bbc12d834d239a0a22014c029059e06fc30c835b06d902260448221839213c40a39149036215e20cbc19711721b5a044c6b5129e022437380150da21a745a98b631b56116c0838361060e0c34040889704420b5c0fa8b8108322dfc2c18e3681130ce44a7804b0dce1ad400a86d10db2215c40c87ef0112254c395883f045e181c302822112731e1c21f89b4907f03bc935472b8dce1ad4368872b045e180c49c8c568e5749ac5aa8361107e0c32044c6b5129e012c00a86d910ae1fbc19c86d10dee255c04480230e56032c529472b9bb20f461c68f1481131ad44a7804b002a1b6442b882f103202244aa893b221a1cac0fa88ef0ce1022635a894f0096005436c8857011225445b240898da2253c4ab86f706a21ad402580150db2215c3f7885506721b9c34e85d501d624ec1e8808892af094c93549558fde254e0758107067229442ea8a5292a32cf421e8b4e929f04244a784c71399253689a91fb071a20644018ef51299253e08486b5002a1b6442b880309d62c4c1c69181129b2c449098b4316fe2d948478b729277008c49cc897071d0a4e10e829288831b24220492984b6310247dc1f5043a443456c48c1954a0c12453ce2b02c50406089810118e522964498bf7003d02265298a4f01122942435c5252365097630a886b04ba065c77944b5938a2b5c5688adb15b2146425a47fb943e2b8a3f4cb3b07de2d423e7c607045d1efe3008bd08f771894115472b8c061caa3b4c60515dd1d5e3038605138d1cae76f8581230207d41c6828e847f0aac11f465b8c4a196a065c0cb043d02863e7894d0142254a394c9d912ca2d8c30391748b6722cc12d90e8877f3bbc3df911a852718741d5820b0b660efc14941038d2e040a338c0231321034635180d0891b39ec246431f85560c7a248c4e709210cae346832a88ab133c33840c181821152391c4cd19b91b5e0cb88fa8da718245f346cf813a31520cbc58b032d1a6602f8ac4830311940c0466d8d46443a31cc5191f0117ee373906c8a13133c28445e58d9a325a2e7c6e51f710a9630782a48193148c064418f8cda063a117c519045d0cc63028330829f1b9c0a745918a4646fa282c5150a09161e5248b988b0b147c39543838d8a0e0a2a0c35313890a3e14785fb0e5113e638f8c8e89873b7c40f867320cd12861e883c08937252c1ab89c485770aec4b4448993b20d5c4b243d18b020f42206cb8316b217545b443d188b63d2c5f843c193ae0d5c4b1433f92c20d5c4ea432792ea0d5c4f4429593c60d5c4b741eb8c3207aa040ce090101)) (q (ReplayFast.packedGroup 6 0x44341c681f5051e0c42083c04f0616013c1b583a9002a013c1c781070eae19140278ae2820f0054027810706d60e3c1df86e706be08747f0830d071a03ac20c8af70f8a2ba220ccfe1071a013c00a86e7159e2b443028508877f1b9c3688dab1fde49ac302822f0a121ac41c68a49210e490a1c7c107009e0e3c1dec3bd1f52126a1dec0cb00450e3e1b58107009e00543388ad707523fbc006838f1492210c42c90ca87532b5c2678ad0874b23cc52080d112950e7e040879c86d70dac0838015094e3fbc302839f098e0ecc1f5439f8da219141e6438f8da208a400684070f7629221b5c107009e484c149c49b05260c4652083551295041e0278107061748dc8024107809e00541858e63020d0c2e56b8acf15b211545684107809e1b9c00a869d15ae2b3c3e58ad91482041c4a583550fa62194424838d101220b456a83ef0de2379456990870ff5041e56b845515a2399c5699243099a2532027c10701de013a028c10f077d013e0288b8d06161064027810713c60c441b5896f052e2d6429080150d3a22a41718359173a2e84372843710360c140fa808120162e521b5c30b0072013a188c051171a041c18584190d6a00545c1836b16b2146426786d910ae008c14a831086d701445c6830b0832013c0838297821e024a027c051168e041c1858015009e0a5c5ac851f072a01f414a8de703ea0d8691d8e30809f1ad400a8b83009e398c5ac4311899e08bc36e8e6a86173824083421b8b3e19f423e410780a21f5a07dc4cb10fd036e22d86388193185c1b0405180a20b8c1ac80fb0192036a07dc25300a1024610e8107021603ec04883a91181041e10e861f0616041c34a92ca820f087418581d10d2a3d02059c521016503267048050812f14ac29d4051812e014400a80c904360c44083842d0da20ce4203838f079a26d449b87310a423ca4528410793221e6437386b5020e034c4bd820b1da90c4604b8311085a025c10d8039071d0c9e01c846a8623014473380c904361e6437386b5002a1b443388dab045e49aa10dc0970436098420286d1067224e210dc0970c3e01441ad80c90dce1ad400a86d10d3a0ce4203838f0b020f3410d862710f61c5418887a91e5249ac22e8a5484bb135c231836a823744641e640c9812e014400a80c9064e034c08d825d13221b9c35a86d1067236ac93587cf1369046e04b811b064f032404b861700a20054193810706c31374293857b0aaa073443381ca820f26447948106864f032404b8051002a399c04d8671020d03260648229801a170a0b2d1d514a90326028835b012e185c35a80150192059411484dd0af61c7c2aa81c5039a14c42a388cf0cce188c65f828b03ea0c9c368926b1c060e3c28989bc864f128c6e687131a4a21ea114c165002a014404b80c9020e1ad400a85592192133c36c83bd10ad041e37386b50da2041a0b2c0511e52025a064c6b51cce026c06441079b5649ac1c78603045d032603b86170da236ac935820b1c06117431c86d8813713741cf4097812e03bc0644097891a014404b80c9045201f41d289f508a21b9c00a869d0136212440e85bb0102059427e8b4313aa1cc45a6409b867e2a0c1f783c1067e20ec19387a5072a42ca03ec1c9020e0d847ab800f007601f404d8b0f0839123611480970192123452344fd8dce45445b98b9307fe2e2a0b2cb550fd22d7c3d08882819308a40b28051012e1374373869d06723fbc70189b5126e0fbc0648307871a0faa15cc3cd057224520b2c051012e05940e484dd10de166a0b2c16500a2399c1148015192618ec27e81e91b0611ac4978627072a1cc437189da82cb014404b84dd0ac208a400a830702ca0ce47f78e03136a24dc1f780670ba235c2183c9910dae2644268838d060d15863a78096874b11444bc42299c120e941148097002a1cac2b089790dce1ad434e800d0bb21efc19c883314be296c41285830c4a170410987c7844a0922395c229002a0e9436bcc930c77498c373869d06721eac5288a4f14b2206c8a843a59c120e92152cee101d60a921d2c6d70452025c47983a5094618741ad800d03ae084c01282f10c750e9600a85d907491b5e12985608b772d6c5c791511691158604b80510ac2167630e81c90b3745a407c81d68ac31b443c38097045200543a7838f074b1b4493583cd1c06101c1ca86270dc508a6114809700a213441c68e6708a200541d9830686db148c28a8966860f0ce47f7838f126e148c3e94229812e0144268838d0a4a399c22886a9002a23cc6e682290766128a15dd1d314bd08a619c84f914be059e57390b2812f00540b3809704520aec2fc8bbf060e0db45a08b530dce1a7410587ab1036454407791e686db059c3688307012e08a42fc80150576133c105883f23ce2a6c4de4307812e08a42fc805102ce0aec18386d11cc636aa183cbbf098e1b9c00a869d06721be442487710fc20c1c087853b1f861c345214307977e24dc52789b500ce0c1c1c683b30fa62962183c4c71f8603ac52a816d07de158420942bb93220aec2678e63078108a601180979c12059c105836d0bf2025c028801506723fbc8c68229043e0e3a114c7d314aa0e341f79087143a220a04bc36d02ce156426790c900a20d6c263918d012e3ed47e19169028a1c241d1865519f218d42dd81bf0521025e23184ab06b6) (q (ReplayFast.packedGroup 6 0xa265ef8c1f195232c40438c8a840b379c10282e31cae3b841ac828886d72adc5cf43678d3e3ada1afc86510921fd440e85a50cfa15fc23e8c108417082c5a5433f987230442648c7c86571694447857f19410c9e2ee8b98864b184c3068bda86270f0421e833e86230f042658488861719145c943098d661ac461943058afe1702173c4f7083d0a8615088568573183c37c420f841e279a0f8c1ab03e20a2684e825f051106ae1a681ab0511097e052825f03550a961ca91ff03750a5e1d883ea85270d1c1b881ab868e06ac1a6411b823628ec3048a2a851f2a8c8a4425d98de144c60f423f847e303c8e7425790920ad482f881d08e508fe60e91a7183108de0e6814682431b94213411f823e0482116c6e916f908a6304860f17b501ee03d828a81cf18243078b488167039c5fc85171315025e059809684431954258421d849a08fc1244183830621d2107c35712e5082e1ca8b5c83bf184430489e4833b1a7c47b4197814a026416a418f87ba0f8a0c4d2351ca6092a0c1c3670bc2178c648418181560f541f4417d8d221a5c0d98cc082cf0cac083416182c21834305860913e505860b08a290c262f220b0c60f0c2227da08fc11f18c614cc61d4121823e31fa08dc60d0c223262085ca3904ae1e042998c46820f319c234802a820702ec77240ef84fe0d3206fc6270c4a30ea069c0d301bd039e29085131329037e6178c890a7e039a069cc250242039a050c5830c562adc24b85be81370db459f851712c1025e49f89628123037c5a74081831e3b5203ec6b3099a3b52028cde3025e1b341748d231c7e08c43ae82a31401013e0278add00fa0204216805081030244027808111a5024604880ef00f9024602780d30142020403e80510122025c216869d0dce026c4e786f90ee220cc43b84dd0da249ac4a58787080e0f349168531148227142b981b50b21025e028807d085a0144050804f0122026c069807d0dce1b4415c4091809e034c03e8051002a040c216869d012e024441283110da2003420382291492084c36a85830c4a1f1c2e0410380a202842ce807c81a7014403e80a10c2a13740ef91bd0e3e1fda050c08100fa014402780a101a6057452240a181420204373804f002a034c1cf810309360a4c08d410381423ea403e40a18102013c36880a101a61dec93540d384420142050c05100fa10b405040c981d61cd2050c08100a21b9c02780150da2088418880a115a649ac35984cb1da902860278605159d026e2a08a40812f18043b4408180a2033403ec051009e020404b809b045a014404b8081009e026c31e80a1007201f2050c18911a5026e28786f30dee005434e84e7021e123c1c6809b033a3bd440d80930141026e2288182812f020402786d1012e026c93585131c05026e733894b0a463ca47f740978102014402786d1012e49ac29082211295025e50b894b0a2e380a040c04f15b20144083809b012e1b9c02780150c06160408187d3137a0e340fa88ef01a60584064816702160b5c0be8081165905f634e83251da9042e18283090e161c040858e1902fa172a0b3c9c916061cc457f4161937a07d43e9869d0c061b9c427858106be0c1416b8ad1051e11c436a877c81a70054081869d0c061b9c424881d012e013c069410380a2026c04b804f02c2040c704849a82c3013c00a8ad1159e0a9422e8ad4820f026c04b86e7009e005434e839f020e2c2457c898d08b6020436c8b1f10ae160c425831305ae083c3aa855d093608da083c09b012e041a08dced515a2132c5694107873e013c00a8ad115a61ca426591348207062401c409b81aa025c368926b00a2013c00a81031fde041c26e809b060e1f4a04dc0510a4e035402780150da20c44193809b0c3e01dc08d8406820f180c3738ad30d66132c76a82210621040e06a86d1072a1f4c18883cd0e9e059c20340d3959e4544568409780a2025c08784510bd5025e06a804f00a2285c188801507f61f4a048c6e7074a20ca028c04f0da2041c02880910d1e1434445875505ce065a048c107009e024404b82970751025e028804f012e0584185409781220144083804f002a025c087839f03020f0c4f78edf02061e52048c051020e013c368888b1b561474588894a80a3041c02780d3041601441d4810701a6082c048804f077a00544e286070c8a2b8a048c35f0121082e06986e7043a0974027820b0752020425a430b809e2b4212ec04f01a6087400a825c851f1b9c30189bd1daa07d4339830d01d612a212ecad115ae133c56c8de71dc207d447d80eb098508760698297020d082e011849a81a7041c02786e7002a1b44069821d1b56082c935825d04520a3c149c60713890a3e76a85090d620e345248589232108a636886e7045200342038a490c020e2212ec107087e19c210ec0d3009e1b9c00a86d101aa36ac9358603043a1f4c117838d0d621acc524908715a5087636880d324d6082c06a8107009e005410e88570db2432c33986b31492197c4ce8ad281a7041c02786e7002a1b4412e80d3051e36ac56986b3099a3b543038601080e08a44e2428f87720a4c449867084bb041c02786d11b560974266828e84bb03543018107009e1b9c00a830b0fa63b541c686b304ba2b4a185c107009e005410e88570db21acc147cf2915a5087641788190dea2b6433885811dea) (ReplayFast.packedGroup 6 0xdc05080af098a082613981bb8d3a22d44588a4f167a2d345a28b490dca18243148a35091a048483983bf03fa150c2a2862c8143013c0f68015009e378c08c80410d8d01fe17b819c802f005c2fc8de7002e01fc05081bb171213345b741bb809e01fc050860f037608b401b807d16dd06ee02780370c1e005c0508b630d66313476a40a1809e005c3e18de319f21954050816d8ec63e5c8c6810d079e237c068c8ad0055028600b807f0da2478c02780170f8606d43078037092e3eec5a98a5103fa126c4eb8a9316b501fe00b860f009e00dc372807f01a2013c057860f0d3a1b943d5881b1066013c01b8645014201f45b3900b064207f45b58a9313b1028600b860f009e00dc322869d0dca20cc43b88250d5e2d8c5c080a11705034652b807d14a501fe027801704ee005c027860f006e19143d1869d0dca1eac3f8881b106621dc420826f09ee094415081bb152605b200bc09b009e01fc00b81ed006e1a744ba80af0412298c30784c517362e945d086e701a21f4c427884110460aaa00bc07f009e00dc34e8017015e045e102860f006e09cc08b8a5116ae15fc2628b5b018e2d44374819d05ee1f5208bc60f0d3a125c2658a5312ca0a945b34017845a2d7c00b826f173501fe6f3807e81eb0e5423e407f8136013c07a80af006e07b426286e50c1e1a743d5881b0f5e191426385250aae045c1c684871356119404482c9081a24ac4f0807f13c90b264da8a5d0e62297a08bc7d320e22e5207ac04f0c1e25e401b80af022e0ba401b8645098e04bc7d5823706ca218c29880f4822f0b2426b40f5822e03d20f6c1ed09a10b2613086e50d3a183c419887710821764164816d916e22ec5ab816d16b50b26372860f0d3a1eac3f880170591135e027803712f2135c05782a18dca1a7412889d7002e2782128c6e50c1e1a743d587af09ee07f41508251033913de528801714b50a8637280f305422d5a26bc6e50c1e1a743d5881b006e258c49b892b072a43fa261c0670c4112d68928a52864321dc420832122c512a637287aa894f14c409044a189420d541a98934894325241ab89c282db1b94314916322fe47a47b083be80ff1a743728833108221943b7884f1bde18a48b18943054245fc8f483bf081e01fc0b6449b8d3a1e44280866f10210a962bf801701e60a920ddc4cf072a06ec4b4867d2389125e1ca842289133eec32281fd024511fe31485c088e32ac4544845514ed10c68f484971b9510360fe90ff033a0e3433f8d8713550ffe3298d1c87a313c40c042a58cf20a9218cc6ed0631006e00d84308637119418d43c7960a2c5a1dbc6e707fd0b36231847e857b1ba479c42ab8c16222204fc821013d07b60f687628543177c336423f840a3b9a0e8c69f0b2d06b629085a8833f117c282418b835a154a07fc02701fe0742091ca2313f6115450440e9940644e200ac04f002a02be11c8248802b005478a80151842013c35382ab0f8609242d7824d046a1a54346847105a900560278015015e423434a86931a42087a057c015004600540278529039202bc3f288e2817b0a8436c40af86ba0ba40a980f9024e37cc074407f833e02f2021c6d900f6215c42a8351105e37bc1e340158086005203dced50c8a08b200ac07f06b601fc0c580af002a013c4bc8273059a048c1e8908d0afa3c541db861d0d3a01ec126824f057a103426590c9047e1f9c2fd83bf182910368b7840d22861d445b58dcd0c4a45743ba440d951a2dac24d8b6887a31b6442b8855105e37bc2068ed507a21f9a166c0c500fd02be00a818b009e01fc06280af098e18740eb908d049a04d46ea82cd1b2a045e1e9811682472f343058601168d02be1748979015e048c3228b5f07a30f4421141238d3a048c865885710aa37bc7d583650942461c5ce918b169102be8a1875105763734057864d2331108e34e842310ae1b64337906488471fbc244440d86a20f1e37a91431b9a2a9c3a84299878e298a0d1ced50db21b9c42b8a5d0fde25bc755840c80ff013c253842300fe12a4025407f802a062c02784a7084627d44bb8991049a0aac03f87c304e61b640d18ed51a16215c666840f0531108e2538977009e062c00a8c5f184235f42c5838d076e12d413981a3098e00ac12681270a06364432a88d88347264436c88570fde108c0d18ed4884729c44db8dd90846259225ac68d0d2613840978e210f86280416088df0499129e0c584f1094e0aac0a485031fd60faa254c7c30557093412482ab1c25129e27886150e3e46f48688dfc82031a4c080905a8943048c300860b22fe2f6224dc627077d123634e86af20d5120e492852d143222cc0158483145d0a6634e88330c8a1b9c5ec41a38cf211dc3f340bd853202f209cc149028a068c09c44898f0620ca0a1c6550285062e0c5804e88e72ecc0338a0688af1acc22b4471813a27fa234c615121505062d8814088a32f2c62c83ef1929109e8e68156883b2d2c5cf83ef16f5106620c8bb10c26281220cc60d0c1627aa1eed25517ad0f0e1f7865887830f044ca851513010f06291851717810efe34e8844802f0e5400b43bd803a3cd21dccc3f1906132460b43a998e627c2192c32513f2182c51d426584ca12821d2cc05072a2f12102c2e30eaa08121cfcf750c0645aa1c7c7f116ba2ad423e43898f0a1eaa1b6c5930961))))) (q (q (q (ReplayFast.packedGroup 6 0x20543178857103203ec0558a51087a293a0e2c051192506ee74a80af23a21b1a06cd107102e37bc1918dba817b19f40fe82ff08f6275a04dc043006e026c73d8aab0096205400b89770db207d47dd831310ad026e05e81f5008620540258037013619c47dd409b806e02f40fa80430dee026a05ec0af04e6010c40a804b006e13dc36c8857103203ec05580bd09ae07a205ec03709ee012c0218815017a12cc3748319072a29ea055c2fb03fa06ec4eb409b902a012c04d85ed1f75026e40a804b09120b7435784f680a3398c028852509ce124400b80d902de079c04d84fb098a07140e6823d07a1026e02880430922005c4c88815006e068405580eb0135071e8e48a5c8137005c0fa8991102a1a7c04d923b0f5606743d7867f0afe0c0c52d40ab802e07d44d5809b06c101467318043006e205405581f500a1068e110814880a319c401185f900a23eea055c0430155068627586cb0d5208e474a91a905da0c7c709848081cf3cfc12540ab8046005a021c2050085025e12d90888087010c03ac6cb04720bb474a81bf015d01464de840c8087039c02183f901ce010c09784dd046e378c3e181c50342025c03a8050812f039c02187c3038a025c09784dd046e005c10182110155010e07385d901ce010c08bc4f106da21f204bc235058e092a021c0e7022e09cc01b82ab0d8e0e3404b80430491025e08b861f01ce13c41f490091c461b1c1c682ab04e600dc142824b0087124c112847f012e010a08bc0170422080c073811702df14940aa411f9bc605bc3e140e781ce071c0738277023e0b3c21d87c31bc6093406e8e351f39047e0738277041200dc073859504ee047c1088405025e138421d8de3092e0adc32381a28413138421d87c3092e09340b6c56d02d9068e1309145048209546748d091a2a0a6c21983fe82db23646da411f8b2a039c13b8037002e07d408f816d0db2215c40c87ef0412183c4c484fc823f131c6f1811900820faa073c0370816039c025811e81f7402c5a2887f16ad039e0d1840b009609cc01b86d910ae039c30f80770862182417b8377240e3f52073c273006e13dc07380fb09b1068e0d1840b009600dc08fc62f10ba21544138def059e09cc1258665044a188c1828b9b023e1c4a0d1c40b12f6012c13980370db2215c42e87ef088208b41ad861f03461d4415d865b22851106073848c88170e6c19b8017040608440aa87090dfe3f7c19b801703ea102c220407580ea0ec449140db81b61b6227ec5a70b461bcc33e857f08ee2eb20b6c6af0d6205b227bc6f70de61bb427e449584723b4444882eb0665124e2ca86090f11071e6f187c3020a05be0b781c1038e014215bc2c1079e0ada218cb8516b6036c5b542f784e6012c36c885710320bdc27b846085ef215c40c88550dda1a7c1bb851917022d8c2bf900b08b60bdc3be437790ae206427b8b5683ef1a7c5ab81f7169e15fc17b84311096124c24a83768863209443b843089fb012c05e44f7a40e441a26cc273006e012c52884d790fe293a18cc6e914d107de5ab8a35169d06ee76a8fbb05fe0c6207dc20504e600dc02586d910aa37bc42b87ef12a207dc07d91b705fa06ea0fbcb5716be2d6c0fb8b52892f1f0c24b89b911b2090a23fc09704e600dc34f84d7111a2a3c372857f220e41c440b82bb101a11fa26bc273006e2a3437280c705921d4417d8bec85931a7c3d590710fe22d9c4b68abd16ad07de0fb82c8845b25ec3048a5f12e22dac55e8b5a8413402c3a889871f7502ae26c80ab18ea151c1e982c523fa1a5c4574117840a25e401b822d022e0822116c8f3219203ec11644978d9a08146f182ed228912364bc801703ea09cc02585651f7511c62e38c4e873747ec275839b076a0e8c2338a19037e11b611885b2866f187c29583ad09d6024c243831b01fa1a4c34b8337037e08c412190130851110600b81f50bf200dc10489bd0c1e3eec206cb69099a2e0a205cdcd05761d4451a822c86c30e341b0439d9a66102a039c52f00e640ba11fc22308da08fa1ccc15306990e5e5a8851116a5048e091847106a61222164d0bb10ba1ccc413885710321abc2bf900b220e458c8e386290b8216fc7488ebd0ecd05b60b68bd285570eb4363407f80fe4282152c3ad09490a665c48b5f053217545b742a18a723e0a0b6cc7f08aa304a00bc015002e05b45a14251846239da0b6cde7002a005c51e896b0a7a2e34027869d015e2e2c5b983b71725005e027801706a205b479b88f282db005c1a8804f1e6e013c00b82e90dee0d4401b816d045a1acc07d914304a2156426691810db20e646e688551bde215c41784cd0a72023438b8e4f073a0d94807922084a3373401b80fb21921aa44c8852509f20aec8a185810c4e05940cfc53f033d03ee35980fa845b294c1aa896482db005c4c8816d0ab2450c54982bb1b9a48940b2416d802e264402780372286373426c816507de05b486486a90a4a134427c838d21660aea0b6c3ef072a0e5c37185f50a62188c220875081432cf45a68fbf1675005e6f3809b02da013c00b80af04e6028401b89611682293c59e8b45099a432c42b87ef157a2cec275822d1692182476a86e9167d08b612682cf1b6607f44ea416d8142005c02787c31bc633e432a816d01d602bc01b8b3b16822d1459f84cf0d621f32050c017009e) (ReplayFast.packedGroup 6 0x421c04f838d0086004401a859500ea46a4057811b063e0b540fa83eb098e01240c78053006a08145b68a6103421b9433d81ad136106868ef831680a7014c4a2418f806a2d7204fd1a1013d048e22d86bd0eb103a675d86d2813f00441028035013e4b045608ba300ea2e64369881f0fea033c072cb8716ba1bdc07280e91bb22a52072c2fd01a317545b6409f806a2e1c1028011024600d404f8b5d01ca182434f80d10122378c04d80eb041207d41af86770cf247fc2d240d18c1200d40c7833f01a21b94654418f8da6250c40f86e90cf21fd423b84c9184d05be34f8ac3067e04f2072c0350091027e03a91a9015e0c7c70981f501ca2d740248609040a1a7c04f87b5027a131c074814901d6495c18187f50cf6219209ec2570cee19e463885a48247004410280350b2a2b246438c1b0a3205bc091839f1bc603ac048809b0d3e1b6c10481f51af60d7a091c0351836321c28c859511ae0e7c01a8ac9024604f20b7c011006a306c6438519040a2b242ca80750246046c07288d7027b1a7c15a82ff04ad010e00880352342082c02140878dca18a402a4043806a468402180750022081409e8ac117462e645c380cf010d04f68d08011008601d409e803518ca053c0b0d23d1285053e01a8b98827b00d48d0822918ca08142ca812301a2131c46b8de307d6085c02041238dca32c207ec5390241021e5b68b5d010e2d2a074caaf1e9e2a1a068c69f10921eac40e87f101a21b4c07440d195923edc60d4043806a4684008820b008502f62ea8a12808700440688035040a46849608c650b2a048c34f80bd008602446f187c3013603ac32a923d092e05b4898835e80873194021833f11ae250c3728c471916132460f40bd898e1384021c0430dca0a24623404398ca1a7c02188490f5602f440e87f1017e1774074cc111f6e2afa068c595006a048c1028f87015e3a5496081f523a203941f584c704160342073cbdf072a307a068c0bd0dca33bc3dc8c8a817b319434f886504ae204c60f8c051766306c1508bea8023034400884e71b2e26ec05081cd219e34bc1f440a18256091a008c0d1002201bc086818f02dd01be27385251c1a123c2338465076a06fc23688468023034400884e708de024405e84e708de0244050401181a201bc086816f0462092c068803500de04340b7823105d603f40d580e70e5a124410292c10b2a046c273869f078248f407488491e7e0b5440e889100220aa444c81f3071a07d419540e784de3a5409e91a91e7e1252037c4e70a4a123c83f8e0d027a0ed4037823101ce2242068c1a101a203f4275814f059e09340dd81be829f05840d0833709d62f8401a822901a2043407e81ab14fe081456080750d3e0f2c91e884f1bde042c1ad8941049e053c6558ca123d232ba0d5c0910ec60f3c015418f84061f92068c1a102c201d427581450292049c67c86550c6a063c1d183b5037e03420d0c2a50341068e2768e1c834346b401a8161040a26442ca812314fe06840d1923d0d3e212440e84eb035613ac3f2877903770e8c1f541ab83ea0fac1c6832a834703f408684eb0d9602bc74a87ad00160faa0d0c4eb1bc605240a28cf90caa18d48d481a2831f122c1c283e280871a7c0219071146505861cd8022824705847fb886080871a7c0219071157d02f61d680bc820b1d9400540fb84724afa03cc03f0445010e30881c2806b081401a8d2b008603ec01a809100f2165402887c309c2195424b816d049a0a5c11140fb806a033e048809a815735fc1cb409b825e1b346f184e101f2041401582a3079e1302049cab10a322a2203cc043102a165401a8051025e00dc04880791322005c4bc81f504463eec263818c80f300d41fc8043102a00d4028803700f2324c0918043102a00dc3578645126607a46918455047202ac527409185d6094203cc12f00f2378c34486930d2e15a40828231115d01e609786cd098e13043e18de314020f3c08282c10f2501460f68276806b081403c8051008600dc187809b006a13140ef80bd071a024452d8a5314a2297c53180d9086a148449b409183be09cc04982e5151a024c37281f709962d9c4ec80d906a6024416440938db2215c40c87ef012502f6278852705ce0f8c37e886f2012172c2b88421077a282a01ac27300961b6442b88190fde200c07d8a5b14ae228452989b5113a0cec528857f0baa18443db80bd0b4200d41c981f90e4e033c76b8a5481f709cc02586d910ae1fbc34f80ab0dd618444eb89dd13c227642ea857f08b60be442540ab8db2215c40c80ab201616841068b57170219dc11740ab815607f461440bd9032441c2308fd48137010c11c83c9015e07d403c80510142012c01b862f10aa37bc42b881915563b7c2d0867d17422e0c04d8b68814346a418f84f1032a24b2049c0930b4d026e01b87170a720d943978456812702f42cf407980a20cb4021809b00a214ac2758093075a11bc18d8e85021a0bac1188891014203ec79f80790486078c214870b035503ee04e818e81430684057409b96220146021803700a2026c73d8979002e07d440a8aab01420c444de82da81433b7c14a8fba8137010c028809b0b2a028400b8f1d0d8d028601b80510136010c2ca81c5037609cc0e484f1029203ac3a7881501f60b945798a8d01421b940fb84cb072a03645b340fb84e6)) (q (ReplayFast.packedGroup 6 0x12c317812700fe191404081830d5e14e47df90fd245102063578b4f13ae2d5c45b88bb0a72415430992291c9e18c4319813480ff07a41a983e713b5015e03f8051009200dc8d0810100ae27a46c18ba50c1a02442708de301362e8404680eb12ea1b9c5af91e30101040628791b3019e25ea02bc0490d5e1b9403f8051006e038c08f86710c8a08bc263808d16b6015c5ab408d88c60ecc8d9875b1c9a457c386869503e101fe0288049006e1a7403f808d152e2b2c26684bf0c5e024c0a7408d80fe012402880e3006e023428e85190a3604140e3905514f224f40808a66811b1b94024805100fe047c0718273006e12fc025862f1daa0d4452982e9011a295203fc04900a2038c139803700fe27a45b78d83174a183426684bf05ba01ea03fc04900a2038c0b78519097e0b8403f8b4e82df1b94024805101c609cc01b84bf009605bc08f8ed482df012c31788551bde07a417e8fbf133d015e34e8056829f215c4e1860d1e8e20cc01184a0820b0ebc1d985ec81c71a9c3658e952202377411c858901c6005203fc4cd006e14e46f88629097e0e1a02bc64510660c82028c04900ae0414048812f00a2138404d807e820b004401b8b930c9623345b288c9099a14e4317885f102605bc5c988731be20a9c35789df024648a42b190030c2604d202bc049006e00442358b93171e1b9435789df0c1a08bc5aa807d029e015a03ec4eb0d963a5405791a9063e384c25281050291015e5c9846b00ae01f40b7c51d0a3628c44b58b11168501f6184807d0c1a184c462891d123630d464684cd10e637c49148e4f054e18c409ac193062901f637283090d3a3b54419807d186a0c846194057945228b45068f6b1449012602491a1170d01260248057027a03ee30a81611fba009e0eb8a730032009c09a8c770f86026c48f4049a342298402b86a3234204f430a831d03ae4b0425f812701f648f44f3818d009205bc6238c1f227613246ef418d8c0e2e7a0b7d23d106621dc5cc8b6d0a720daa02bc057234204ac35380fd8d9a1f0c048812f09c2378c04d8cf91c26093410c8a3705460f3c2bb81d31435015e8d0805714c1038e07d832f1346038c1944057827a06348d08b6d027a1a8c25f91a1258248f470b802300ae05bc19f84c9183e03f45d14101820241f20c6c6cb015e3a5411c82ed134505860b088f483072da430389d882df06845ae416d8d661ac46154161847208642f2414f802201445aa413da34204ae0088b90824711ac185411f8f323a2a089c4f101bb187c03b81cb10f9036689f823a81671ec4334405382260ed482d403b8d7214fc2898120806b1a7c30480fc80270c9c5d140118076004c3968205006a4b042ec8035040a004401d80130e5a2e645d185dd15821bd45d383fb01b1004600985950022010a01dc0130e5a004410280350d3e165427880431a56131406e803b0306014c08b86e50d8e0fa41b6838d201215e40da89a70a4203cc5cc85dd1886116c3b6847d00ca1fd443285ff1c4608a201dc0dd040a00440098595008634ac262872d006a02cc363838d023e048c372839f0075048e0b08cb0823f32a465286e50c1200ea059c4c50e5a1bcc2898c610d8e0e3412e80b301b231aa06ec01100261cb40c740d18c220342029cac90bba2afa021c4f101420814365826f00ea46a405786c7063e3c741d883d10ec208fa01dc69f20e22afc34f8e310f560bfc40d87f10435004e0088205006a010c7fb801325822b045ae8b87059e05e403a824d023e2e640fa857f00a60e341ca812b007629d2029c6f50b1e039201dc57f0dee1bbc17a8b4b16da0e5426481228027004410280130d9a04bc0488de30f86138404d8655092e05b4126818d01ba0b140d389a48027010c7fb8011006a00ec1678075049a07d40248b5d00a630c4645913b00260e3409583a4802731f42bf86e51862116c1b386030cca188c1dc801280a7014c1c68395169604ae87a86ff1a663c8a029c2cf009209340fa80530dd6180c33283b90c4632bc5db812b0afe04f4340801388ee1fb46f78012827b2ad43ac412b98720cfc05ec49f0eed014e34f813d09920cfc623857f0dca0d9a01dc0431fee00441028035031e053c01d8aaf18622884645861103fa1b9435c869f109220746188205155e320c0b78581071a06ac26383ea807700d40088043040a3fdc0c7814f007602f40298a60817b3fdc1c68395017a185c1ce83e52012107c21086ff11f2198416983c522a902f601a8b4a80a70814029857f109a1a7c05e86e5188e28fc26481fd027902f634f88490f5620743f880bd0b4900ee01a801100863fdc0c7814f0d3e165411c91a9015e3a540fa8829247a212440e816f072a2d2c1c683e507aa3274158812b00762a4495f416f8d3e223c1dc813c829f3fdc024409f859e08e42f282110489014e28c8a330c2205ba021c035013e014c1c68043040a468496088931581014e8d0805281a307f40ce4053813e0e347d0805280ff1cf410440538022014c1028035035a18240dd80d1155e31f461885dd08b61af4024923d0afe01fa068c1ad006a053c91e8205006a298428c86090d3e21943fa857f0bba067401a82ff01a106ee30480350d3e30145f58c110092307c07ec6bd0c5203f205ec1fd05fe02f20d6c035174506ae22d8c37062d014e8d0809f071a) (q (ReplayFast.packedGroup 6 0x2e62093d17d02c503462bf80d08247135437f86de823f145428540378c2200da07ac51f01e9046600883cc822f004482340e98d6203a208ac5131b0100a601280288037009400d411381b22b22086c0110b7104167bd854c8203134416640558dca015207fc58304f103f668f877281f7181483a40f9802236aa019c6a306a61834432402f805e00cc6b5403d807a2742077c47300ce43c202bc05701de15e202bc0ef0c2a1c7c8de846914fa112c157864911ea1624120814d00ae13c4147409181222932077c4f10c2a1c7c1ba86150e3e023433040e98d6e1af462340e580221e1a071c1e30cc5037e387868b068d00f601e8b2481b7004457040d98da2033a06ac36521c9033e0088406816b013c570409b8d62026a02cc1d500b101a605a874700d10336667870e8193174c2eb84491ecd028e29681150145031608882e306ba054c62980ef01fd02be008906080e7187c03988a48143117c31b409f8d72189c803409b8d7e1adc59c401785c6005a049c01124d502464af80f31601023638f85710ae607348e5870912160b2c57683e88103004406a407f802212d45b6407d905617a203dc0d9227e251a03ac45f0a7e0af2024c515009101be008804e80a300442c3404d8c120e22025c0e923d101262c086011bf20cc4402880710361f848ab864f0821010e3518355109100f60fe8205149900de0fe8f2c804f13b45f7899a802f0a4c15685c8802b11444d44011840a009c00885d9002a033c00b4015804e004454e802700220b3c00b812f0122027c2708de3049a010c08c8211228a31dc02490d704a9004600b8d2b004e00f400a803d006e005c00880910096378c3e1809b171e2dfc2518b43008606d45aa84cf0935012e00b8091007a00dc0138011101e01d46f187c3013609945c58b7f16aa03ac0da86b1099e1cd491484590f8100f60138017007a04bc30e821303ae13840bd824d00923652021c763079e1de201ec0111722137c00bc027002e176401e8027008600561098014808700f4008801716ca00dc5bf8027059e2e4c96b9054807b010c00b8027212e163478a8619059e1f441098291007a162c0158695048a077414e86931b220d1421f8cff0189010e00b8ff70255005e01380170426010c00ad05d0029010e01380430e5a005c30e800d097e13c421f8f1503ae2fec6ed838d022e049c91e8895158205143d580eb071d010e01380170c3a003410991a1097e10fc78a81d7002a0e3484b81271b222e8c5b683651bb631940218ba68093140c0a281a501f2073a021cbfb0dca2edc1fa804320d621dc3f780e480871ae438b917f1fe631ea00bc011172600440138049002e2d545b28b8f00861b9403a8b8b0c52014401b8b4307fa132c6f8853d0a6236ec4b5401780921494008872d004e010c1cd806f021a05541018017172101268d0804300222e3c5b28b7f17222d0c5b9844f006e1c8a021c027002246840218b650d8e0e341d6811317262e4401b896b16aa0134265919c8087009c03a861f0022010c03b8b1116ca2e2c5bf86bd027a00dc02580db16a9010e013807523420044132833716ca2e2c35e8b91006e25ac0258b5508b61cd40798a58804f009c6958027008613c426291a90142433c16981808087010c4fa802709e201ec02481c913060b7a024c049004e01ec0718043006e03342788273132225e403e82e50ba20054103869d2476213c6f7807f099618fc0c48b6901be0efc6e78d7704ce27a44f689db076e283a03fcb5f16ae2d448f4853f169d01f66878ed480f7010c01384f1009200dc0088b6516861acc03d849103922d540a484cb08b6147c064407b80222d0c008804912d6148c2358b8f006e1a745c981230dca132c4278b551bde01f45c5862922ee2dca021c02709e2012401b8011085a2e3c5b289df08d6183436383ad00f62d54021896b0996116c5c581c91b762e4c0a385310c5213ba03dc38d075a2d5426585210845015e46585ef117901260248d2b004d012602b80490c2a0dfc02484c5004d012602b86a700921b2c11c80af0b1204c2024c07f00f6009c02b872d17f64b04278842d064a01246218c1b19622f6c89d851f0dca1eac3f880810a52072428181d70dfa15d41e584a681032f6c60d851f1886116c8c180808093009c02b872d00f60f5c5b684f100922fec4f38b5d23be2e9c4b9845b0dca10dc3f88081860e11f203fc0270e5a298203dc057019a009a02bc02700a300442798b908093057444a40278022009c028804901f62dfa024c049004e00445bf84bf16a6012c5b1893300a202ac01b862f10ae1fbc30a81d7024e020400c86b3236e376428380eb071a1f6409f90d900f60e048fa405180a21a9c07e8051097e02ac0248051004e12fc0718037009624cc0b6811f00f50146013801116fd009e02880570c2a3f7403f8161004d01fe02880570c2a012401b807f03ae00640408273011a2a5c6c184cd097e049c3178b5f0126215c22d87ef08f211dc28380eb071a1f6409f90d900f60e044db408d8092014402b807f0c2a075c040803714a6287482a407f80a2015c30a8049006e01fc5b7831d03ae12fc2668b5f05ba18bc22d88570fde200c14c850719fe2df40a589ac80ff012402880570c2a192c18e81d7010212fc055807e81031a9c36582390b121d3203fc037097e) (ReplayFast.packedGroup 6 0x112c16a868704c22e6400986871976342468a8d0319ee040c2de873719b61e2c120800919aa016466f40138d4e1a940098b90815b02b426381270002011421586a507ca11341c680df0b6a042c6838cb91a0233d405d903881bf188c35286a9024e2a7c91e80ab0d4e1a6c3558b990c7e0b3c9608829021603a482f8121183d004e3528012815b049c000804521aa164c1f486a507aa0296224806f02160f2c6894045814e027405484f103020db48774001800213c461687610e0a1bec02289011a2d01163458707032e3cfc3a483468003011400040998d4a1aac0674045824e04fa000c06f0132327468b86a70d4a046c35592c10d5202ac09387050d161c1c37d869b0e06154c65c804500220fcc3f98ced01be274c3a490151a0e02b4668810303361cec0008121023102660088099014a1a2c38380f7034a32f41a440f7824e04ec09f86a70d161c1c35286a90d56050c03f802b01260464264806f0dca062c1a481511a22052c08682bf14c22b842cc80f682871a9435580f8827f1a94355813f01f10506037810a827f1a94355807f0a72046209dc099014a3ccc09f80eb06ca1aa435286ab00fe024c07c8fff023104ce35289e6824f3a04093412d8d4a18fc1e58d14824f04b409986a50d5601bc5cc81270232033c314863f1a2904ce35286ab00de2e6409385dd019d04b635386a50d5600aa094c449158d049e2708127135e3272093c6850259048e418811788ba0f6a07bcbfb16da477c22d903b0d0503862bf82d90d0607443ea87f50602175206dc2f1043d021e2218162806b004456880db16b60814528809316be3e1c26f84f309ea2d5c5a780ab16a61b84346808716aa36a417d8034810f13cc5a984df169e08143d380db16b6020484b8b3b083207a404340db895e034a005c3ab0ef216342d5800b0b59034e1028092800300040d440cb80021d4a04ac0010129025e03780da81030ebc8c8868d0dc1018e2578b7880c30e34791405f94ea251c03389c080bb180419a40018002081445040018002004419c88aa80032394031809700020204030888706ae238402f805d02be068c46d88d10c52230c28b8a8b02d622fc0758122812f238402f876b1cba137c27988bf118e3b5c461406380be018c04b876b1cba398c45d8f631185025e04b88c709e6238204bc8e101020184443835700be017428e80968003000402f805d110222842f988ba80c3239406588c700be018c03088351012230c7b1892111c21c7445d86df117d018646a88e100c601842fe86c311a1032e000888100be018c065835511ca230c4508919100e20b446a806300c23f5c2fe88cd21462342065c8e5019645b41ad851d00be018c02e88a111861a8c48c880b10121dc443285f31176235447080631ab6181446d82271169032e28e88e100be018c02e88e5118624644058771012f05ac0758e6e81131a7c15c408180022202039c4e508e1000647084f30046020400f807322520002039c1510382346a000c00101020d8c1c5801f0a5e017c02e806100e6351c6a78d1b030e09643af8e431aa2352c008837113a604ec6a491151a8a1c4424e890480e702040398345215a020e00887f280e7025c0a980730103000402e806301060204298808901c222d46b6844f11b502267148ff48103020c031805d000235bc0308d5d0d320d146b38089095a020447287111ae6138c31f40898106018c02e80011ade1a640b980cb1aa5020606980890102231a041ce7122fa10040b183830105032e031805d1ada156c4634083918e020c45a4001800201dc07b871b097a239406588b5022e183c4664117822e2332065c71b0c3201dc02f806300c2032c0938da304fa19aa08bc0ab00be018c02e8117120e2d4c7b1839511cd045e461805f00c6017448c88070fc210541ca88ba8113017c0318917121a23c4044890f002a1f748da88fc8103018c04088e91ab623b2000c0010e3603de03b806300ba231c07b87dd11b6171445a40f79186397402f806312322392040c05f00c601742e280810fba303448440e180be23ac4888913122e0384483408b802a2d4a044c05f00c60174493890d120a17147b78ed68107239446d806300ba171404087dd1cba240a004c0110f2d00060b8817502ee01dc1b186a502b21c3c143800109d202ac18681bc80030a0c000800901560cf40de40099532123a000c06300c2369c6e48001037a157c4758515120d000603180611b12020c004800101160bcc07b408180c6017403085c51f3e3e92015c081022e2ae200cc4d31ef50056252814d0746118c255835b12520e8c231833307461ffc00a814d0746399c2698709090a051c094814302520d6c23184ab1e52134c47f81330282345c1484015829a0e8c1d9838d08c612ac73384d31e5200441ad86a903ea23fc620814b235e078c140827b04b202240159081108e055409980190bf21bfc35686c52476013c5cc814f07ba456c1e98a4b002a15fc1b382051581053e5cc85311d9e199c8a083cb002a0fc42bf84750b4904d65878836805704d4015414d89a605340d28198829b118c25583a300220d6c0a680250b6e21c20a6c463095608520a3c3a1076a00aa0a2c097004504f61cf8ddb241a385a09ac1e503c6109c7254019804a006472a8c6c826307f4059412f8a1e121c055412b8bc6)))) (q (q (ReplayFast.packedGroup 6 0xb5c1748925059e0a34032806100520f640be87188053004c0a0815502ee173a003c01300d60f7c01580050bb207d4055800106b60d941a6814b0052001c44d80dc80531eb40148072800f004c0a08109000e04ca030c581019a039c1e1401786b6005c09a4005840a176401880051a360d0c057400580261ba42ec80ab028601ac1ef802b0c06160400281f5059e23e433286ff228e0d9c0b18060800b0d6c00082cf0f3d0006167820500d60d1412785d900620f7c0158ec50c0616040008d1b0291000603583df005616043018ec5049e17640008147028606040354001868a0d6c0188619000209fc8dd8184800305e403583df00560d0412d824f0bb20d6c1b2807d000a0dbc0d781b3048a0d3c000801302ca05dc0a092d70b021d2c28280cc800b0acc0024031834a020c01881a50c320d6c04681cf01860a3412783450682060c0088cd2830701ac1ef802b0b02180c7628149828605240c0d2d70bf50236451808c815f0d6c043801e811b02bc3c940318e3e1864018856b0ade0234333417580f2004c22f817480fb1864296801500fa01dc2a5842480fb0054008817700d60f7c01585811d8a037408380f5016a04a403e851b05b2004c0b7807482f700340b9406f8a7e48cc400919e809f01bc027404b80de012a02fc06f00bd0246037809082ef01bc1f9417580de48fa09ec06f027900f6037803c82e701bc5cc40e780de039a03dc06f00f505c603783dc82df01bc20e416d80de0e920b5c06f0781059e037820e82cb01bc54f416180de0c920afc06f10510576037886082b301bc8ef415580de09a20a9c06f2581053e037923c829b01bc72f414980de36120a3c06f14fd050e0378ac0827f01bc1cf413b80de2372099c06f17d504b60378c42825701bc618412980de2e1a093c06f174504760378bb2823701bc578410d80de27e2085c06f14e904260378bb8820f01bc5a5410380de2f6a07bc06f178903d60378a6081e301bc58040ef80de2882074c06f13cd03860378a3e81bf01bc64340dd80de2e9a06cc06f196103360378bde818f01bc62340c180de322a05fc06f167102f60378c1e817701bc56640b980de2cd2056c06f12e502960378c1a807300e486f802a81031a8c3a1838d003501ae0378b9e80a30e9c040404f966a2cc49128af080970bcc02584910125012e278804f01ba0bcc02781190a5201ac067802b039203941ca887d0a62012c02880ad1d020292056c87d03920044056404f809e00ac27882f3177a02e2027c5ff009e046a05cc0b90392052205cc0130212024c07581190dca1a7c22e85130f561fc407a803901c902b62a4828e814b00448a440858dca126477e81208057081401540818776120a03fc35b0109009e03c84f300f22d8c03f80ab0a3a009c4b2407f80f201fc0088ad300f202945b786bb00fa2dac5b1820514a61a8c2ee862916ca363c27a868d0102425c4fa89d906a631a409040a596c602945b3807d16d62dbc2a58c690c5218fc6f040a59f0e01e203fcf8716cd01f62578079840a01fa000c00102cd01ce000810680d7000427c40698002076a031c0010975017600084b880b700040f7405980023a0a027c001142100c60008c8e802700c426f803100260f1c5be8b61006a1ae402780ab16e214e426480590eee02f443c838d09ea1ff407883e080b300c42578b7916fa189c5bb40138062004c27f820500222dcc52a803100c600c427a8b6116fa2dc435c8ad50d3e1b940098e1d004e2dd401a80c701560382029c05300e5004e009804f840a13cc0864013806212bc5b88b7712ce14740188013009e1a8c5bc805d10ee2df407684df16c1013e1028a5480630814086401b81e60c0c0fa81d900360872017c395023a03d2009c20502c9001e1ca8eda800b00441b84001800a000489340058002092c003800500221e5c00980010e0e1c0c145804f0265004e00380050022013c3cb80010d4a18fc009400780220784002868b0e0e0d3a002c05919760004889800504c201f402c8d09005e34542e68cf707ca16d477287370e721f243a2902d10b6340c1b98007083601ac665402f8536194c02d82c2800b08cc11c807d00b21c1435387070df61a9435487030d56029400285cd1a12345414d84330ca600c466a8fdb04ea01e40178cf1199610a40668dc3081e01a406c80ee806332cc01886a50d56194c089829b0d4e1aa46e18f5904da09c40fe8741193230243f58851045e0302002c001014a444c119807d00b216d435386ab1a1233dc34383e5085e188c1c68fdb1eaa33540188f590e6e1ce43e4877f205a340c20d8e5319be00143c78adf0401029602c8cba8133036405f407d80b2000467440598132000402c8ce70c9e33ac2e6800100b232d467383e519c610bc05d85b5245e3b941b9800706f21ce467287450836330c035c0010d4e1aa43558233049a3f6c8e88261080a01aa02cc5b500021a9c35486ab00b2444c03e86510cae34342e68cf307ca08cc1268fdb04c202e439b87390f921d148168cfb06fa106c8e88853198901f602c85b50d5602e406c807d0e7d016665b8657013101162ee812a80270f2c6758cd704c63382004c06f0795000609386a50002011400483d50252111c052400980de000437d8703001211143308687002604b2004c001013a02a435280ad0d9e) (q (ReplayFast.packedGroup 6 0x13740fe802b085a0bcc03d830303fa00ac07285d100ce164400d8003036a140c7f54025815a0bcc03d80b505b2183435182f3000e024c08c80f30dca12a43d7830303ea07f4015808120ba039200cc67f05ae19d416c8029017d005610280f480170d641718e490016097c0ab400b804a0bbc72581e3248d001600a84d3000a002c1d9875b23663dcc16886150dfe1c34047858b0b1a00fc07180190202310200cc0d70751002e135801902e60814733811900320a9400a815d00561a7c1028063000e1b944278def001614c455b806a801700140088019002a08140318007054a0574015869f013603d43728d9722b2002c38486ff002614d494581208017006400a806300561a7c152815d0f56206c911838d006e03a2002c015054a00640b0805301d60014268886b071a00ac7408173040a018c02e80590922001a002ce8100a6134c00291b30e12023c0054005840a006400a80631d8a00ac0b9805301d60a940b084d30022118c030805d071a04bc3d5804d0f5e001404c811324f602e2002c16102e600ac031805d1d8a21243998045000a08ac31480e101a202ea031c00f00f5018600c802b02e6014c0758015054a058402e80591cce001a02ec6e50cf6038406c81310175014e00c8015054a058426984630eb63f0c2ed802b071a001c00986e9040a01ec029817300b315fc1b389430131014e269846320fe420409281b10b261542028c709008f037400986e9008e034c28986a100120144029884f104637bc035804f00221174007835d00b2049c05a86bb1fe60d9402e81730b121b2403083471ca60322030c00f0026011c0698513009e004403580510012008c02986e90d42213c6f7805906ba117441180b500ba05cc36481270bce14c434b82f110d20f648ee405da4220b5c7564059824e027c03c40538012094c0a9404f80120162023c047001e04dc2488720801f013c129800e80a3002403f815e80731bf40048038809f0024011404d81be03bc52b81fd0099012600480e8803b009c03a810707de117c05a812905b21b0429982bc802f160430186e70d3e1eac85783ef001b046c0508108801301ac00b801d068a0d9400981510296002401580110fe642b40068049002a05dc08383ef01ba189c7f98e970de101262c086030092041c31383ef15fa00d2006c00d00d2049a00ec00d009e007422c8452803b0034027835d003a0d1c844869700a500760068015002e004c0a58069001200ac127806b027e1604028801d106a20b4404887b1bf20424066809f0205014612d861f00ee014470c404f80260034034800900d604fc02780090056160400b80130296003403480d300c20cc457e810707da007a027c45d0069012e1ed811a80631ba40bb883908be009a00bc00d0392005a00ec5f701f6020a00bc35d001a14a40c2800d0012005c171800e802f00240068e3f04fe3cf4007c04b01e90036009800d003a0374004802b06ba01ac0078001229600c400b83ef020d005e8a580f50696093c8728581244202d40918034801f049c325806301ba0074004802b00ea01ac313801701ee0fbc03286f1110604ac418801510361fc40b68b531ac204540fa80eb0602003c07a401780d6189c004802b0b021a7c1ae8535244a005c0848015023a1174027824f0e4a056c06a811a809f14d4325834b069a0d9416b82e90b9e1aec0274017a44a192c372845f0d72005c43b882f109601b43ba401d825200740a580dd001200ac34f801100ba03d4035858100e6018e390806280e701ac2888535009e1aec16c8073244a189c2f38a8b10ee0424401801525c60472039c10307de0af4039845d025a0054052405d802200740a580dd00ba144429a806b009e023443b880325c63b5c0458086811b14d42f38126803b052c00e8107003a01d400080dd001200ac1ae806b0b02022c4028807105a03ec12785c9068e03d401882e901a6045c05a408b87de24647e692dd011604aa024c0cd017a039c024400d80c600743904009801a0022030c1270c4e0372004c01307be3ea407a806b241a01fc0b98009020e160c35180dd033e018401a8015004d021e0848015023901fe2ff813d07be016202ec61f0a5e01dc0888c5300fe229200ec05d0a5e1c6c0008145003a031408888a4803b017438d8001028a0d8c00f8087114e0bc400e88a4800b0434081800502160d4c00880b305b2046a041c1030c4e033203ec14d018214cc06340758a22145407b404988ba0122039c6b900e900be307802e80e32f84082404d8d3e013201dc6a1007501961f7853f01f901862c186b70dca03fc1f7845d10622bf48f78fa6806301a403e40298eea40447f9401782060334076806a800f05ac15280350a4202b2002c10b03fa0432000c005054a004400283df00561a7c2ec80070002050403e814302e90006003800507be00ac03580010bb20d6c30c82e31bce005c051834d03ea0e3400981410296223c76d881701ee289c0844007802a0016000835b0c3249a4102800506ca0f7c0b8800702e601ac08c816f1f4d001e1ad8001000a08140fa806b07be01840328029068605e40034029800a08140fa806b07be018400080311c7e00a4038817e80cb0bc41cc4061805603940a18585012500a6009806b040a0f7c015858106b617640fa8bfb000a02ac00083650c32) (ReplayFast.packedGroup 5 0x9c29c869f0dca159c0db813b0372015435c886d054e019c43287e3082610e404a87bd01961f6c20b839101121e6c26183f708be005416c8368802f1a7c3d587af09ce38347fc80eb071a00bc18140158c221a7c042806a80130a94001c01b024e01ac06982050012006c0a1801701ba006400180270c4e00ec00940098036005417980cf002a0bcc08c806b0012000c0238039020e009c00ec0650025006e06e86e5040a03d401a801b002e00040a98003004e116c00e805701562214094401d802e00ac0078033012d006e00d800101d1006e00e80510035007610280f506a6098406e86e5006a2fec00b800702b221943fa8003004e17541fd812880370d74027800f0dfa12da00bc0170056180c035401780d6181c00b83df01d1005e093860100d500060098011040a00040a5801b005601ac301814f00320024003835b01ea050c00b801d00b6456408c8535005a024a00ec5810c061a7c3d58119003a1174049401d8a6e012a00bc0f5003600ac035858100321a7c1ad800503d60a9400e400180d60064000801b00560024003835b229643941a580f50286093c0118005054a005a011c0190012001c00d802b00d6180c000914b01ea050c1ad834905ae1a7c0a786f90f6a0b3c0ac913106050066008806b024e008c002801b0056160409f814f0d3e0024003835b040a03d40a180ad0086213c3d5882d1bde006401880128047008c00482050285008e0088127003600ac0358581027e053c34f8009000e0d6c1308849109e1eac37c882d0e6637bc3d787f10ee2037431387751106093c10280f5015a00d400c80f3060607fc0fd802306ca0d2c0a5829f02d2190c0c880b102761e34204865c80471a7c8218d3702e619cc0bb899d08f9006e00d8fa901e9006e00882f307be006c06d8022803701ac00d80f48047053c0358009028603d4351800706b620cc427887710460464908817a803718042014003802a001417980930006003c023804906a61a8c0118709002601ac373861b0dfa01fc2898865101213740e485750a62047c08340038006006c014802480670b64179807b0d46001c37287ab01d205643d79098805313740ca40258006006c02b802b00220054179807b000e00140ae81070052024407880bf007a0e543728025005f19fc1b3402985b20bcc03d800701d2056401a81fd004b0e5418192670f661fd4017401b802202d400a82f302321aec07c80e9000a024c16c807b0d46001c009845d0a6a01ac30380848007049c00880e9002a0bcc08c8005002a0bcc01280f9015a02d430686a305e601ec00386e500661dbc25487af000a0b640ac80350606))) (q (ReplayFast.packedGroup 3 0x15c03e854b0d46042c05d805f001633248548fae8017000c002800700ae01f40b991e500d500263748003000a01ac3b985f100220032003c001001e081401580dd0012041c00580e902ce03d401581fd000602b40038009020e183c06e86e50d3e02dc127801700560024083860f01ba1b9434f8007109e39740018005004e1a5c00984db0a7e4aac8cf400b82ce02b400380e90c1e1b940018005004e1a7c09480550c46002c2278127002a03d40fe929f1a7d005600186e5109e3974002802700de004a005c0ad00061a7c0b386e5000e13ac0748417071a005407a854f021e0084233800a802b04a43078003000a) (q (ReplayFast.packedGroup 2 0x7c79080410271000e0028a17096202740538070800300041028003000e0a94083400781ea03a40018005004e001c202861301ba002c09b80090025002e035812700060014013801d01b90026003805700ea054c374800b109e39746f787ab00060014003805700fa01d48b080091541002e0018005000e) (ReplayFast.packedGroup 1 0x880050002068c2768002800b000425784df000213d47c38d8f07d21a341f584b120120dec054809d014e190403882d5212e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35761 : (runProg 6 (evenMask 217) (s35761,get4 s35761 0) p35761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),Z5272,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5770 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u62 Z2774 62)⟩,⟨⟨(R Z298 u69 69),(R (R Z4071 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1109,Z5377,Z1109,Z1109⟩,⟨Z2171,(R Z5847 u117 117),Z2171,Z2171⟩,(R u57 Z2947 57)⟩,⟨⟨Z473,(R Z4606 u117 117),Z473,Z473⟩,⟨Z1305,Z5471,Z1305,Z1305⟩,⟨Z2310,Z6662,Z2310,Z2310⟩,(R u126 Z3203 126)⟩,⟨⟨Z700,Z5010,Z700,Z700⟩,⟨(R u65 Z1695 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7087,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z5296,Z910,Z910⟩,⟨(R Z1972 u104 104),(R Z5790 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 Z328 71),(R (R Z4263 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5394 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R Z5864 u117 117),Z2212,Z2212⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z517 u12 12),(R Z4711 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1379,(R Z5495 u117 117),Z1379,Z1379⟩,⟨(R u62 Z2367 62),(R Z6866 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z5043 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1739 100),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2582,Z7287,Z2582,Z2582⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),(R (R Z5314 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2016 71),(R (R Z5813 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5411 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2239,Z6031,Z2239,Z2239⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4945,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u93 Z1484 93),(R (R Z5601 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2415,(R Z6899 u116 116),Z2415,Z2415⟩,Z3359⟩,⟨⟨(R u76 Z785 76),Z5206,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1763,(R Z5730 u109 109),Z1763,Z1763⟩,⟨Z2635,(R Z7630 u116 116),Z2635,Z2635⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5350 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z5830 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u65 Z427 65),(R (R Z4463 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6490,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z658,(R (R Z4980 u32 32) u96 96),Z658,Z658⟩,⟨(R u126 Z1545 126),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2472,Z6981,Z2472,Z2472⟩,Z3441⟩,⟨⟨(R u65 Z840 65),(R (R Z5242 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5754,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2671,(R Z7852 u116 116),Z2671,Z2671⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,(R Z5276 u127 127),Z895,Z895⟩,⟨Z1928,Z5776,Z1928,Z1928⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z306 7),Z4211,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5381 u127 127),Z1121,Z1121⟩,⟨Z2185,(R Z5851 u127 127),Z2185,Z2185⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z479 76),(R (R Z4635 u109 109) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1338 u92 92),Z5475,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2319,(R (R Z6682 u104 104) u116 116),Z2319,Z2319⟩,(R u126 Z3207 126)⟩,⟨⟨Z704,Z5018,Z704,Z704⟩,⟨(R u65 Z1703 65),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z7112,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5300,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u104 104),Z5796,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2830⟩,⟨⟨(R u71 Z332 71),(R (R Z4318 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,(R Z5868 u127 127),Z2222,Z2222⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z523 76),Z4922,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1386,(R Z5499 u117 117),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z6886,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3321⟩,⟨⟨(R u71 Z742 71),(R Z5051 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z5709 u109 109),Z1744,Z1744⟩,⟨Z2596,Z7506,Z2596,Z2596⟩,Z3559⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5321,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u71 Z2022 71),(R Z5817 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4445 u32 32) u96 96),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1212,Z5415,Z1212,Z1212⟩,⟨Z2243,Z6089,Z2243,Z2243⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),(R Z4951 u127 127),(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5605 u32 32) u96 96),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2434,Z6923,Z2434,Z2434⟩,Z3382⟩,⟨⟨(R u76 Z797 76),Z5212,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1789 u36 36),Z5740,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,Z7674,Z2656,Z2656⟩,Z3642⟩⟩,⟨⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1081,(R Z5365 u109 109),Z1081,Z1081⟩,⟨(R u121 Z2123 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z436,(R Z4523 u109 109),Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5457,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u100 Z2282 100),(R Z6526 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z675,(R (R Z4984 u32 32) u96 96),Z675,Z675⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R Z2480 u64 64),Z7010,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3447⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z5758,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,(R (R Z2691 u20 20) u36 36),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R Z5281 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1945,Z5781,Z1945,Z1945⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z315 7),Z4226,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R Z5386 u117 117),Z1128,Z1128⟩,⟨Z2189,(R Z5856 u127 127),Z2189,Z2189⟩,(R u121 Z2957 121)⟩,⟨⟨Z483,(R Z4659 u117 117),Z483,Z483⟩,⟨(R u28 Z1342 28),(R Z5480 u127 127),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u62 Z2351 62),(R Z6702 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3231⟩,⟨⟨(R u7 Z713 7),(R (R Z5032 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,(R (R Z5641 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u121 Z2548 121),Z7157,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5304,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),Z5800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2842⟩,⟨⟨(R u7 Z336 7),(R (R Z4425 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5402 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,(R Z5872 u127 127),Z2230,Z2230⟩,(R u57 Z3020 57)⟩,⟨⟨Z531,Z4934,Z531,Z531⟩,⟨(R Z1390 u92 92),(R Z5504 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3326⟩,⟨⟨(R u71 Z749 71),(R Z5056 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1751 100),Z5714,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2611,Z7553,Z2611,Z2611⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R Z5342 u32 32) u96 96),Z1027,Z1027⟩,⟨(R Z2052 u36 36),(R Z5821 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2885⟩,⟨⟨(R u1 Z395 1),(R (R Z4451 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1224,(R (R Z5433 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2269,Z6222,Z2269,Z2269⟩,Z3071⟩,⟨⟨(R u93 Z628 93),Z4957,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1500,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1500,Z1500⟩,⟨(R (R Z2451 u109 109) u127 127),Z6931,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3388⟩,⟨⟨Z811,Z5220,Z811,Z811⟩,⟨(R u100 Z1794 100),Z5745,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2660 u116 116),Z7729,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3649⟩⟩,⟨⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1089,(R Z5369 u117 117),Z1089,Z1089⟩,⟨Z2138,Z5838,Z2138,Z2138⟩,(R u57 Z2939 57)⟩,⟨⟨Z458,(R Z4551 u127 127),Z458,Z458⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5462,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6622 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u62 Z3190 62)⟩,⟨⟨Z680,(R (R Z4988 u32 32) u96 96),Z680,Z680⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2501 u104 104),(R Z7025 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3458⟩,⟨⟨(R u65 Z856 65),Z5261,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5762 u109 109),Z1885,Z1885⟩,Z2731,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5290 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1955,(R (R Z5785 u117 117) u127 127),Z1955,Z1955⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z320 71),Z4243,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5390 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z5860,Z2196,Z2196⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z491,(R Z4679 u117 117),Z491,Z491⟩,⟨(R u28 Z1347 28),Z5488,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2360 62),(R Z6719 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z720 7),Z5037,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,(R (R Z5645 u32 32) u96 96),Z1731,Z1731⟩,⟨Z2563,Z7171,Z2563,Z2563⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R (R Z5309 u117 117) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2850⟩,⟨⟨(R u7 Z340 7),(R (R Z4430 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5406,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,(R Z6018 u68 68),Z2235,Z2235⟩,(R u57 Z3030 57)⟩,⟨⟨Z545,Z4941,Z545,Z545⟩,⟨(R u28 Z1398 28),(R Z5508 u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2407,Z6895,Z2407,Z2407⟩,Z3352⟩,⟨⟨Z773,Z5198,Z773,Z773⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨Z2620,(R Z7603 u116 116),Z2620,Z2620⟩,Z3585⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3860,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u93 Z1051 93),(R (R Z5346 u32 32) u96 96),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,(R Z5826 u109 109),Z2083,Z2083⟩,(R Z2899 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4458 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2273 100),Z6422,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3092 u64 64)⟩,⟨⟨Z652,Z4961,Z652,Z652⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2459,Z6965,Z2459,Z2459⟩,Z3425⟩,⟨⟨(R u1 Z825 1),(R (R Z5238 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1805,(R (R Z5749 u117 117) u127 127),Z1805,Z1805⟩,⟨(R Z2664 u116 116),Z7831,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3883,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1102,Z5373,Z1102,Z1102⟩,⟨Z2159,(R Z5842 u127 127),Z2159,Z2159⟩,(R u57 Z2943 57)⟩,⟨⟨(R u76 Z467 76),Z4579,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1291 28),Z5467,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2297,Z6650,Z2297,Z2297⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z689,(R Z5004 u109 109),Z689,Z689⟩,⟨(R u1 Z1672 1),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u104 104),Z7052,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3472⟩,⟨⟨Z871,Z5266,Z871,Z871⟩,⟨Z1898,(R Z5766 u109 109),Z1898,Z1898⟩,Z2743,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z5273 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5771,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u62 Z2777 62)⟩,⟨⟨(R u7 Z302 7),(R Z4107 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,(R Z5378 u117 117),Z1112,Z1112⟩,⟨Z2177,(R Z5848 u117 117),Z2177,Z2177⟩,(R u57 Z2948 57)⟩,⟨⟨Z476,(R Z4607 u117 117),Z476,Z476⟩,⟨Z1313,(R Z5472 u127 127),Z1313,Z1313⟩,⟨Z2313,(R Z6666 u116 116),Z2313,Z2313⟩,(R u126 Z3204 126)⟩,⟨⟨Z701,Z5014,Z701,Z701⟩,⟨(R u65 Z1698 65),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z7088,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5297 u127 127),Z915,Z915⟩,⟨(R Z1973 u104 104),(R Z5791 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2825⟩,⟨⟨(R u71 Z329 71),(R Z4299 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5395 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,(R (R Z5865 u117 117) u127 127),Z2213,Z2213⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z518 u12 12),(R Z4715 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨(R u62 Z2368 62),(R Z6878 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3317⟩,⟨⟨(R u71 Z736 71),Z5044,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1740 100),(R (R Z5650 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2584,Z7337,Z2584,Z2584⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5316,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨(R u71 Z2018 71),Z5814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R Z5412 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4946,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u93 Z1485 93),(R (R Z5602 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2418,Z6900,Z2418,Z2418⟩,Z3372⟩,⟨⟨Z788,(R Z5207 u127 127),Z788,Z788⟩,⟨Z1765,(R Z5734 u117 117),Z1765,Z1765⟩,⟨Z2651,Z7631,Z2651,Z2651⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u76 Z2278 76),Z6506,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z660,(R (R Z4981 u32 32) u96 96),Z660,Z660⟩,⟨(R u126 Z1546 126),(R (R Z5618 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2475 u64 64),Z6986,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3443⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z5755,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,Z2677,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5278,Z897,Z897⟩,⟨Z1931,(R Z5778 u127 127),Z1931,Z1931⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z308 7),Z4214,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1124,(R Z5382 u109 109),Z1124,Z1124⟩,⟨Z2186,(R Z5852 u127 127),Z2186,Z2186⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z480 76),(R Z4639 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1339,Z5476,Z1339,Z1339⟩,⟨Z2320,(R (R Z6683 u104 104) u116 116),Z2320,Z2320⟩,(R u126 Z3208 126)⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z7137,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3517⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3799,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z941 u20 20),Z5301,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z5797,Z1977,Z1977⟩,Z2836⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4319 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1161 71),(R Z5399 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,(R Z5869 u117 117),Z2224,Z2224⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z525 76),(R (R Z4924 u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,Z5500,Z1387,Z1387⟩,⟨(R u126 Z2391 126),Z6887,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3322⟩,⟨⟨(R u71 Z745 71),(R Z5052 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,⟨(R Z2607 u116 116),Z7508,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5324,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5818 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2878⟩,⟨⟨Z387,(R (R Z4446 u32 32) u96 96),Z387,Z387⟩,⟨(R u84 Z1215 84),(R Z5416 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2245,(R Z6094 u116 116),Z2245,Z2245⟩,(R u121 Z3059 121)⟩,⟨⟨Z599,(R (R Z4953 u32 32) u96 96),Z599,Z599⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5606 u32 32) u96 96),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6925,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3384⟩,⟨⟨Z799,Z5216,Z799,Z799⟩,⟨(R Z1790 u36 36),Z5741,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,Z7675,Z2657,Z2657⟩,Z3644⟩⟩,⟨⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5835 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z440,Z4527,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6530,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u62 Z3181 62)⟩,⟨⟨Z677,(R (R Z4985 u32 32) u96 96),Z677,Z677⟩,⟨(R (R Z1576 u29 29) u32 32),(R (R Z5622 u32 32) u96 96),(R (R Z1576 u29 29) u32 32),(R (R Z1576 u29 29) u32 32)⟩,⟨Z2484,(R Z7014 u116 116),Z2484,Z2484⟩,Z3451⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z5759,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,(R (R Z2692 u20 20) u36 36),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5283,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1948,(R Z5782 u127 127),Z1948,Z1948⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5387,Z1129,Z1129⟩,⟨Z2190,(R Z5857 u117 117),Z2190,Z2190⟩,(R u121 Z2961 121)⟩,⟨⟨Z484,Z4663,Z484,Z484⟩,⟨(R u28 Z1343 28),(R Z5481 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 Z2354 62),Z6706,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z5033 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1720,Z1720⟩,⟨(R Z2556 u117 117),(R Z7158 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5305,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),Z5802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2843⟩,⟨⟨(R u7 Z337 7),(R (R Z4426 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5403,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2232,(R Z5947 u116 116),Z2232,Z2232⟩,(R u57 Z3021 57)⟩,⟨⟨Z532,Z4935,Z532,Z532⟩,⟨(R Z1391 u92 92),(R (R Z5505 u117 117) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3335⟩,⟨⟨(R u71 Z751 71),Z5193,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),Z5715,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2612 u116 116),(R Z7562 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3854,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1030,(R (R Z5343 u32 32) u96 96),Z1030,Z1030⟩,⟨(R Z2053 u36 36),(R (R Z5822 u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2888⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2270 100),Z6386,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u93 Z631 93),(R Z4958 u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 Z1518 62),(R (R Z5610 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2452 u127 127),Z6940,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3390⟩,⟨⟨(R u1 Z814 1),(R Z5221 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1796 100),(R Z5746 u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2661 u116 116),(R Z7828 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3651⟩⟩,⟨⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1098,Z5370,Z1098,Z1098⟩,⟨Z2145,(R Z5839 u117 117),Z2145,Z2145⟩,(R u57 Z2940 57)⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨Z1288,(R Z5463 u127 127),Z1288,Z1288⟩,⟨(R u76 Z2287 76),(R Z6634 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u62 Z3191 62)⟩,⟨⟨Z682,(R (R Z4989 u32 32) u96 96),Z682,Z682⟩,⟨Z1659,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1659,Z1659⟩,⟨(R Z2502 u104 104),Z7026,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3469⟩,⟨⟨Z859,Z5262,Z859,Z859⟩,⟨Z1893,(R Z5763 u109 109),Z1893,Z1893⟩,Z2735,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5292,Z907,Z907⟩,⟨Z1957,Z5786,Z1957,Z1957⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z321 71),Z4247,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5391 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5861 u127 127),Z2198,Z2198⟩,Z2965⟩,⟨⟨Z493,Z4681,Z493,Z493⟩,⟨(R u28 Z1349 28),Z5489,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2362 62),(R Z6725 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z722 7),(R Z5038 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1732,Z1732⟩,⟨Z2572,(R Z7225 u116 116),Z2572,Z2572⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z5310,Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5810 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2857⟩,⟨⟨(R u7 Z341 7),(R (R Z4431 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5407 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,(R (R Z6022 u68 68) u116 116),Z2236,Z2236⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z573 76),Z4942,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R Z5598 u32 32) u96 96),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2409,(R Z6896 u104 104),Z2409,Z2409⟩,Z3353⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5202,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1756,(R Z5724 u127 127),Z1756,Z1756⟩,⟨Z2623,Z7615,Z2623,Z2623⟩,Z3606⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3861,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u93 Z1054 93),(R (R Z5347 u32 32) u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2086 57),(R (R Z5827 u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4459 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2274,(R Z6442 u116 116),Z2274,Z2274⟩,(R Z3118 u116 116)⟩,⟨⟨Z654,(R Z4962 u117 117),Z654,Z654⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5614 u32 32) u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2463,Z6975,Z2463,Z2463⟩,Z3427⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨Z2665,Z7839,Z2665,Z2665⟩,Z3670⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3884,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1103,(R Z5374 u109 109),Z1103,Z1103⟩,⟨Z2160,(R Z5843 u117 117),Z2160,Z2160⟩,(R u57 Z2944 57)⟩,⟨⟨(R u76 Z469 76),Z4582,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1299 28),Z5468,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2300,(R Z6654 u104 104),Z2300,Z2300⟩,(R u126 Z3200 126)⟩,⟨⟨Z691,Z5005,Z691,Z691⟩,⟨(R u65 Z1689 65),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u104 104),Z7067,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3475⟩,⟨⟨Z873,(R Z5267 u127 127),Z873,Z873⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5767 u109 109) u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2744,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5274,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z304 7),(R (R Z4202 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨Z2180,(R (R Z5849 u117 117) u127 127),Z2180,Z2180⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z477 76),(R Z4619 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1336 u92 92),(R Z5473 u109 109),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2316,(R Z6675 u104 104),Z2316,Z2316⟩,(R u126 Z3205 126)⟩,⟨⟨Z702,Z5015,Z702,Z702⟩,⟨(R u65 Z1700 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),(R Z7090 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5298,Z917,Z917⟩,⟨(R Z1974 u104 104),(R Z5793 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2826⟩,⟨⟨(R u71 Z330 71),Z4301,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z519,(R (R Z4718 u117 117) u127 127),Z519,Z519⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z6884,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3318⟩,⟨⟨(R u71 Z739 71),(R Z5046 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1741 100),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2585,Z7392,Z2585,Z2585⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5318,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5815 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4442 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5413 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2241,(R Z6082 u104 104),Z2241,Z2241⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R Z4948 u117 117),(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R u93 Z1487 93),(R (R Z5603 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2420,Z6901,Z2420,Z2420⟩,Z3373⟩,⟨⟨(R u76 Z791 76),(R (R Z5209 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z7641 u116 116),Z2652,Z2652⟩,Z3632⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1078,Z5363,Z1078,Z1078⟩,⟨(R u121 Z2117 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5454,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2279 100),Z6510,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z664,(R (R Z4982 u32 32) u96 96),Z664,Z664⟩,⟨Z1553,(R (R Z5619 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R Z6990 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3445⟩,⟨⟨(R u65 Z845 65),(R (R Z5244 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z5756,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,(R (R Z2689 u20 20) u36 36),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5279,Z899,Z899⟩,⟨Z1936,(R Z5779 u117 117),Z1936,Z1936⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z309 7),Z4215,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1126,Z5384,Z1126,Z1126⟩,⟨Z2187,Z5854,Z2187,Z2187⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z481 76),(R (R Z4647 u109 109) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1340 u92 92),Z5478,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2321,(R Z6686 u104 104),Z2321,Z2321⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z707 7),(R Z5029 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z7149,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨(R Z942 u20 20),(R Z5302 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5798 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2839⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5400,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,(R (R Z5870 u117 117) u127 127),Z2226,Z2226⟩,Z3018⟩,⟨⟨(R u76 Z526 76),Z4931,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1388 u92 92),(R Z5502 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2393 126),Z6888,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3323⟩,⟨⟨(R u71 Z746 71),(R (R Z5053 u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),Z5712,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2608 u116 116),(R Z7510 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5325,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨(R Z2024 u104 104),(R (R Z5819 u109 109) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2879⟩,⟨⟨(R u1 Z389 1),(R (R Z4447 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5417 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2248,(R Z6095 u116 116),Z2248,Z2248⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z620 u29 29),Z4955,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2449 u109 109),Z6926,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3385⟩,⟨⟨(R u76 Z802 76),(R Z5218 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1791,(R Z5743 u117 117),Z1791,Z1791⟩,⟨Z2658,(R Z7676 u116 116),Z2658,Z2658⟩,Z3645⟩⟩,⟨⟨⟨Z288,Z3877,Z288,Z288⟩,⟨Z1087,Z5367,Z1087,Z1087⟩,⟨(R Z2131 u109 109),(R (R Z5836 u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z2933 57)⟩,⟨⟨Z447,(R Z4539 u117 117),Z447,Z447⟩,⟨(R u121 Z1277 121),(R Z5460 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z6590,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u62 Z3182 62)⟩,⟨⟨Z678,(R (R Z4986 u32 32) u96 96),Z678,Z678⟩,⟨(R u93 Z1590 93),(R (R Z5623 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2487,(R Z7022 u104 104),Z2487,Z2487⟩,Z3454⟩,⟨⟨(R u65 Z853 65),Z5259,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5760 u127 127),Z1871,Z1871⟩,Z2720,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5286 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1949,(R Z5783 u117 117),Z1949,Z1949⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z317 7),Z4231,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5388,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2191,(R Z5858 u117 117),Z2191,Z2191⟩,(R u121 Z2962 121)⟩,⟨⟨Z485,Z4666,Z485,Z485⟩,⟨(R u28 Z1344 28),(R Z5482 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 Z2356 62),(R Z6710 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z5034 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1729,Z1729⟩,⟨Z2560,Z7160,Z2560,Z2560⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z5307 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),Z5804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2846⟩,⟨⟨(R u7 Z338 7),(R (R Z4427 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5404 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2233,(R Z5986 u68 68),Z2233,Z2233⟩,(R u57 Z3022 57)⟩,⟨⟨Z535,(R Z4936 u127 127),Z535,Z535⟩,⟨(R Z1392 u92 92),Z5506,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2404,Z6893,Z2404,Z2404⟩,Z3337⟩,⟨⟨Z758,(R (R Z5195 u32 32) u96 96),Z758,Z758⟩,⟨(R u100 Z1753 100),(R Z5716 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2613,Z7563,Z2613,Z2613⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3858,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1044 u29 29),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2055 u36 36),(R (R Z5824 u109 109) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2890⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2271,(R Z6394 u116 116),Z2271,Z2271⟩,(R u28 Z3081 28)⟩,⟨⟨(R u93 Z637 93),Z4959,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u62 Z1519 62),(R (R Z5611 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6953,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3413⟩,⟨⟨(R u1 Z817 1),(R (R Z5236 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1797 100),(R Z5747 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2662 u116 116),Z7829,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3661⟩⟩,⟨⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1100,Z5371,Z1100,Z1100⟩,⟨Z2147,Z5840,Z2147,Z2147⟩,(R u57 Z2941 57)⟩,⟨⟨Z460,Z4562,Z460,Z460⟩,⟨(R u28 Z1289 28),Z5464,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6642,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u62 Z3192 62)⟩,⟨⟨Z683,(R (R (R Z4990 u32 32) u96 96) u127 127),Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,Z7031,Z2503,Z2503⟩,Z3470⟩,⟨⟨Z864,(R Z5264 u117 117),Z864,Z864⟩,⟨Z1894,(R (R Z5764 u109 109) u117 117),Z1894,Z1894⟩,Z2740,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z5294 u117 117),Z908,Z908⟩,⟨Z1959,(R Z5787 u127 127),Z1959,Z1959⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4261 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5392 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5862 u127 127),Z2207,Z2207⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z514 u12 12),Z4683,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5491,Z1358,Z1358⟩,⟨(R u62 Z2364 62),(R Z6761 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z723 7),Z5039,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2576,(R Z7263 u116 116),Z2576,Z2576⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R Z5311 u127 127),Z961,Z961⟩,⟨(R u7 Z1996 7),(R Z5811 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2858⟩,⟨⟨(R u7 Z342 7),(R (R Z4434 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5409,Z1182,Z1182⟩,⟨Z2237,Z6029,Z2237,Z2237⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z579 76),Z4943,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R Z5599 u32 32) u96 96),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨Z2411,Z6897,Z2411,Z2411⟩,Z3355⟩,⟨⟨(R Z780 u12 12),(R Z5204 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,(R Z5725 u109 109),Z1757,Z1757⟩,⟨Z2632,Z7627,Z2632,Z2632⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4461 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2275 76),Z6446,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z655,Z4963,Z655,Z655⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5615 u32 32) u96 96),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2465,Z6976,Z2465,Z2465⟩,Z3428⟩,⟨⟨(R u1 Z828 1),(R (R Z5240 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1817,(R Z5751 u127 127),Z1817,Z1817⟩,⟨Z2667,(R Z7845 u104 104),Z2667,Z2667⟩,Z3671⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3885,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,Z5375,Z1105,Z1105⟩,⟨Z2161,Z5845,Z2161,Z2161⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z470 76),(R Z4587 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1300 28),(R Z5469 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2304,Z6659,Z2304,Z2304⟩,(R u126 Z3201 126)⟩,⟨⟨Z692,Z5006,Z692,Z692⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7079,Z2507,Z2507⟩,Z3481⟩,⟨⟨Z882,Z5268,Z882,Z882⟩,⟨(R (R Z1920 u69 69) u117 117),Z5768,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2745,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5275,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,(R Z5773 u127 127),Z1925,Z1925⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z305 7),(R (R Z4203 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,Z5380,Z1119,Z1119⟩,⟨Z2183,Z5850,Z2183,Z2183⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z478 76),(R Z4623 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1337 u92 92),Z5474,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2318,(R Z6678 u104 104),Z2318,Z2318⟩,(R u126 Z3206 126)⟩,⟨⟨Z703,Z5016,Z703,Z703⟩,⟨(R u65 Z1701 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2525 57),Z7092,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R Z5299 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1975,(R Z5794 u109 109),Z1975,Z1975⟩,Z2827⟩,⟨⟨(R u71 Z331 71),Z4303,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5397,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,(R Z5867 u127 127),Z2220,Z2220⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z522 76),(R Z4727 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,(R Z5498 u127 127),Z1385,Z1385⟩,⟨(R u126 Z2388 126),Z6885,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3319⟩,⟨⟨(R u71 Z740 71),Z5049,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1743,Z1743⟩,⟨Z2586,Z7428,Z2586,Z2586⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5319 u109 109),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z5816 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z368 71),(R (R Z4443 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z6087,Z2242,Z2242⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z4950,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R (R Z5604 u32 32) u96 96) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2432,Z6920,Z2432,Z2432⟩,Z3380⟩,⟨⟨(R u76 Z795 76),Z5211,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1788 u36 36),(R Z5739 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,(R Z7673 u104 104),Z2655,Z2655⟩,Z3635⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1079,Z5364,Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u65 Z431 65),(R Z4521 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5456 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2281 76),(R Z6514 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z666,(R (R (R Z4983 u32 32) u96 96) u109 109),Z666,Z666⟩,⟨Z1571,(R (R Z5620 u32 32) u96 96),Z1571,Z1571⟩,⟨(R Z2478 u64 64),Z7003,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3446⟩,⟨⟨(R u65 Z847 65),(R (R Z5245 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z5757 u117 117),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R (R Z2690 u20 20) u36 36),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5280,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1937,Z5780,Z1937,Z1937⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z314 7),(R Z4223 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,Z5385,Z1127,Z1127⟩,⟨Z2188,Z5855,Z2188,Z2188⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z482 76),Z4651,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2348,(R Z6695 u116 116),Z2348,Z2348⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u7 Z710 7),(R Z5030 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R (R Z5640 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u121 Z2547 121),Z7151,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5303 u117 117),Z943,Z943⟩,⟨(R u7 Z1984 7),Z5799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2840⟩,⟨⟨(R u7 Z335 7),(R Z4365 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5401,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2228,(R (R Z5871 u117 117) u127 127),Z2228,Z2228⟩,(R u57 Z3019 57)⟩,⟨⟨(R u76 Z529 76),(R Z4933 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1389 u92 92),(R Z5503 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3325⟩,⟨⟨(R u71 Z748 71),Z5054,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),(R Z5713 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2610 u116 116),(R Z7520 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z5341 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2044,(R Z5820 u109 109),Z2044,Z2044⟩,Z2884⟩,⟨⟨(R u1 Z392 1),(R (R Z4450 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2254,(R Z6162 u116 116),Z2254,Z2254⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z625 u29 29),Z4956,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5608 u32 32) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6929,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3386⟩,⟨⟨(R Z808 u96 96),Z5219,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1793 100),Z5744,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2659,(R Z7687 u116 116),Z2659,Z2659⟩,Z3647⟩⟩,⟨⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1088,Z5368,Z1088,Z1088⟩,⟨Z2136,(R (R Z5837 u109 109) u127 127),Z2136,Z2136⟩,(R u57 Z2938 57)⟩,⟨⟨Z450,Z4543,Z450,Z450⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5461,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z2285 100),(R Z6611 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u62 Z3183 62)⟩,⟨⟨Z679,(R (R (R Z4987 u32 32) u96 96) u117 117),Z679,Z679⟩,⟨(R u93 Z1591 93),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2493,Z7024,Z2493,Z2493⟩,Z3456⟩,⟨⟨(R u65 Z854 65),(R Z5260 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5761 u109 109),Z1879,Z1879⟩,Z2722,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R (R Z5288 u109 109) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1950,(R Z5784 u117 117),Z1950,Z1950⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z319 71),(R Z4239 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5389 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R (R Z5859 u117 117) u127 127),Z2194,Z2194⟩,(R u121 Z2963 121)⟩,⟨⟨Z486,(R Z4671 u127 127),Z486,Z486⟩,⟨(R u28 Z1346 28),(R Z5483 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2358 62),(R Z6713 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z719 7),Z5036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1730,(R (R Z5644 u32 32) u96 96),Z1730,Z1730⟩,⟨Z2561,(R Z7166 u104 104),Z2561,Z2561⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3809,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R Z5308 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z5806 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2848⟩,⟨⟨(R u7 Z339 7),(R (R Z4429 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5405,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2234,(R (R Z6010 u68 68) u104 104),Z2234,Z2234⟩,(R u57 Z3029 57)⟩,⟨⟨Z538,(R (R Z4939 u32 32) u96 96),Z538,Z538⟩,⟨Z1393,(R Z5507 u127 127),Z1393,Z1393⟩,⟨Z2405,Z6894,Z2405,Z2405⟩,Z3351⟩,⟨⟨Z762,Z5197,Z762,Z762⟩,⟨(R u100 Z1754 100),(R Z5717 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2619,Z7565,Z2619,Z2619⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3859,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,(R (R Z5345 u32 32) u96 96),Z1046,Z1046⟩,⟨(R Z2056 u36 36),(R Z5825 u109 109),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2897⟩,⟨⟨(R u65 Z415 65),(R (R Z4457 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5436 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u76 Z2272 76),Z6398,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u28 Z3091 28)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4960,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u62 Z1520 62),(R (R Z5612 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,(R Z6957 u116 116),Z2454,Z2454⟩,Z3422⟩,⟨⟨(R u1 Z823 1),(R (R Z5237 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1799 100),(R Z5748 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2663 u116 116),(R Z7830 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1101,(R Z5372 u127 127),Z1101,Z1101⟩,⟨Z2157,Z5841,Z2157,Z2157⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z461 u12 12),(R Z4575 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1290 28),Z5466,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2296,(R Z6646 u116 116),Z2296,Z2296⟩,(R u62 Z3193 62)⟩,⟨⟨Z687,Z5002,Z687,Z687⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u104 104),(R Z7036 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3471⟩,⟨⟨Z869,Z5265,Z869,Z869⟩,⟨Z1897,(R Z5765 u109 109),Z1897,Z1897⟩,Z2741,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z5295,Z909,Z909⟩,⟨(R Z1971 u104 104),(R Z5788 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z4262 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,(R Z5863 u117 117),Z2210,Z2210⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z515 u12 12),Z4702,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u62 Z2365 62),(R Z6823 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),(R (R (R Z5648 u32 32) u96 96) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2581,(R Z7276 u116 116),Z2581,Z2581⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5312 u127 127),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z5812 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z4435 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,Z5410,Z1198,Z1198⟩,⟨Z2238,Z6030,Z2238,Z2238⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),(R Z4944 u109 109),(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R u93 Z1475 93),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2413,Z6898,Z2413,Z2413⟩,Z3357⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5205,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1758,(R (R Z5728 u109 109) u117 117),Z1758,Z1758⟩,⟨Z2634,(R Z7628 u116 116),Z2634,Z2634⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5349 u32 32) u96 96),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5829 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2908⟩,⟨⟨(R u65 Z424 65),(R (R Z4462 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1256 u29 29),(R (R Z5440 u32 32) u96 96),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u100 Z2276 100),(R Z6486 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3120 u92 92)⟩,⟨⟨Z657,Z4964,Z657,Z657⟩,⟨(R u126 Z1544 126),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2467,(R Z6980 u116 116),Z2467,Z2467⟩,Z3430⟩,⟨⟨Z833,(R (R Z5241 u32 32) u96 96),Z833,Z833⟩,⟨(R u100 Z1846 100),(R Z5752 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2668,(R Z7851 u116 116),Z2668,Z2668⟩,Z3672⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4070 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1108,Z5376,Z1108,Z1108⟩,⟨Z2162,(R Z5846 u127 127),Z2162,Z2162⟩,(R u57 Z2946 57)⟩,⟨⟨Z472,Z4594,Z472,Z472⟩,⟨(R u28 Z1302 28),Z5470,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2306,Z6661,Z2306,Z2306⟩,(R u126 Z3202 126)⟩,⟨⟨Z699,(R Z5008 u117 117),Z699,Z699⟩,⟨(R u65 Z1694 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7081,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3489⟩,⟨⟨Z884,Z5270,Z884,Z884⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5769,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2772,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35761 ok35761)
