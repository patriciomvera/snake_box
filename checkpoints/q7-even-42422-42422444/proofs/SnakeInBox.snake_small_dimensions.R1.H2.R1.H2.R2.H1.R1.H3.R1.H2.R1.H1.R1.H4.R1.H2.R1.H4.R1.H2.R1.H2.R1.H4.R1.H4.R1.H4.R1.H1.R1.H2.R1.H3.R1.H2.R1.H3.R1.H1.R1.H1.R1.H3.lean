import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s15302 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1103503968455868496) (lf 155659) (lf 155659)) (lf 1433647) (lf 17114603743) (lf 1138728)) (node (node (lf 1695879) (lf 7674566193072293806102) (lf 1695879) (lf 1695879)) (lf 171527438237736) (lf 876621) (lf 1080992560946429992)) (node (node (lf 14563942551) (lf 7969930273233320935450) (lf 14563942551) (lf 14563942551)) (lf 8486466157489704943750) (lf 16577781943) (lf 139652204838996)) (node (node (lf 2617548835) (lf 7969885257028256448574) (lf 2617548835) (lf 2617548835)) (lf 16174948557) (lf 3309873) (lf 1103472077786349576))) (node (node (node (lf 2483200005) (lf 7674539165976971395084) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 53332287299617) (lf 15436144742)) (node (node (lf 11879456909) (lf 8191147084731138834454) (lf 11879456909) (lf 11879456909)) (lf 96114251522628260181950494) (lf 132507192090799) (lf 100067638165556)) (node (node (lf 102814874558611) (lf 8781532972581023940640) (lf 102814874558611) (lf 102814874558611)) (lf 129206375243971) (lf 1153061708850118878) (lf 15436021862)) (node (node (lf 88253503491431971867082756) (lf 7969930297422576746566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1761491) (lf 3227975) (lf 1103486371706159116))) (node (node (node (lf 221195) (lf 7674521155976508391444) (lf 221195) (lf 221195)) (lf 12550840499) (lf 15369789603) (lf 102265050841116)) (node (node (lf 10403111059) (lf 7969930271034297679894) (lf 10403111059) (lf 10403111059)) (lf 13624713411) (lf 17248952559) (lf 1008905280631341108)) (node (node (lf 86321998758028) (lf 7674638261661448142890) (lf 86321998758028) (lf 86321998758028)) (lf 1695823) (lf 3326217) (lf 8634103163766457532500)) (node (lf 127005875364007) (lf 103367511432038939215151126) (lf 3539285) (lf 1103496267847827476))) (node (node (node (lf 918828892453707914) (lf 7969930269934786052116) (lf 918828892453707914) (lf 918828892453707914)) (lf 4228309015) (lf 16577781927) (lf 15033172008)) (node (node (lf 954862087519248530) (lf 8191120065332397817882) (lf 954862087519248530) (lf 954862087519248530)) (lf 125908377182403) (lf 1728691) (lf 12483231802)) (node (node (lf 10671579287) (lf 7453367408067613327408) (lf 10671579287) (lf 10671579287)) (lf 14966972615) (lf 3277079) (lf 1053965466160939104)) (node (lf 6862972516324592599178) (lf 1777877) (lf 3408249) (lf 1103478676735262756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7674593206973476683784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3154468903) (lf 140202833862863) (lf 12080734260)) (node (node (lf 7600842271574581133446) (lf 7969741119849947774998) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 105015911276715) (lf 925741) (lf 116559775957036)) (node (node (lf 14563844233) (lf 8781623041275036631066) (lf 14563844233) (lf 14563844233)) (lf 1630345) (lf 2105589) (lf 128657222615126)) (node (node (lf 2886000675) (lf 8191291221909447508030) (lf 2886000675) (lf 2886000675)) (lf 132505178579089) (lf 3162431) (lf 1103489669972656136))) (node (node (node (lf 319495) (lf 7674566187574735667212) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 123710025179297) (lf 16107044875)) (node (node (lf 11879587985) (lf 7453340372176197894166) (lf 11879587985) (lf 11879587985)) (lf 140200551866527) (lf 131407411994831) (lf 117659824472116)) (node (node (lf 12550627475) (lf 8781559994178788212768) (lf 12550627475) (lf 12550627475)) (lf 8634004080183119200394) (lf 17249067249) (lf 139654083887216)) (node (node (lf 125906229502117) (lf 8781650087062056714310) (lf 125906229502117) (lf 125906229502117)) (lf 1728659) (lf 3162443) (lf 1103500665357533196))) (node (node (node (lf 1269899) (lf 7231916391796985692180) (lf 1269899) (lf 1269899)) (lf 12282388643) (lf 15772442819) (lf 139648446742556)) (node (node (lf 7748434236364146507923) (lf 8781623039076013375510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14161633475) (lf 16174948529) (lf 112162400469046)) (node (node (lf 4228128799) (lf 7674728333653995716650) (lf 4228128799) (lf 4228128799)) (lf 7449747535) (lf 3162383) (lf 1080980466855444564)) (node (lf 2751782949) (lf 9076770979996205891734) (lf 3318163) (lf 1103466581167652886))) (node (node (node (lf 385055) (lf 6493947550754970746902) (lf 385055) (lf 385055)) (lf 105015642742935) (lf 1974503) (lf 16107044904)) (node (node (lf 10256777044238822162438) (lf 7674638252865355120666) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1026937276964839618) (lf 2007221) (lf 125358016593996)) (node (node (lf 14966841503) (lf 7969885249331675054128) (lf 14966841503) (lf 14966841503)) (lf 62127843418129) (lf 3244315) (lf 1053967665184194660)) (node (lf 8633913991695749628042) (lf 14966939803) (lf 3506553) (lf 1103496268921569316)))) (node (node (node (node (lf 1335443) (lf 6493929530858903093260) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 17114587343) (lf 13691314252)) (node (node (lf 5435957261) (lf 7674611229068567592982) (lf 5435957261) (lf 5435957261)) (lf 104466155454618) (lf 1957999) (lf 128654404042796)) (node (node (lf 118757323341960) (lf 7969786161343779700768) (lf 118757323341960) (lf 118757323341960)) (lf 1777873) (lf 1720444884563640414) (lf 128657893703776)) (node (node (lf 15235063971) (lf 8781541999571487998020) (lf 15235063971) (lf 15235063971)) (lf 132506252353681) (lf 3350935) (lf 1103500665089097736))) (node (node (node (lf 1368199) (lf 7305703363693911605260) (lf 1368199) (lf 1368199)) (lf 131953275027628) (lf 1153045214564909216) (lf 1026932874555457612)) (node (node (lf 1204243) (lf 8781505945485701529622) (lf 1204243) (lf 1204243)) (lf 1144019321196298414) (lf 140203773452495) (lf 128654940913716)) (node (node (lf 15944730714125) (lf 8781623044573571514400) (lf 15944730714125) (lf 15944730714125)) (lf 42336231399437) (lf 3162371) (lf 1026932873280389196)) (node (node (lf 125356406571173) (lf 8191327260602071187536) (lf 125356406571173) (lf 125356406571173)) (lf 1098997070630109380) (lf 3178833) (lf 1103469879568367636))) (node (node (node (lf 80999653353768227677749252) (lf 7969849205141493235732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1387137825643986964) (lf 1603336999258325028) (lf 918833285130780712)) (node (node (lf 10182981059645083369476) (lf 7305631313796454940698) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 11953940561512599404548) (lf 2007267) (lf 125356540198966)) (node (node (lf 6375596059) (lf 8781541985277836836906) (lf 6375596059) (lf 6375596059)) (lf 7449731143) (lf 3326223) (lf 8855473100950141190230)) (node (lf 2751766537) (lf 53332287348821) (lf 3391845) (lf 1103469879971020826))) (node (node (node (lf 1302673) (lf 8191048005539336503318) (lf 1302673) (lf 1302673)) (lf 1107989974220161190) (lf 131407411962027) (lf 1008922871206674472)) (node (node (lf 12282224791) (lf 7305793443383040573466) (lf 12282224791) (lf 12282224791)) (lf 12027736550504384708614) (lf 8523800679) (lf 13691191372)) (node (node (lf 1297089471455674384) (lf 8191291214212866113584) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 12396716473473078771728) (lf 3293473) (lf 1144040757646000230)) (node (lf 97318390292621) (lf 14899822746) (lf 3359103) (lf 1103500667370799146)))) (node (node (node (node (lf 872488965) (lf 8781325796003048243212) (lf 872488965) (lf 872488965)) (lf 11745452199) (lf 1843297) (lf 15033491552)) (node (node (lf 5436088337) (lf 7231916392896497319958) (lf 5436088337) (lf 5436088337)) (lf 69823216705591) (lf 69826438324327) (lf 918828890037256236)) (node (node (lf 10404098780955983101962) (lf 7969849211738563002400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 99740291179273090748661770) (lf 141304358953183) (lf 131956697071716)) (node (node (lf 12013887651) (lf 8781587035567761784900) (lf 12013887651) (lf 12013887651)) (lf 14430150867) (lf 3227973) (lf 1103464381473275916))) (node (node (node (lf 1188959098322862084) (lf 8191291194421656813580) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1466419) (lf 7181475939) (lf 1008923973335646294)) (node (node (lf 10134659219) (lf 7674737329858134196246) (lf 10134659219) (lf 10134659219)) (lf 4765294659) (lf 9372026984762365821102) (lf 7896161325630509187124)) (node (node (lf 86322065875085) (lf 7231979452087373643814) (lf 86322065875085) (lf 86322065875085)) (lf 936861435992506508) (lf 3178761) (lf 8855401042256591503444)) (node (lf 88859811084653856798556166) (lf 1098997070629994644) (lf 3342673) (lf 1103486372243030036))) (node (node (node (lf 112711552966797) (lf 7674737328758622568468) (lf 112711552966797) (lf 112711552966797)) (lf 1098977826827436180) (lf 1892455) (lf 12214255656)) (node (node (lf 99516339626131) (lf 8781370839695903424538) (lf 99516339626131) (lf 99516339626131)) (lf 14295802051) (lf 2023635) (lf 139650191573046)) (node (node (lf 10805829787) (lf 7231979457584931782704) (lf 10805829787) (lf 10805829787)) (lf 16040730831) (lf 3277077) (lf 9371999949413457674326)) (node (lf 129204361732267) (lf 14564384981) (lf 3424627) (lf 1103489671583268896))) (node (node (node (lf 1433739) (lf 7010483406417541988374) (lf 1433739) (lf 1433739)) (lf 3691421737) (lf 130857655943338) (lf 1144031961552699432)) (node (node (lf 10805764245) (lf 7674737332057157451802) (lf 10805764245) (lf 10805764245)) (lf 15503777987) (lf 17114783975) (lf 125358553464916)) (node (node (lf 15100813469) (lf 7674728344649111994430) (lf 15100813469) (lf 15100813469)) (lf 15101206735) (lf 3162407) (lf 1103463281693196296)) (node (lf 96768634470564) (lf 69825498701911) (lf 3506559) (lf 1103500669115629636))))) (node (node (node (node (node (lf 548875) (lf 1103503968992739416) (lf 548875) (lf 548875)) (lf 3288719403) (lf 123710025162959) (lf 1026915282369413164)) (node (node (lf 1433759) (lf 7969714098252183502870) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 876589) (lf 98967589650476)) (node (node (lf 14563860617) (lf 8191291202118238208026) (lf 14563860617) (lf 14563860617)) (lf 1630405) (lf 16577650871) (lf 123159664394326)) (node (node (lf 2885984291) (lf 8781541996272953114686) (lf 2885984291) (lf 2885984291)) (lf 14027432081) (lf 3522869) (lf 1103473177297993736))) (node (node (node (lf 4630683653) (lf 8781343810401557757964) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 1585320401457315920) (lf 15435874315)) (node (node (lf 14026940557) (lf 8781442895090918227990) (lf 14026940557) (lf 14026940557)) (lf 105015911309471) (lf 140203907735759) (lf 819754096281436212)) (node (node (lf 10537361555) (lf 7674737335355692335136) (lf 10537361555) (lf 10537361555)) (lf 15772262603) (lf 1153061708850118846) (lf 131957099724906)) (node (node (lf 99517413499043) (lf 8191291226307494019142) (lf 99517413499043) (lf 99517413499043)) (lf 14430134467) (lf 3260743) (lf 1103489670241091596))) (node (node (node (lf 352267) (lf 8781325800401094754324) (lf 352267) (lf 352267)) (lf 12148170915) (lf 15772475619) (lf 117658213859356)) (node (node (lf 12013723795) (lf 8191291199919214952470) (lf 12013723795) (lf 12013723795)) (lf 13624729795) (lf 16175194289) (lf 8634103146174271488052)) (node (node (lf 87971467526284) (lf 7969786166841337839658) (lf 87971467526284) (lf 87971467526284)) (lf 5436465227) (lf 3178765) (lf 1026937271326900308)) (node (lf 819750800901554310) (lf 9076798002144061571270) (lf 3359063) (lf 1103500665894404116))) (node (node (node (lf 139275) (lf 8781587009179482718228) (lf 139275) (lf 139275)) (lf 3691307031) (lf 15503777959) (lf 15301640232)) (node (node (lf 1237015) (lf 8781415875692177211418) (lf 1237015) (lf 1237015)) (lf 14295867589) (lf 1108019663920054450) (lf 9371900854828492554298)) (node (node (lf 12819095707) (lf 7969876242132420296752) (lf 12819095707) (lf 12819095707)) (lf 16040845519) (lf 3293463) (lf 1080987063925211232)) (node (lf 8633859947400709554314) (lf 1843417) (lf 3424633) (lf 1103489671851704356)))) (node (node (node (node (lf 1335431) (lf 7969741112153366380552) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 140202833862815) (lf 963869285364187188)) (node (node (lf 1140957193) (lf 6494019608349008805910) (lf 1140957193) (lf 1140957193)) (lf 105015911276699) (lf 827469) (lf 117659287601196)) (node (node (lf 87970997764232) (lf 7674611234566125731872) (lf 87970997764232) (lf 87970997764232)) (lf 1712325) (lf 2097396) (lf 131955757547606)) (node (node (lf 11208532131) (lf 8191327250706466537534) (lf 11208532131) (lf 11208532131)) (lf 16175079633) (lf 3211583) (lf 1103490769484300296))) (node (node (node (lf 581639) (lf 8781370831999322030092) (lf 581639) (lf 581639)) (lf 11216124826914795126800) (lf 123710025113761) (lf 1106040)) (node (node (lf 14027071633) (lf 7674701301061115166742) (lf 14027071633) (lf 14027071633)) (lf 140200551833775) (lf 131407411994799) (lf 123157382692916)) (node (node (lf 6862900449933387776138) (lf 7969930276531855818784) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1679437) (lf 17249067233) (lf 17046683768)) (node (node (lf 98967590576290) (lf 7969930299621600002122) (lf 98967590576290) (lf 98967590576290)) (lf 48933972254741) (lf 3195211) (lf 1103503963892465676))) (node (node (node (lf 1400971) (lf 7305703368091958116372) (lf 1400971) (lf 1400971)) (lf 12282388627) (lf 15772442787) (lf 11543085096)) (node (node (lf 1220629) (lf 8781650060673777647638) (lf 1220629) (lf 1220629)) (lf 8338874188302428700867) (lf 1153054011731607728) (lf 116560447045686)) (node (node (lf 6375612447) (lf 8781532978078582079530) (lf 6375612447) (lf 6375612447)) (lf 5302214727) (lf 3244303) (lf 8855446079352376918102)) (node (lf 22542605918217) (lf 9076798002144061472918) (lf 3440993) (lf 1103469879702585366))) (node (node (node (lf 647215) (lf 7010456384819777716246) (lf 647215) (lf 647215)) (lf 135802505322663) (lf 1974501) (lf 983080)) (node (node (lf 10256777044239291965446) (lf 7969786158045244817434) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1630279) (lf 8523817079) (lf 126457528238156)) (node (node (lf 1318945) (lf 8191246178216592326704) (lf 1318945) (lf 1318945)) (lf 12396716473473078771788) (lf 3293467) (lf 1080989262948466788)) (node (lf 1417261) (lf 14161633435) (lf 3187075) (lf 1103500666968145956)))) (node (node (node (node (lf 1597587) (lf 7231799293808627335180) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 140202699579599) (lf 14228185172)) (node (node (lf 2214731785) (lf 7969759134248457289750) (lf 2214731785) (lf 2214731785)) (lf 102816283967642) (lf 62129856929895) (lf 131952938975276)) (node (node (lf 118757994446984) (lf 8191147090228696973344) (lf 118757994446984) (lf 118757994446984)) (lf 1712265) (lf 1720444884563640382) (lf 131956428636256)) (node (node (lf 11476983971) (lf 7969903274725300846660) (lf 11476983971) (lf 11476983971)) (lf 8855446076609906966672) (lf 3547567) (lf 1103503963624030216))) (node (node (node (lf 1630343) (lf 7674737324360576057356) (lf 1630343) (lf 1630343)) (lf 1080961229026328720) (lf 1153045214564843680) (lf 1053954472319729740)) (node (node (lf 1543675923) (lf 7453367393773962166294) (lf 1543675923) (lf 1543675923)) (lf 1144019321196298398) (lf 140203773452463) (lf 131953475846196)) (node (node (lf 18143888187405) (lf 8781650066171335786528) (lf 18143888187405) (lf 18143888187405)) (lf 44535388872717) (lf 3318163) (lf 1035940072535146572)) (node (node (lf 1368103) (lf 8781623070961850581072) (lf 1368103) (lf 1368103)) (lf 1098997070630109332) (lf 3211601) (lf 1103472078591655956))) (node (node (node (lf 81000834017446539126980612) (lf 8781505944386189901844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 99517816152213) (lf 15369789605) (lf 954862082686615592)) (node (node (lf 10537312403) (lf 7674566195271317061658) (lf 10537312403) (lf 10537312403)) (lf 11953940565910645915652) (lf 2007251) (lf 128655075131446)) (node (node (lf 4228112407) (lf 7969930282029413957674) (lf 4228112407) (lf 4228112407)) (lf 7449862223) (lf 3178773) (lf 9371981935014948159574)) (node (lf 3288670217) (lf 66526426882133) (lf 3285391) (lf 1103496268250480666))) (node (node (node (lf 1433745) (lf 8781343815899115896854) (lf 1433745) (lf 1433745)) (lf 1107989974220161174) (lf 131407411765419) (lf 116556286296104)) (node (node (lf 14429905047) (lf 7674728324857902694426) (lf 14429905047) (lf 14429905047)) (lf 12027736550504854511622) (lf 8523800663) (lf 139651667968076)) (node (node (lf 10805829789) (lf 8781587024572645507120) (lf 10805829789) (lf 10805829789)) (lf 14027448525) (lf 3326241) (lf 1080992561483350122)) (node (lf 95119232770189) (lf 14094516378) (lf 3383707) (lf 1103500667773452336)))) (node (node (node (node (lf 2483101701) (lf 6272586616372495335436) (lf 2483101701) (lf 2483101701)) (lf 12819226795) (lf 53332690018385) (lf 15033171979)) (node (node (lf 5436219409) (lf 7305703369191469744150) (lf 5436219409) (lf 5436219409)) (lf 11732412989545260630046) (lf 132507192090855) (lf 1026915281094344748)) (node (node (lf 10404224882845128286218) (lf 8191210140623480274976) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12175328513094792527882) (lf 141304358887647) (lf 15301804132)) (node (node (lf 15235113123) (lf 8781623064364780814404) (lf 15235113123) (lf 15235113123)) (lf 1745107) (lf 3293509) (lf 1103466580496564236))) (node (node (node (lf 1188972292462395396) (lf 8781587004781436207116) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3959857203) (lf 15504023779) (lf 117656804851798)) (node (node (lf 10403094675) (lf 7969885235038023893014) (lf 10403094675) (lf 10403094675)) (lf 5033730115) (lf 9372026984762097385646) (lf 8265096207105371308084)) (node (node (lf 88521223348365) (lf 7969849215037097885734) (lf 88521223348365) (lf 88521223348365)) (lf 114362968260748) (lf 3211529) (lf 963886876543598676)) (node (lf 88859811120685952352403462) (lf 52232775721031) (lf 3391829) (lf 1103489670777962516))) (node (node (node (lf 774704907479523466) (lf 7969885233938512265236) (lf 774704907479523466) (lf 774704907479523466)) (lf 134152566636692) (lf 61029808136231) (lf 13690830888)) (node (node (lf 12147990677) (lf 7305676349792728727578) (lf 12147990677) (lf 12147990677)) (lf 15369543875) (lf 2023603) (lf 116560715481146)) (node (node (lf 10805829783) (lf 7305766433879904206896) (lf 10805829783) (lf 10805829783)) (lf 13893198023) (lf 3162391) (lf 1080981566367072342)) (node (lf 129204227498147) (lf 15101272279) (lf 3506547) (lf 1103496268653133856))) (node (node (node (lf 1695883) (lf 7231844335302459260950) (lf 1695883) (lf 1695883)) (lf 8120623157) (lf 129207784521898) (lf 123153356161064)) (node (node (lf 10134659209) (lf 8191246166121964421146) (lf 10134659209) (lf 10134659209)) (lf 14430101703) (lf 17114783959) (lf 128657088397396)) (node (node (lf 15100813457) (lf 7969876249829001691198) (lf 15100813457) (lf 15100813457)) (lf 16174948559) (lf 3309863) (lf 1103464381204840456)) (node (lf 96768634470540) (lf 105785658228184424395685918) (lf 963856091224653852) (lf 1103500669249847366))))) (node (node (node (node (node (lf 286739) (lf 1103512765085892696) (lf 286739) (lf 286739)) (lf 4228259887) (lf 140202833862871) (lf 1053936880133685292)) (node (node (lf 1695903) (lf 8191075027137100775446) (lf 1695903) (lf 1695903)) (lf 34638576050203) (lf 925797) (lf 100067101294636)) (node (node (lf 10805747849) (lf 8781587012478017601562) (lf 10805747849) (lf 10805747849)) (lf 1712327) (lf 1144050110474928310) (lf 125358687682646)) (node (node (lf 3422855203) (lf 7969903271426765963326) (lf 3422855203) (lf 3422855203)) (lf 132506252353741) (lf 3277113) (lf 1103475376321282056))) (node (node (node (lf 73735) (lf 7231844329804901122060) (lf 73735) (lf 73735)) (lf 1450033) (lf 1585320401457315872) (lf 15704580202)) (node (node (lf 10805715081) (lf 7231979443291280621590) (lf 10805715081) (lf 10805715081)) (lf 140200551866551) (lf 140203907735727) (lf 112162266251316)) (node (node (lf 12550643867) (lf 8781541979780278698016) (lf 12550643867) (lf 12550643867)) (lf 15772278987) (lf 1153061708849987774) (lf 15704457322)) (node (node (lf 125905692565667) (lf 8781587036667273412678) (lf 125905692565667) (lf 125905692565667)) (lf 14430134419) (lf 3293511) (lf 1103492968776024076))) (node (node (node (lf 614411) (lf 7969687075554907602964) (lf 614411) (lf 614411)) (lf 12148170899) (lf 15504007363) (lf 131951865233436)) (node (node (lf 12013756563) (lf 8781587010278994346006) (lf 12013756563) (lf 12013756563)) (lf 14161600707) (lf 141303419363537) (lf 8855464075059188760628)) (node (node (lf 2214846491) (lf 7969849217236121141290) (lf 2214846491) (lf 2214846491)) (lf 5436465223) (lf 3195149) (lf 1035944470581657684)) (node (lf 1035923583015338118) (lf 8191327264458147414166) (lf 3490135) (lf 1103503964429336596))) (node (node (node (lf 253969) (lf 8781623037976501747732) (lf 253969) (lf 253969)) (lf 105015642841255) (lf 9076870067985174806694) (lf 15435874344)) (node (node (lf 10256632915856606773254) (lf 7231916395095520575514) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15369609413) (lf 2007269) (lf 116561923440716)) (node (node (lf 14966579355) (lf 8781532981377116962864) (lf 14966579355) (lf 14966579355)) (lf 1712209) (lf 3326231) (lf 1144037459111116896)) (node (lf 8633913991695816810634) (lf 14967005387) (lf 3449251) (lf 1103490771363348516)))) (node (node (node (node (lf 1204363) (lf 7969786148149640167432) (lf 1204363) (lf 1204363)) (lf 7449468971) (lf 14967038159) (lf 12214919222)) (node (node (lf 2214731789) (lf 7010528442413815775254) (lf 2214731789) (lf 2214731789)) (lf 105015911211163) (lf 827437) (lf 123156845821996)) (node (node (lf 972865490509791368) (lf 7231916398394055458848) (lf 972865490509791368) (lf 972865490509791368)) (lf 1777861) (lf 2089087) (lf 14362280022)) (node (node (lf 11476967587) (lf 8781623061066245931070) (lf 11476967587) (lf 11476967587)) (lf 15101206673) (lf 3244351) (lf 1103492968507588616))) (node (node (node (lf 1122439) (lf 6494001588452941152268) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 1153045214564909264) (lf 1138808)) (node (node (lf 14027202705) (lf 7969849206241004863510) (lf 14027202705) (lf 14027202705)) (lf 140200551833759) (lf 140203773485263) (lf 125356405981236)) (node (node (lf 1286173) (lf 8191291205416773091360) (lf 1286173) (lf 1286173)) (lf 44535388921925) (lf 17248952545) (lf 8634040108973627719756)) (node (node (lf 125355869642914) (lf 8781587038866296668234) (lf 125355869642914) (lf 125355869642914)) (lf 1531272257522516036) (lf 3244363) (lf 1103464382010146836))) (node (node (node (lf 1663115) (lf 7969786154746709934100) (lf 1663115) (lf 1663115)) (lf 1482805) (lf 1876069) (lf 1008900880973791272)) (node (node (lf 46732801187861) (lf 6493974574551758274586) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 1666396739890462770) (lf 117659958689846)) (node (node (lf 2080595991) (lf 7674737340853250474026) (lf 2080595991) (lf 2080595991)) (lf 7449731147) (lf 3260687) (lf 8634103164865969160278)) (node (lf 3288670247) (lf 9076798001593970114710) (lf 3490145) (lf 1103472078725873686))) (node (node (node (lf 81605370723245044590002182) (lf 7674539171474529533974) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 135801968320663) (lf 16108011748) (lf 17046683688)) (node (node (lf 84023517546408279781031942) (lf 7969849208440028119066) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12027664488512300269574) (lf 8121147495) (lf 128656551526476)) (node (node (lf 1297054836638056464) (lf 8781541988576371720240) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12396644407632502292496) (lf 3178785) (lf 1053968764695822438)) (node (lf 26941055131661) (lf 14899888330) (lf 3219847) (lf 1103500667102363686)))) (node (node (node (node (lf 1597603) (lf 7453160222693544607756) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 140202699579551) (lf 14362402902)) (node (node (lf 5435957257) (lf 8781415873493153955862) (lf 5435957257) (lf 5435957257)) (lf 855786745484361882) (lf 69826572574827) (lf 11543707692)) (node (node (lf 118757994430600) (lf 8781442900588476366880) (lf 118757994430600) (lf 118757994430600)) (lf 1777801) (lf 1720444884563509310) (lf 15033368672)) (node (node (lf 12013854883) (lf 7969930296323065118788) (lf 12013854883) (lf 12013854883)) (lf 1728595) (lf 3178821) (lf 1103512759717183496))) (node (node (node (lf 1122313) (lf 8781541968785162420236) (lf 1122313) (lf 1122313)) (lf 131953275027600) (lf 1153045214162190496) (lf 963886877550231636)) (node (node (lf 1812111379) (lf 7674728322658879438870) (lf 1812111379) (lf 1812111379)) (lf 1144019321196232862) (lf 9372026984762366017742) (lf 12080578612)) (node (node (lf 88521223397525) (lf 7674593222366639472676) (lf 88521223397525) (lf 88521223397525)) (lf 114912724082829) (lf 3350935) (lf 1053954471044661324)) (node (node (lf 56628540153895) (lf 8781650092559614853200) (lf 56628540153895) (lf 56628540153895)) (lf 9002984002601856041108) (lf 3244369) (lf 1103473178103300116))) (node (node (node (lf 95118293082253) (lf 7674728321559367811092) (lf 95118293082253) (lf 95118293082253)) (lf 134152566751396) (lf 15369543845) (lf 1026919677798285352)) (node (node (lf 12147925139) (lf 7969714100451206758426) (lf 12147925139) (lf 12147925139)) (lf 11953940565911115702276) (lf 2007219) (lf 131953610063926)) (node (node (lf 6375596055) (lf 8191291210914331230250) (lf 6375596055) (lf 6375596055)) (lf 14027448523) (lf 3195157) (lf 8855491115348650704982)) (node (lf 10920688686960707141640) (lf 66526963769431) (lf 3482023) (lf 1103500666297057306))) (node (node (node (lf 1695889) (lf 6272613643467817746454) (lf 1695889) (lf 1695889)) (lf 1107986125593821334) (lf 130857656139978) (lf 1008923970718318632)) (node (node (lf 118209782145171) (lf 8781532969282489057306) (lf 118209782145171) (lf 118209782145171)) (lf 13893165251) (lf 8523800631) (lf 117661971955796)) (node (node (lf 15100813471) (lf 8191327243009885143088) (lf 15100813471) (lf 15100813471)) (lf 123709085573325) (lf 3195173) (lf 1144042956669255786)) (node (lf 97318390243469) (lf 122059885199514) (lf 3408255) (lf 1103500668712976446)))) (node (node (node (node (lf 1409392645) (lf 7305604284502109274124) (lf 1409392645) (lf 1409392645)) (lf 16040452267) (lf 53332690018337) (lf 15301927012)) (node (node (lf 9731940489) (lf 7674638250666331865110) (lf 9731940489) (lf 9731940489)) (lf 11732696719070832476190) (lf 140203907735787) (lf 1053936878858616876)) (node (node (lf 10404224882845061103626) (lf 7453367399271520305184) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 13893214411) (lf 141304358756543) (lf 139653278580836)) (node (node (lf 1351717) (lf 7674755370644922777670) (lf 1351717) (lf 1351717)) (lf 14295916739) (lf 3162439) (lf 1103469879031496716))) (node (node (node (lf 1187977) (lf 8781623033578455236620) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 15772459235) (lf 10469310492)) (node (node (lf 12013707411) (lf 8781541974282720559126) (lf 12013707411) (lf 12013707411)) (lf 5033746499) (lf 1974385) (lf 954862085102796852)) (node (node (lf 720662262378037388) (lf 7231916403891613597738) (lf 720662262378037388) (lf 720662262378037388)) (lf 112713499443340) (lf 3227913) (lf 8412724220483030745172)) (node (lf 100617059360931) (lf 48934106488855) (lf 3424597) (lf 1103490770289606676))) (node (node (node (lf 918820095555379338) (lf 8781541973183208931348) (lf 918820095555379338) (lf 918820095555379338)) (lf 1499191) (lf 15504007335) (lf 14227767336)) (node (node (lf 14295474325) (lf 7674611231267590848538) (lf 14295474325) (lf 14295474325)) (lf 117111747289283) (lf 1859795) (lf 117660227125306)) (node (node (lf 12819112095) (lf 7674701315354766327856) (lf 12819112095) (lf 12819112095)) (lf 14966972619) (lf 3211543) (lf 9372026971011221946454)) (node (lf 129205167038635) (lf 1777879) (lf 3252619) (lf 1103500666699710496))) (node (node (node (lf 1302663) (lf 7305631311597431685142) (lf 1302663) (lf 1302663)) (lf 8120623145) (lf 925803) (lf 1053967664244621352)) (node (node (lf 14563860629) (lf 8781541976481743814682) (lf 14563860629) (lf 14563860629)) (lf 15503909063) (lf 17114783927) (lf 131955623329876)) (node (node (lf 1008894837821505680) (lf 8781532989073698357310) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 132506252353743) (lf 3457321) (lf 1103466580228128776)) (node (lf 95119165653132) (lf 15101321431) (lf 98965106622504) (lf 1103500669518282826))))) (node (node (node (node (node (lf 548883) (lf 7674584199774221926408) (lf 548883) (lf 548883)) (lf 7449485359) (lf 123710025162911) (lf 12080701492)) (node (node (lf 1695919) (lf 8781370837496880168982) (lf 1695919) (lf 1695919)) (lf 1414164371814629418) (lf 925773) (lf 112161729380396)) (node (node (lf 14563942549) (lf 8191327230915257237530) (lf 14563942549) (lf 14563942549)) (lf 1777863) (lf 206716307161176) (lf 126458199326806)) (node (node (lf 6644080675) (lf 7969930293024530235454) (lf 6644080675) (lf 6644080675)) (lf 123709085556881) (lf 3391803) (lf 1103486371437723656))) (node (node (node (lf 188423) (lf 7453205258689818394636) (lf 188423) (lf 188423)) (lf 62125695672361) (lf 1585320401054597152) (lf 16107233392)) (node (node (lf 11879456905) (lf 7305766419586253045782) (lf 11879456905) (lf 11879456905)) (lf 140200551866543) (lf 140203773485287) (lf 116560312827956)) (node (node (lf 12550660251) (lf 7674755349754201849888) (lf 12550660251) (lf 12550660251)) (lf 15772246211) (lf 1148553160883421374) (lf 16107110512)) (node (node (lf 125906229436579) (lf 8781623065464292442182) (lf 125906229436579) (lf 125906229436579)) (lf 1728707) (lf 3342663) (lf 1103496267310956556))) (node (node (node (lf 1155211) (lf 7010555462912068419604) (lf 1155211) (lf 1155211)) (lf 12550856883) (lf 15504007331) (lf 10469965852)) (node (node (lf 14161240211) (lf 8191327228716233981974) (lf 14161240211) (lf 14161240211)) (lf 15235342531) (lf 132507191877809) (lf 8855491096656953032756)) (node (node (lf 2214846487) (lf 7305793452179133595690) (lf 2214846487) (lf 2214846487)) (lf 6376005711) (lf 3244301) (lf 1053958869091172436)) (node (lf 1035927981061849222) (lf 9076798002144061571222) (lf 3277151) (lf 1103512760522489876))) (node (node (node (lf 385041) (lf 5903651740395191353366) (lf 385041) (lf 385041)) (lf 100617327796375) (lf 1892581) (lf 15704342568)) (node (node (lf 10256777031044682629126) (lf 7305703371390492999706) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 15369674949) (lf 2007253) (lf 117661435084876)) (node (node (lf 14966579351) (lf 7674737344151785357360) (lf 14966579351) (lf 14966579351)) (lf 62128917192781) (lf 3195163) (lf 1035953266674679908)) (node (lf 8633913990596238000266) (lf 14967005339) (lf 3473785) (lf 1103492970386636836)))) (node (node (node (node (lf 1335435) (lf 7231979435594699227144) (lf 1335435) (lf 1335435)) (lf 7449468967) (lf 17114587351) (lf 12214951990)) (node (node (lf 3288473613) (lf 7305676347593705472022) (lf 3288473613) (lf 3288473613)) (lf 104466155454634) (lf 630829) (lf 125355869110316)) (node (node (lf 118757994446996) (lf 7305703374689027883040) (lf 118757994446996) (lf 118757994446996)) (lf 1613961) (lf 69826438225983) (lf 139652339056726)) (node (node (lf 12013838499) (lf 7674737355146901635140) (lf 12013838499) (lf 12013838499)) (lf 16174948497) (lf 3309887) (lf 1103496267042521096))) (node (node (node (lf 1237127) (lf 7305676342096147333132) (lf 1237127) (lf 1237127)) (lf 132503030833297) (lf 1013431976446263456) (lf 17046757502)) (node (node (lf 7674638256168252833928) (lf 8191210135125922136086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 860289795624386718) (lf 140203773485231) (lf 126455917625396)) (node (node (lf 18143888236557) (lf 8781587015776552484896) (lf 18143888236557) (lf 18143888236557)) (lf 44535388921869) (lf 141304291786976) (lf 8855401037858544992332)) (node (node (lf 125356406513826) (lf 8781623067663315697738) (lf 125356406513826) (lf 125356406513826)) (lf 1531272257522515988) (lf 3342667) (lf 1103466581033435156))) (node (node (node (lf 42334217805837) (lf 7674701299961603538964) (lf 42334217805837) (lf 42334217805837)) (lf 3557072917) (lf 6778806341) (lf 12080021544)) (node (node (lf 10182836931262867980292) (lf 7010483408616565243930) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 55531042086981) (lf 2023669) (lf 123157516910646)) (node (node (lf 4228112411) (lf 7969885246033140170794) (lf 4228112411) (lf 4228112411)) (lf 6375989319) (lf 3293455) (lf 1026938370838528086)) (node (lf 2751782921) (lf 1777753) (lf 3514795) (lf 1103500666028621846))) (node (node (node (lf 1187979) (lf 7969687076654419230742) (lf 1187979) (lf 1187979)) (lf 855784546461073558) (lf 61030076604459) (lf 963886874261880872)) (node (node (lf 12282159251) (lf 8191210137324945391642) (lf 12282159251) (lf 12282159251)) (lf 12027736546106338197510) (lf 8121147479) (lf 131955086458956)) (node (node (lf 10625756950164884652048) (lf 7969930285327948841008) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12396716465226540220432) (lf 3244321) (lf 1080990362460094566)) (node (lf 97318390292645) (lf 14899888282) (lf 3416479) (lf 1103496269324222506)))) (node (node (node (node (lf 873787397950750854) (lf 7674521151578461880332) (lf 873787397950750854) (lf 873787397950750854)) (lf 12819243183) (lf 9371954918370892693662) (lf 15033171975)) (node (node (lf 3288604689) (lf 7010555464011580047382) (lf 3288604689) (lf 3288604689)) (lf 1564735) (lf 69826572574823) (lf 139649520484396)) (node (node (lf 85231410240267290920763402) (lf 7674701306558673305632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 972891882010476680) (lf 141304358953199) (lf 139653010145376)) (node (node (lf 15235080355) (lf 8191291225207982391364) (lf 15235080355) (lf 15235080355)) (lf 5839167571) (lf 3195205) (lf 1103463281961631756))) (node (node (node (lf 9740061023700435124228) (lf 7969930265536739541004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 131953275011216) (lf 6913040483) (lf 1008922873824018516)) (node (node (lf 1812127763) (lf 8781532967083465801750) (lf 1812127763) (lf 1812127763)) (lf 1597507) (lf 9372026984762366017710) (lf 139650057355316)) (node (node (lf 88521223397517) (lf 7969786164642314584102) (lf 88521223397517) (lf 88521223397517)) (lf 114362968260804) (lf 3514795) (lf 1080976068808933452)) (node (node (lf 88858040197222780681601030) (lf 8781650096957661364312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1098995421161226388) (lf 3293521) (lf 1103475377126588436))) (node (node (node (lf 112711552868493) (lf 8781532965983954173972) (lf 112711552868493) (lf 112711552868493)) (lf 134152566751380) (lf 1099004218327990436) (lf 98964099989544)) (node (node (lf 14295408787) (lf 8191075029336124031002) (lf 14295408787) (lf 14295408787)) (lf 13758931139) (lf 2023651) (lf 12214796342)) (node (node (lf 6375858207) (lf 8781623050071129653290) (lf 6375858207) (lf 6375858207)) (lf 14966989007) (lf 3227925) (lf 1053959968602800214)) (node (lf 1400875) (lf 66526963769429) (lf 3391859) (lf 1103472079396962336))) (node (node (node (lf 1302667) (lf 6493974572352735019030) (lf 1302667) (lf 1302667)) (lf 1107989974220062870) (lf 130857656139946) (lf 117655797940264)) (node (node (lf 7896026205551422750854) (lf 7453376403172240179226) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14430036163) (lf 7986798679) (lf 123159530176596)) (node (node (lf 10805813393) (lf 8781623053369664536624) (lf 10805813393) (lf 10805813393)) (lf 132505178595533) (lf 3260709) (lf 1144046255204139120)) (node (lf 792728653582860428) (lf 1826911) (lf 3441023) (lf 1103496271069052996)))) (node (node (node (node (lf 4630618117) (lf 7453178237092054122508) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 53332689952801) (lf 15301959780)) (node (node (lf 10805715085) (lf 7969786155846221561878) (lf 10805715085) (lf 10805715085)) (lf 11732696719070564040734) (lf 132507192090831) (lf 1080958476622889004)) (node (node (lf 10671595675) (lf 7674728328156437577760) (lf 10671595675) (lf 10671595675)) (lf 13758980291) (lf 140204310388927) (lf 131956831289446)) (node (node (lf 55528894308389) (lf 8781560015069509140550) (lf 55528894308389) (lf 55528894308389)) (lf 14295916691) (lf 3211591) (lf 1103472078054785036))) (node (node (node (lf 106507) (lf 6493929535256949604372) (lf 106507) (lf 106507)) (lf 12282405043) (lf 15369789635) (lf 100066027552796)) (node (node (lf 14161191059) (lf 7674755344256643710998) (lf 14161191059) (lf 14161191059)) (lf 13356277955) (lf 62129856716849) (lf 8265105214304626065460)) (node (node (lf 87971467575444) (lf 7305703380186586021930) (lf 87971467575444) (lf 87971467575444)) (lf 114362968211596) (lf 3260681) (lf 8855446078252865290324)) (node (lf 127005875298467) (lf 52232641372183) (lf 3490133) (lf 1103492969312894996))) (node (node (node (lf 918828891648401546) (lf 8781559987581718446100) (lf 918828891648401546) (lf 918828891648401546)) (lf 4228309031) (lf 16040911015) (lf 14362001448)) (node (node (lf 14295670933) (lf 7969759136447480545306) (lf 14295670933) (lf 14295670933)) (lf 125907840311491) (lf 1859763) (lf 123157785346106)) (node (node (lf 14966595743) (lf 7969849220534656024624) (lf 14966595743) (lf 14966595743)) (lf 16040714443) (lf 3227927) (lf 1026943868396666976)) (node (lf 129205167022243) (lf 15101272277) (lf 3375481) (lf 1103503965234642976))) (node (node (node (lf 1433735) (lf 7453205264187376533526) (lf 1433735) (lf 1433735)) (lf 8120606761) (lf 876645) (lf 1080989262411497512)) (node (node (lf 10805764233) (lf 7674755346455666966554) (lf 10805764233) (lf 10805764233)) (lf 127008023044291) (lf 16577781975) (lf 14228062292)) (node (node (lf 1335331) (lf 7674737351848366751806) (lf 1335331) (lf 1335331)) (lf 15101206733) (lf 3178801) (lf 1103469878763061256)) (node (lf 96768634421388) (lf 15101321423) (lf 1105960) (lf 1103500669920936016))))))
set_option maxRecDepth 524288 in
private def p15302 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6640cd84e294af062c0e24a5582c60a340954a53815229460ae8088949f057c04445f18be2177a526ca49011201241494a4b88de0c62524c04b04360222036c02700d9291e2958520948b111411bc50109c508c611b80730461222602c814284c309844444a43872e0f441d745bd872e16f22fcc4250b7e17e22dec3d10be60ebc2de85f69483036c12b4a3f817604aa51ec39b076128ee05183929473137c22b4a3787360eca51ac241052528ce1cd83b69463090412b4a2f847e28a2516c50304e528ae296850a940b14b45024a298a0603cc1394a2783ba0a4a512c32307d9288e220843f002d109e1eb83af075a032c1668143067e05ac1b2842693cb08b44f24a21894a022250fc0dd076528760ee847694370d5c1c8808891df01141a685a885430a14150487190e2053450d487190e221ac0aa88ee90e3054c0a7815710e110ae055842a943705440a788ae923b15142cf454f89d213940d74543888611d214dc2050a9e163c14d401f811e0cc400f8542904f209c199891c881b10340b0c3a107d903060b080c10255285e13080e494230f8c2174a0f8292024a0d8c0bb02b204d40954091836206b4121825680a7024400f833300a5031e09580c707d927f62258a16858f13f429042c5858e0b1427149fb894614824fbc23f04a926fe05a85da937b127423c45ef805e283a2f6c019007110ae215817c822f0a140a781168aaf05a42ab44b9897612e4221847a8bd70ae417645e5893e02222eec0b901ed176e010824f019d155e11189be8a8f10f423d405180a2033c2ab85468bb306440d6453d85720bba13bc55b13c509be13784db04ed00de29e80368a8700fc2a145d3868e27ea18dc0450635173e01f89f68b9b02a44de45c7828e28420dbc03f13f900de01280368077009401d41178082045a014c029036d014e01f80528233010408c411d80820472178c02b05e10bbe01582ee80a300fc0284319808a0c62176c02b05d90bce01582f28237010408d41bb805206ea0dcc029037103b601380ec81cf009c07340e9804e03a2075c02701d5039601380e48b8b17942ec45578bba155a2d4c5eb0bdd00262f580088b2717ac2d445838b26160a2dfc5cf0b9916e62e785c48b2f173c2df45918b2216e22c2c5d30b8d15d62e985848a6317b42cb44cd8bda15d20b6c5db0999002629880088127024c012816c94330a140a7820b0535276601489d893c702dc01389e280c3011c030405f808e017a12cc4e904b1070e01881c28653013419441c78062071a0e2c031038907a602581e883c3012c0f041e38096078a0f2c04b03c9079e02581e68767139c1d940f7805e03da02ec04700b9115e27284568773139c1dc43b589ce0ed21d8c4e707610ede27383b684af13a412b425b89d2096a12ac4e904a904ae024812a938313a44e0416d82da00da50bc449002d0c0601983008b1b157c2c64a15882e17261d083f28b1f17242c745af8b2216ba509c381066d284605980e4941f056c0444a0d802a0ba2505c18b0359282617e83c8940f029c10a8234815b02b41ab80888a87150c0294a05871610d22acc5d30ab1280e25f836e8bab17540b8431b857a0c6a4ecc20913b116ae2f685aa9403012c109808893cb08bc044406d80da279407349ff806208540444383870602224fec01900a5152603685490bd616c41b745518aa201b218dc46f063526ee20f89ba8bdf152403645d78bde175c2664039804a00e24fdc41f06e127be287829e93af01b44eb81708ad3157c2b445998bba16622d3c5910b4d15ae2c785c90ad5150e2a1806c937701b41b889bb0a9105b64f7816c93f3062c0d549f7804a022c028803913eb14f42a349d38062274a2c3c5ef0b0d17562af856e8afb17542be45378a6e16fa4e9c21513a5153e2a7806c939f17142e785f88b7717bc2dd45f389e60fe428a45f18be617c44e749f3813a016a4f8c169011127be2b7853d8bba14f22a2c5ed0a89150e2a485eb0a85016e023805a8a6b169c03685350aa1152e2a5806c93db01b4177854b0b4317742d049eb816e15324f4c15d056915362a6806c8abf17742af49e78e521c8c24c871e93cb157c2ee854a8a9b15342b080e48b0308ac299c5330b01156e2f5855a93c7053407245798bd615e22b3c5ed0acd16762f5859c93c3010c101809713bf05b403689d793ae15b22aac5ed0aa927760c181a1849e00840d0457b8a6615ea4edc21f04e927660c481b693af17ac2a449d58062087c4e9c18b03851cfe018821f03160712289c4eb0a260ace39f850685630acc04182b0832f139c17183b0832b06540cb84e28a6f14dc2f449d181e609d24e7c4eb0a29273606d89cb89d208fc12b49c98222271e18483c8938b064400b45e389ce090406f82568bb3176426645bd8bca16f22e1c5f30b85172e19183368b13178c2f285ca831f063c0c682928aff0a44149804b031a086c0f1429d840a08ac14e857f0bd616224e1c5a30ac3174c2b049c184820952040c07b0102005a0c8c18f0322138a4dfc363011126f611a808302f926ee2f585b0879703540d18016878b0f2c26c83c48e97069c00b45d18bde17421c6c4d30a150de61bc838d01111cfe2ef87398be617c21cfc39f0e7e0f4c3a5439f87aa0f5c39c439d873a0e7c00b49b9937209f436683d50d9d26e632f83d50cc1) (q (ReplayFast.packedGroup 6 0x2cf61a283bd0bd52cee0258219011107961a582bd05d9066e0f281e1033611d259cc43d08ed2afe3038abf0c552cde2218a1c943f168c2b080e68c6f0f3c50f8636966b0f8451b4b33806200bc26f84d704e914de29b8506966314a41044b2f8b7629ea596c50114f12cae1738a3c9653272c0d742a1829e0a82153c529054d288602c833c88530574214454d804e153214dc149053500060138000886714ac21944b389f212cc29144a389462882219c401086517c62f88a6e964f011c026833c964b012402683f2955f01fc5574b2381de09d2590c4df09ae09ca572c16905692b261d182ca8d43140c57244f789ee1a82352cac90d492c7e0c585f8948b08fc5224b1b809a2c6a58ec357082d050606c812302811d4e091875294e30e845384a15942a0fc258dc2c1002d2bb62728b1509ca2abc5764b1981e617e45168b17843e07122b5c0b5022e15ac1504b15847e29c2589c31f066d2c363a58b0916190afe15f8b0896231aa4587c27f0cbd2b6656c86a6961b036412b4aaf8a062aba585c0d9002d2c261218245002d01fe1248b0880fb00c403f807c9613092c00b422184420712583c13702720452355c6e105321b5a330c6610d551ade08f8173027d144628886b6960b140c1d2824b09c52c0e02c833a960303cc1374aff81b6096a57ec4e104e11b6e36d82990d952bee05e80bf09c52ae60bb8ab895f309f43064af784fe19a2330c6610e2901f6017807d056a09ba3a9c3a907dd1a86276875284f309ec13c86b484f709ec3504a05874e0ca21c8c37d072229321c3c3e314090a9e15384a50a450dd61c3837501110ece06e83b2858f11141634a1385c6284a57ac447002d0a46092829085bb0b741db49cf939e0f02579c5910ae52bc6071826e8d23123423f869094c7298c2ef45f98a0627421c1c5f90a290dce1b9838295df0b14180407580ea105a576c3a30e952bae1d18ac295d30e8c17b82ca95cf09045204ae58746138a571c2e5066d2b861ae832880bf04fc0a0809f00bd08de272843b046d2b7e13d82798dae09e4335427b84fe09ec32c4ad984fe197254dc2e71535262656c89890842246a56cc41d0836245a4c5c919130e107c4c5410d8092011c0a0409d82ee050c04e810c93d7009c4f5473595b2120c23e869e8d3b1a7424084830d311a7634e848f0e692b7612382a505212b6e12382a5051d2b663b984890d39111e280844709c52b5e26f828e957f09fc2ff4295848e0a52288cabf0e5513c624c84f10a212b56280827487d70fac2714ad38a0603cc1e34ad184fe198a567c38508592b3627f82fd07852b2e0cf866a94a70d54216466184fe1982358ca530d611a86350827d0c9d2b2613f865a958f0d541af84ca958b0ea409483ee8e9f1d7c1e8874e94e70b0c1ad83288d8f11ac3638a5308fe29ca561c4fb09c5162621285890a0d2b061cd83e1032d2afe13f866c957b0b9453e4abb8746005a55cc1730111109e2f085e90b7616fc2134ab793ca132a55ac4f908c92ace1d280169563125c2894aaf874a138a556c09b0a912aae13e866695530bf45494aa787a60ebc2cbc5970bd229ba552c0e307812a8e2f485068ed711fc23e876a94e7198c13f871a94a71c9413f86669007124c4d947df832608640f446c58d8a106c21087de8ed31dcc24287688d8f1ac423f86ac8d8b1f7420f880282b305640be46c38d8e1b0c23e86c48d8f121423f86c6806f025401b4535869e14d2150c20b0541285e2738a72842f085c52945d382a6285a2e7c0990ba50c6e1a5831a803300642e7442b82be10aa2e3c0270b8d2a86120828e951311745444603891e180a54fc12507e12a761b1821d01112a6e1cd80dd076d2a661238270878b0f741e24a97802206ba54ac18b038d0bc6270827483770904148418185720bc2014c181039200a20c4c18903752a4e27d83a1081e0f0a3a2c52b0a4913de27b84ef09e61dc2053c0a704691cce3a282cf0e652a462108370951f027402e4a8d831a06b2163c447002d0ace27582b30a210abe15a82c7055d12de224832108e912d625a8087096d2a2e0ee81f89513135c26884dd032a18e610a81c48a6b010401583bb02a214d42f546378c7218dc1ea86348c730f5c1e98638950f0e4c18b4a85826e0172541c5290a1506e622d81b88003168c2d085610a9600040734a8189ba135c1e44a7f864611d253ec059067d29ee1cb83ac947306a451c825494f300c4017823f04e906e60c0820f037100de1b680370b6927ee29489fa885302a40be84290221277e0a489de841313f429141bb841206ea206c31d081929de0df827094eb00c40e2800f011129ce1cc8a718a06138a537c4eb0a0d29b6191833c94d710f40ec847694d301640fd4a6785b6005a532c047009606a40fe4a638b860f02409c04d00920fc2318c631102e0cb44094631865e0cc445a416d82da165c1d64605891e18c21d9c3e10765180e026804b0916120430185470c0929860268047070a0cea319c04d009210041f84631809a012c241848d0c61170602680490c65160e2c185c08c670e6c1f946318c66151c3184a5f809a01241d0840f07e927d6026804b1379003603b800d01ee013402485c8836f006401c89f5036d17de274850a8a6f14dc1d745c58b8a17da52ec49d0995296e10c81930389296610a8a568333) (ReplayFast.packedGroup 6 0x1ec41348a0f0f71022e3f789dd0f8100e609684e90cc208940e88279003207c4023801b006a1354284822d160e044c149802f01e203cc00780250fba00e450787ff0fea131c05682ae8073134c362835d07e500960cf83fc8033089400d819d0a1213a411781fd004a0d9404a80390a72156c00c808b03a204bc3d4863d01a21e7421a880081a305e4274827904ba19840cf841b060a1eac3cb815f01f205f43cc813501a104be0e88095003600e42a085910a7615542748abf025e1e7408381010f2e1e6405985da825f025425e85cf141e1eac3d0816914920d041ae830d06de1e9419687a281a3278c3cd408b825a00640128095044a006c01c853b099a15541b2864309ce13a40f581d101160b3419f8a0d09ca13a40d0824f000a195420180d0811704b427384e901c21e5c0d0824f060a00140c3818501a2195c1cb84ef07a605b200cc025012a089400d80390a7e15d427481eb003204b413c81d104ba04bc045824f050104be274864309ce0382045c1eb004a02540db832f044a006c01c853b0a8a014c29c8579033a07f427487bb0f7e1b1c23987c7060611a43de8b0f0f6a072c0dc40258c86139c27481eb004a0384096801905810096112819d03fa009432184cf09aa1424117822d03d604cc3e08797098e00fc04580190bda1f1c0968539025e1ec421585210f8a0d4c0ac87af02a216a4108820f0f721ed40ae89e900620e440be415987160562097c12d007e04bc3d78a550f72052410885a911de0d4c3df83e90f8904ce112819d03fa08bc0f5821702650ba61de8176842f012c01a84cf09aa13a413c824f03a20dec2fe8a0101e2085c085413389ce13a43d38019025a04cc09887db0fa60564127830503a2195c32983e307a61ffa160c4c90f4d089611287e103de13445264225844a11bc3cf808b03d606dc19584e509ce0cbc19987e70fc60b04174446f898607c426884770fc10c66196875f08de16cc2d583188fc313a43634225844a1f82526c4c308ed283607087968ebf0cb45a046c189ca139c506400f89ca13a411789e51402011c00781fc8d7b158429f803a8c8713a4008822d08d207145b181ba833f139c274819f0c860f441ea86bc8c87067c27486c10c85067e2728a4d0c860f4c3af819f0cf5293627284e707a20f5452641bb899e135427481ba880b2d94202866096cb13a43ff86c50cc12d8e0778278842f085c1394b2784e609e2360c3d30d812c3e52d8a5903f92b4e12e82789517040c0ddc27504f1049e09381ba80db01b4000800705d92a260ba842e946b05d42184a29938e0222062c0c5025528560bc838693a3036c08649c9872e0f4c1d74605808e012c0fe400f801e06ba301c6050c061a1a4e3c07b00ee01340248a148417082c2a6498b808e012c0fd44b9897211e23f9c2e5164d1f66026804b08f51cee097816e8ca3012c0248a3487ff004c1d383f313160fb218ec31d07fe0fb22a3c04b009a151a327c1dd151607f4050805c8c77077c4e0463794b62a2423b463587aa1f62182c63709d21aa418280cb09d209e407983dd021d0c1631b830502ee13a435483dd0fe618d43274637819613a42fd827901e60f7426784d3139118d626784d303a61e4407f89c688070b3c3284305860a100c2fdcb0f0e19100e27486a8860b02a406583dd014b133c27484d504f227440188a29080602920bbc0cb079e1f6418285fb0c6a02960bb8b6309d209e40be80f3014a04420bbc4cf09aa13a4269810d02ee09e40798a2913a22b4c1e4821f06c22d9231ac30507fb13a439d83fd0cc117ee18283cf09a618d42fd86370c751fa617d83c881d302cc07447e18fd213243f04305860a1f62526c743033e19ca3fbc4e904f11f661e780cb022a0f3c06584e9021e1f6439d80f304f11cee27384e90cde1cec13f86b88fb30eac18987d9079e142421a84e90fed1f6618787d88fef0c3c3fb88018842198239ec4210fd1190e27284e709d21cf4338819f0d7510161e786c50fb61074210880087fb0f5c3864305860a05e41fe8642860b0f3c284842d02f2133c26983050786190a201cb67099e1354269863515a627442028403043e293415a4b678a1205d40b484308827104c4fd4b65957202240b2813e96c7133c269815f02b60f1a31ac4cf09a600bc01983c88c1705ec21a45fb89ce13a431a85fb019a182a321c4e709d21bd435480cd0c852d86221847683bf07740ef81ac96bf01540ff4b5d95f6005a5adc24304a92abe5578016953f0c8c54f441589f610542924b59829a05140a8888496af0d141a4896c96ab0e645a9c50301e60f225a8c4e70a15273e27989cf0a29150e1cb84f30be60fe41e889ce87d70fac149449b8936150a57ec4d915f92d3e10e81e8969b06640f049d782c60a340634205840a275a435c14910d52d2e15e834b05dd262e0b2812a9037010c020881a93130d241a888328bab051c2ea80e4843326244c54193832608640e1435b86b60b0c1804b499512296422b4b4786a60d242114b4586460fca5a1c40107dd294e1ff8a5307d9096e06f825a96830d0c1b74b1f9612005c06a8256954f0e5c5534ac7847e2c7c58c43b781be0eda2e2c5c50a2929162748a44893f2b1c24f847493e30e244f84a3b864e0fb219ac3351475058620781609407026c5014b3f8316070a1a7c34f0bd5))) (q (q (ReplayFast.packedGroup 6 0x8fc5228af4845f249c1988828844b0ea41d3874a844713a458484e283cf0f7450441e1802a07840f3821d096d085e19189bc8427112c0cf420f802206b2105c49d0a4507c625085e483df2c2412c41e581e60f6c0f181bf13ee07941d182ff0791079600b80d51651078e11f85f8839701341ae8a4e83770dfc19f41b98eb211f43ae41b789b2138413940d985c60ee202fc0d900bd06860ee847a833f0c8c23d40a380b601cc05185cb03c5066619b833d0146016a0cac4df09ae09c20c4c22314a105de04b8176830f0aec525418587aa0f5c37a4183842608d2068c21301a105fe0ca81c482ef081c2a5416f868a051c1de816f000601b20b7c14702db0ef40004167868a14f20aec43d08ad056e20e810281930ea406440ed81da270c0f241598a3e11c4271414b8296024a000c00105d905461de806c828710842ea413b833207a209ac5650b4e0bca097c9c301d5040e1dd834f07f616142d141018b1e0a7a068c1ef0465033e0b580e3021502b62c88564814b12fc5564093868e26ea02ac3bb0e0500e602a81428053220420d8884804b1aac36d83d70d9e0a6436f40218e021c5c1eb872a801f01fc51640098a521052002c00501261fdc12e80d10efe133c26a8009004209d43c1802f02b6003c1a0837b09861e54107802506c20d743c5878d08b60af417785a50af600a40c4878103de1e12012c78f0f221424274842d0f26106c33040218012034400280930efe190c117822d08d21e4428484e709d2134c5878a59008e00e43c08111014a009452985ee8013024c00280d10efe1fdc26784d5045a041c080877904ea09cc018815d001e0c14183878b00121e042348a5880131de412780210ef602cc01383bf0f2610a41ae812d0f1a11a40678045057a07142a9817f0011024e2748279020603442748315025e03fc04987b1015a1f72097c3150612040c26784d509a6043c13a8273079204cc09d802d02ba003c12e8103045e0dec1878469161e04bc09a413b8fd61f343f282e90f6504be0bc80250f8604bc3e741358a122a3c0be8acf06ba0cda097c0b3049e0084096813702f2033c012855304ee1f52081c02d01a2133c26a84e909a6041407d8109070e1f7413c827504e604cc3eb8025078e0f2417d8169001d03462748ad302d6040c09d810b000a04ec081877b09921e3c3fb812f01a200c432184cf09aa08bc1168273026a118c58781c502a200541a083dd060104d626784d50206001409d87f704e61dec264878f01a200c4321822f0f160d140a8813501a105460a3809909ce13a402381f101c204e43c2812d0efa010c05b89e30a9a157c106856f0f2a05bc2ab841f0f2504ee18a812e820704bc06880050206038c1e787f701fa09a43bc8305027604cc3c0413b8f0e133c28484e709d2093c35386b5072e13bc26187950a4614442878a6314dd04be264850902d610d40688031027605443fb8269025d0546274813304f203cc0a8412f8a1205ac21a812f097a1fdc3fa87ff16ca03c40a48099001e0d041b0836306ba1fec18788050ffa00ac3fc8211008a0cb42a4413b82d604bc0688643099e135427384e9045e08b408780e10266181409a81f100b22c9c0b581330a1210d426884cf09a612f423481c5002a1b04261847706120f2409d816915c227fc1a081510ffe1fec3f887f9100a1ff404c82b9063105462748661004a1cf209dc50902d610d42748404826b11a4587412f82d604bc089413389ca13a40c581ae81a305ac06880050f0604cc3f684cf09aa13a413c827501f6024c3da80ad815a1982099c4cf09aa13a454540d182d6001426784d5045e06ec01780d10fee03c4007812f04e20e1c03d84e90cc20dec183878f0f16107c3c9835d0aae11a418683370f1a1e543c4832d08b61baa097c02f000a1fdc078800f02d613a43c8809306f620043c740d1837600bc0b584e901f6040c04980d10f8609e433080f10842003c1bd87c081a305ac0dd822f0206024c01780e3099e135427482790cc203c4138800f052e02b418284cf09ce13a40688ad909de0e5c2a1851113f60fdc07cc3c10b722a8a068c07b09ca134426784e709d203442a18511094627ec402835706ba0d8418783370ff62ad43fc845b0e661d9a068c4e70dfd02b627381770c6a02561e886fe812700bc284843508620df40b3800e8117051c01dc3bd01d500de1a28a908037010c1054019881227ea002c4e909ce190c00c8005007207c40238225045e08b40f5827903a2024c08085ef02b603cc00d812d026e05e401287f10f861f540c181a1137e15642bb401b8682074400d817d08320df402e832b007600dc29d84cd0115024e274827909ce00e40238035099e1354269827304ea05744ff809308520fb419286c6812713a413c825d03a2006c09b8469038a00ec0bf85390a76156c26681a10f5a278c3d7403982760382002c387003207c4112801b006a190c27284e709d207ac25e827903a20014070810b005e03c4007834106f600ec29d8541099a1644045809506de122c331400589d209e412e822503a200640f8801b006a07ac0968039000a042c09c80930fa21f2c35e89e28127074400d80ad0f92051404940ad828e024a002c1d1003603f401d85390a7615e42aa84cd015a1edc0d080050bb502b612e81d10036060c4ec81a10f6a) (ReplayFast.packedGroup 6 0x26c07f8843119222dc44a802305720eac169859b0b32163c2da8a1906da21cc19583330766206207fc09b031607141008b17152a12fc29b85b70a6608ac0f589f9047e09cc391871f09fa12643944055831600340e28201152a09741108b1714b618e418a830906260c3c08280fb0946015407f802b0262220443b8887110a21d443d8345013612fc02182b90a6e0c642d8887f029616a2098c02b0262231444e889111560d4404b804302920812098c099068a00ac09888971162229444688af097e14dc15c80430b620c642d488a902970fa40a24131813205240b885710ada15cc2c785a90b220a7c021862306e2125c44a40ff917222f443e88a7113602640a4853715e605c202ac3f7142204c407f8055117a21f444d888f097e02640218617029503fe07f88aa8263230444188c9117622b444f8099029200ac30d84bf012500a638183d30ded00761fb801d083a00a200ec01d11810036006818b08ce06bc230823f08ba04cc0168131008e0f1a0abc04d0aa62c7a098c00d0207062c23381af08c208fc0e08a0b08ba11a4099802d014e07ec02583c6801b119c0c581af08ba1184099802d038601e400680c584a60f1a00ec41f11050036016818b061e119c0d781c300f204c4006829d0402020c505845f032627544e9846908c20c2400e83f70a4e031429e40ff82ae220446288c1117222d41a9850f02b5031655081eb007a0c54189810f018a05e406180ff02062324111c89f0a1e12fc394410388360094380870f07a61d9207fc0ff118103160be80c50832040c12688aa82070fdc43883470446226c44b889f1132040c451424d918a230443688b51122210428783ab050a1b8a081c50f0205088e04d8555117a23244398535116d0076016818b061e119c0d781c300f20074098c39d076d008629584b2803b118c20c818b03860804041807913aa119c0d781931542274c006824d141607ac22f845d08c20c4c099802d00420ea42718223018a0ffc5a18a8f003a204444b8869026220fa00ec5590aaa205c4368891003a21022acc843103221cc00e88948aab026c25f85370b0216da231c18b001a070c041803d062a00840be810e878f138c1d4c3a90aa90a760f383a3156504fe0bc813e8043062c0e18087010601e44ea8467035e064c55089d3001a282c0f5845f08ba11a4230831506120c4c187802d021e15040bc8b1f09c20b2c0f38021082e0fa428680c301fe230443788c91126118c142889f013612fc14e40ff93720f1c38a40c39156225c45685391161008629388c7004222ba006c18b08ce06bc505845d08c20c541848313061e00b407f80fb165214f40c989d30386003427080c31612020c07b8ac9078607ec2ac83e9027d15665898a8e8aaf1b4438d827d0cc5008601280208aa70b24522424f8c62093c2a988148aab0e9c00b4553866622fa2a4c0e3028e2d640aa88d6885b10b4072418992d2243c4738831084206222a1c3d307ae19d22a0c1050a790d0e1a283490686267a29fc16f12d914f60c58257035d14ee13e86d48a7312fc1cf4537869212fc1b8450986a204d200dc153003510b61de813482bf10d40af842c815714ac3a28431015610b21cfc39f0ec61d6c1e8874883b7112c0ed847688df05bc4754145828a05340a38153119d05162378145029e21e2237c86b10cd0f661ec8887028a21ca1ecc14d028e2362098c13108dd0f1e38683d1061e0ee437f42fb829a0bec2d085ea85170f640f6c91d00a5058e0258a9c827b058c14580c4816b00b45ae40a581a604f2047c3a1078d01461a480a4803b007404781ed016a04c402844f785ae2c4a17dc0430406152a176c2fb05d9016e02d833a89e313c4398848f0d3513c6246848b0d31130e246848b0d0d0e9627e84010e8903661f080d8817b1b4424586c880230f74079810f098600441d280bd03ce2c6226ac2e502b9133617e83548993076423c44c780260382251c5030945130e07980e1021d12c636c827d0cd9128e1e4821f836e087c178447380f201fc239449391d612fc484446f8c8211bc32444738a06276c007446f853218fa231c14f029a22b222dc6650cda13c433344478d4a1bc2051c2e5014510ae38c847f0e4509462c182508277136c26a84e102750df606b8016831305141be40ab81560622108c1570421079e27f81e682df02640b74037813200da1ffc31f07fd10a61a48a0287b30d142f5420b8a52082a1ddc1f315190d561ec8b54866b0d5419a434f87760d3a20ac031167509de2958276882713ec2094411807e206a204c02d13890a6e04b829a880b053c2b5440389d22c521fec4eb09ed0fee124844680bb027c02e43b3813e2a121c8c14702e10df6046873a86c3071c0e2825d04021532108c21113dd0bc626c82f086bb0dfc57143598a5a2b3a1abc313061e29f219ec3dd15510c9620889fa860b0e5455281b686030e6c1d9418986b2062217fc39b0bb10bee17d876f09321dca17dc495092e1db2176c7710eee124c3ba41178ba615a408b42e9864611ec23c84dd0a360fb2160c47b08ea087425d417f84e609d410f817e857f08fc57642bd941627da157c9fd08f502be18880ae850313bc29b40a3887a067c0ae8a6d031a07cc051427789f21024258852084d300cc15f4187869a061a127c631116502fe05f8aba8467)) (q (ReplayFast.packedGroup 6 0x1e401a82090a5614a41dc801b01d2054c52d80e309fa05c40d581fb0a1a2ca4226820104ba008c059885710ba06e41b2833503660d2c42f40b382a602cc0764023838a021c039822103aa269c4cd886507260ae405980230656081407240e9931a214c4be83ab131a038c016830902b6260c1de86f48037030c0c58b170c72006c07f80e90612256a074c0ff01d2006c18780c3152a062c58b8221006a08241dc85290a56071403c800d01c604cc0168313061225fc0ad853881ff03fc074801b0316030c31c8a5b152a2c5c110803504120714039800d01c613f40b881ab03f60c3c1dc85290a561434041807904ba04cc016810f06260c240be815b025a04dc1cf84bf11f22164202894c81ff003400d818b018618e452d8a95162e088401a8209038a01cc07184fd02e206ac0fd852b0106043c184817d109624fc09681370166045c47340e98036062c0618a95162e00d40e2800d0a1a080412e80e9061226040a980ed81ca04042b140e981660c2442d401b8316030c31c8a5b152a2c5c110803504120714039800d01c613f40b881ab03f60c3c1dc85290a56149c2868b29010601e412e8133005a0bac0ad83a9003603a44f180ed02a6039405880b31446005c42283e9059503b642888ed0b8e246409b817c81d30c3c006818b018618e452d81c5162e2a5412e8b29006a143411084fd0a4e0824295852901c605c40d583b903f600b4099807905d6056c00d844d0aba159c2d5853101d225ec4288945057202cc011831b05a2261419583e9151e23b4096814d023103a62b1858f001a062c06181c5152a097401a850d0402054c14f401b86a211341cf83bd003603a415c85eb0b3e168c298856101fe03ac0a9884681d32564424893d02a602cc07480ed0ac625842c783e90542239200dc3bd06a212fc0d9831310aa25244bc80b3003608a432f41b3877a113415c85eb0b3e168c298856101fe03ac0a98313109d00d60e081b3006a030c54a818b16520034071830f08d6272c0c5822114b62a545948b39162e06dc1da821185da1ac42888ad9093212541e98750838300d40c580c30442296c54a81c516522ce42268201010e097458b8639001a0c3c1898309037226944b6885d130625444c8809b01660eac0118153003603941a1855d0a6203fc16a82b706560ca20dcc3bd038206e44be8965129626640a9809b00860d1403641c181d203ac0a9885283730ae42ae85650a62169c07f8b3d10c506ce0c580c3152a071403c800d01c604cc01681b282b7140c0ad40358316030c0e28079152a00340718133005a00d40d9c5030612056e1e48a8109c2056a01ac18b0186088452d8a9516522ce4226825d162e18e4006830f033a06cc01a8313061211ac0dc83f703aa07044f341d584422c5c52d89b312ee26344328957134e0d1404d81530166010c1b041c1962e296c17683fd0a0e177c39c81c103aa0d440a9821110c225bc4a980b300860d84114845a84230d4452d84bf128621344b180430166008c15c836101ca0da4102c55d0a620b420eac987097e257a0e0c9a1097e25a20dcc1c10372279a01dc9c3007506e60e082ed07fa141c2f3857d03aa12fc4d089871362143c1df81b883ab25a44af897503aa143c1df8678838326cc4bb898d10ca255c4db809b01660d1c00d402b857200aa0adc6a1155d053e29f89148187119c0c5845f1652064c5b080c30aad046e366870d04fa197a061c0c30236052623f8724823709f423f8666818711fc3694065877a0a2a02ac12d151d00ae015835113d900762808170801b062c1898315001a2a540e28083010e015420c80650186136c27e8503082e046c2358541003a22144618421118d046e0c5800d038a021c02a8083152a030c27e850300ca088458b8a5b0c720c54189830f0832105c0a440c380ca01540c5800d038a088458b8a5b152a18e418a830906260c3c0b881ab035e114c235815b0832021c041807904ba00b410f84a304e6105c123807f147a2c4c28682cb01860fa40fd8a8f025a0704102811b10da21cc29c886e8237053c15082850b16159c08d42059122225429c88928383227c4458869030a0a14370415b8316003454a8b1700ca05c40d7846b00aa0c541848313061e0f140ad4171847e09ca0adc18b04422c5c2938a5b0c7205260a4846d1672052c176870d0e560fe4465414b947a06120a4c8c1119222b411188c680cb062c00681c500f22a54099802d01f609b413380ef1652288c1e34055831600340e28079152a04cc01680551652114c032826d04ce0f1a098c71308fa1c4207fc3ab00460b4a032c00d152a062c02a8b2908d6088452d8b39162e18e418980651156225c07f88b080cb062c006822114b62a5402a8b29089a0714100825d0c720c541848313061e043c098889d1136227c41f888b1132228c5ab802305720eac169859b0b2a16642c7859d0b6a084450c8167114221a40a4836d06d6019424b829e8263003454a818b00aa2ca4235822114b62ce41848313026222e407f88bc82630c540068a9503160154087822114b62ca4226825d06260c3c09888c5118222d4448884105720eac01182d30b3616542c7859304222864461886d0292061c1f488be82930cac1d983e9049d04c602a8315021e003454a818b165211ac1108a5b1672113412e830f068a) (ReplayFast.packedGroup 6 0xa1436e83bd124500ae015813901b607ec0d5400380760974013803f00aa0d44001804112a625bc48089e1025a00aa02ac25d134625344b3897f008a0d344ce83e911f228642c689e2808b010c013804113c20a6c47c812d050628fa001c351077a00060368003000100fe495891f12460d4415c816c8077051c0a98916806f038c10f8079020a00dc0a38153028a03141f4891a806f0974082803701360264488890f121a00ec59e40378692041407184a3010e020c03c825d0922009c0208037025a036c06e81ab035e29ac23581fb0272040425f803f073e10cc108403f91aa278446f40378692097402080e3004e00b4547802b082204042d4854d097e16c40588371083200dc20b84fd147a05c4070403791ae241c01b88fa805702ec51f8017147a2a842634007803604cc0c5802d08c2119c22e81af04a603b400f832b00a204cc187800d0036041418a831306121164230845d0316119c0d780db04a62a3c015834900aa051c0468099005a001c12e80e4800f009c020803f0aa215342d3800705de23dc197881c807f00fc022881e808301044f5408d8036062c23381af04a6117423081330115015602a88270117013427182c901690156197832d104900ae015891f125a138c1f2822e8057051c0158833131220e441b83bd01ce138c05b83e7104100ae0a3803f011a00ac4ca898f06a20542015c03f066200ac4d1899d07ca138a028c01f06560c24189831500360414006830f0266062c028846108ce117422f81af01b6094c5478055136a266441d84e306620f944d6405580aa022c0b7899b066620f2045c991066620d202ac921066620aa028c01f06560c24189801b062a041400680e3004e0c3c0c58639152a296c0e28b170442097403c821f0946008c07480ff0136263449889a712ae266c1a280430666277c02a883c804726cc4d2892f12e60ef404580970bf61c342af86a90ade037c08e401f86120c4c00d8315020a0034071830f031600b400f8051004609740538119038a088410f84a3136626944978973077a022c04b870d0dce157c0cb856f023b06141c841198316119c22f81af1366269449789731332055c1de8147012e0ae44d6834b0001008e00d8133031600b40e18a9500f2118401140a7803e0144184801b062a041400680e3004e0c3c0c5802d04ba029c52d81c5162e088403c8083043e03a404d80ff131a24c44d3895702a60d14021854d0536277c05880b7050604b4095890881ff097406280ff07d224cc0b789a881ff026c071814501fe04641a288fd124a02dc0a14119804e15342a580b70abe23f404588d881ff010c02088e2814f0974071813303161164230846708ba117c0d7825302ae03b41a183d901d2026c05389af133e05bc49440e9829e25da053c045004e15442a685a7016e2d2c47e405194b2085423480a6803f0c2400d8315020a0034187818b005a03a4230846708d211740d7801f01fe281c129813303160144072c1c300f20f1a028c34908b209740ab80ed01ca01441798b4b02ce0ef44c9405180a223dc47882bb0692040446d88f711e212fc04d831880a30d240138041029a02dc028854d0207026448740ff88ce064c1dd810281cb168c2d085610b6a278c2148100803f006c0c580e908ce06bc12980db01aa282c0f5845d08d2118422c849106120c4c01e8315020a0034071830f026600b4072804b01a2064c1dd80b504ba00740ab8475056e29543ef82a3082a0d0400f82ef0b4615844f189010116234a00fc01f131d039622c818b01ca03b602483c681cb03b407f814d01c903fe48088dd11f223cc1de835109c60bcc1f2859f01fe23fa072c027008202dc08c894d131e248c27183e5133a0d340c385ad0b5e157c2a880e5012e09744e9896682330d4407383bd132a254c27182b907ca0bbc4d5859f01ff16ac0c340e7826a039a076c9a31362265c4818549077a060405b8a1e81d31244184831300360c54082800d01c6009c187818b0c722a5452d81c5162e020c04384a301d211ac0d780d501b605c455084cb025613f42968145082e03fc07689a312e226c4496899712aa240c1a883bd012e0bea076c02700a203b207fc04300822382074c18b001a038c54a8b1700362c840828639062a0c240e284a3043e01e412e8a5b09220c4c187813301d213f4293817104e602d457d824705960ec41f480e1025a03fc0718145004e043c08c88dd11f2234c1a889e081d30c5400d8a95001a038c184818b038a128c10f8087010601e412e8b1714b618e41898105061e11b406280e9085e0fa414a814501fe043c08c890111f223cc46983bd06a20ae404b80008233009c02080b713c615742b2855f0ace169c08e811906a2045c0bb892a82332534142897e822f009c1a883bd0bd605dc48f410f92ce25bc4a088e912ba0ef414286dc81ff2c5c0718145004e0d2407f8101008202dc4f183610aca02642d38911121e2cf4486410191ce11bc46640e989222ce41768027082e04c410c815301d203b407fc051097e18a2076c96b12ea05bc48940e9829626c2062c0e3164200b4165801701760fca061c5a7069d02ce27784eb0e1d00d603b86510569008e233845d018a06ba00fc02712ce20cc4ce8923040e0d340a3801e80370c54184800d031604cc18780c30c722a5458b8221038a)))) (q (q (ReplayFast.packedGroup 6 0x22c5af807c82c710ec0b1419d84aa137c122824308ae0b7c00b419b87c6119c172835d06fe06ec1ad89f3062d055e0ab86b907aa1aea0c3c18704fa11f433441898352299451c825505b6025a0c3c46b030d03760d180dc830f11fc2ab41858cfa121434040278046009c029418385c2025a0c0c9d503262a820beca7d014e2c0a0bbc5290bed04f626d813c819f17040674003880e000a074c52b01d1006e144801a81cb13fc07240c389d2030a0b9c4e705fd05be11f8b18814b02940aa416d8e221bec5218708827b138409e8b4282cf1114575403580f200d20b1c4f901fd056e29d8668819b03344e4415787ae0f4c35f41138e5e12043aa40b9822a02e40894089848202245184009855200220aac09704a900ae04b802b04ad054e06f8b34827b100409e8744810f296c043415180ae0cea0a7c4df02fd034e15584a51661032607780d30191053639184810ddd02ee05d857e810f071410a81f880e701cc0438392821f150c087414b89ca10f458241478dca123c34440f581ea05fa0a2c3dd0fd1050e0e2822114d504ee07882a304dd00a60c2802882730e241bb807c81d313f4156840b0a49033e1f08a3701d228f203ac39707f2273c2de83830196033a038c07100e904de273839b09c504d61bd838f00f9043e33783d50ce1042e078826e80db09dc01083e30a56042c036810e81d30b64074413384962c8a064c123019104c61cb80cd04a20eba097c23f139602260448254825b0c9c0d041218a5a0e1421a411d864e11d208cc52f0bed045e25484ab00f9042e2058a3480030004085410f8c1601f2082c25b04ae068c27082dd01550086155802082070454088817301ed02860fc81fd014208d2005c00b02c50406005815a81ff002c1e340ed80160ea2075c00b138903a6005837c81cf002c23940e58016079206ec00b03dd03460058224818f002c0e540bf801602fa062c00b058d030e0058232816f002c0f8400f8016003a05ac00b144502c60058a288157002c58f40a980162ae2053c00b163502960058b0c8137002c15f409780162c22049c00b06e901fe005807e811f002c1b9408d8016299a045c00b13c9022600583ca8107002c3a5407d80160222036c00b06f1005e005801680d70fdc0474069807e2872033c401168628141f84065893a0c8c10b8a7f0336135c10d820a80c7031c1f840558a52142c2678005004629a40c6805503d22d3c10d852280ab002c294850b000a262c53484d1099e1274105849f03b2132c4f8852080a701640fe4019801614a400c8a1b156d01460058b4502520c8c14682ae808b077456b81a08087289454f84dd0646067c4eb83f08083002c1d48a3b002d00fe00589fc8077002c2008633015600ca01bc17b086500ce2008a46806310042958430805f0484052402d8886129c23b402b80162c2a013c0a90305008e02c81fe803f14b42fb400b957e002c310801f0c4e00c401785ff0c5609f4306826f05e22ccc53c8403052e13f430a862f00fa2ac42f183d30c25002e00584670c5617fc01181af165a2be200fc01f08d2188200fc62b0bfe007c011c02304fe181a011c9c115f229e427e807c803f11ac30e801f0916184200fc00b08d6153c0ce861d086e18ac2768033005a28ac1c08619003e184c17183e1062d007e1eb847f0a0e18942f085d108a20b342e5401d88ea11ec10e8b4c8037086c09d400d94b62a62003c2ad0011000e1ed8a88800304cc0c5802d061e003400d8315007a0c4c1848001040201a40358a57167e1164230846708d2117422f825d141606bc06d8253000e03b4001804703ea07cc54783cb06560adc2a9801d003e0ef409782ee803f007c4b6820d127d007e101820712a100760358067003a007c4b48203129d00762d185a10ac216d44f1849306dd000e016818b0266006c18480010402295c59f846108ba117c23381af04a600340768315007a0c4c2348007141607ac12e845900d601a4082830f0006007401189a7133620f40f6801e8047008c05b89e3085a15744c888350a8a014a011c8fd11ea0194411401d80d601a410682070046009c01583bd003900ae47380d111b5009e05b89e3085a15742af85450ade0624068882f00a6251a011c02313c615942af85a70ade007c0c480d1129d008e47580d111bd007e0b38b4b1325007628480ea800f097422c806b00d204cc0c580ed003e0834103801d01a2259c4b7800711d1007e48289b3000e269200ec95311ba2534003c0b70859000e000820114ae2cfc0c58467035e00b40ab40018036062c0008b1708ba2754132826b00060fdc099802d011603b41f84001801a038c0c5800114b6064c233801d035d000600d800d01c604cc0c5802d00021184233845d035e094c00e80e480030c2400680e300060fdc1e281550626006c18a8105061e062c0168639152a0714110825d00f2020c0158295000e0d1c00f83bf000203ac04d80990aca2444061890c803f007c04d8102803f0d1c0aa8027008223f408088d111b612fc0218092800f0554011810f06a6001c491894d12fe025c022400786a605541df800101d6018c04b85650abe24ac2d3811680070c24189801b062a041400680e3061e062c016801f065601440038639152a296c0e28b1700f2020c2518037000600ac14a810f012e24ac485891711a6) (q (ReplayFast.packedGroup 6 0xa9456e89c115b62a64094818b00be296a010c177004100b627780f88043007411f84e9006200840b3802d14be04ba016c031004200740f181bf00c206b40214021806200740218021004f272c0d180d5008e017a010c01d09fa00c402180a5004208fc03080270196282c0198a8d15aa0e5401680fd01f608c4047866b030e00fc104408f8052023a052c0df02e604dc519408f8856121423e874d05021d02032c1b9030900ce11f823700650186233803080bf03b4061404f811e0cfa018c01d006213f4274823f01e60e840bf403188da00c400e823f09fa13a4021873f14ae05c403c80ef010602d41d384e2806311b400e84fd047e09d401380fb01fa04cc27480310086069c0f481a7003a13f411f84e908a6115407f831700de01ec3f98392808727dc00e403389d21762013c9cb003b009c27d801d0482194427480330742103c51881bb058a0222019c02709f60074120865109d200cc14983a1025203ac4e04033804e13ec00e82410ca213a44e08a31031a02fc54684e301d610f405d4027803a0904274802704aa0a44092818f03de0792013c0330012009c0a48556807f11fc0324033804e007412084e9007e0774513828f0252010c019864e807f009c027820f006500ee24e8529026a132a019c01d0482194427481df007e0a3c23d81ab07d6129c0ce4027803a0904328804f0352009c2bf8129010600cc18f82df033100ce23580270012013c0d4806109d200741208651034e058c0c0823100bd009e00e8651009e034412084e9087a138c013850b0646081a013c01d009e069c01380a501aa28c2013c01d009e069c32881f909d20904068843d09c603dc0d480610206058c0c080330462009c01d8a310bba035408e822502b2074c0848107015d00ee118803b024d009e02781a9003a069c32881f909d20904068843d09c6040c0c08033004e177406a80ab023a0234112815903a200f418389b9046205f40c3865882070a3c28f8b3881ef2d4410f85191589029624e811c813b035400b405f807619aa027c9c1003900ee32386f10e421c9c36b804f0d29009e518801d803a0cf402f801d0076103c3a98161063e297c0bb8183010611b200ec03b00be05dc00e80590282274406d8889004e068c00b831f0401007600e8183043a00ec02f8455013a290406d810d048a025c081831f061204aa04ec0db021a0c4427b80a4803b017c01d84e90a16274417481d5003a2a340aa405f80be058404e8a7307ba2a4a04ec03b00be103c3a983a109f6036c27481830322085202fc0f700be02720c1caff00750276004820c80bf017c01d80db021a2bfc10b84e90346027207bc03b0366017a04ec21f0a15017e02f80090d39017e01d80db0d6e017c07b810d09d22a0c1118183013a0894236844303262ad418481028307088c2748a8308da13e422184a70326060a111c2230075017e091805e844b12bc256807c8447036c086801c843f010428d811c803b13a421e80a50a160c9c1d382070039085e009802a8327129c0c98b60807705dc10f803b0446085c22184a714fe0832111c4670075087e004803b094e110c2338a7f02b6121424386e883070c1c23241378b8210ec0c18136807705dc01d41c7838e2a545ad42098e9e1d0a01dc03b031211b2051c08f067101963ab876107a21d1a01dc03b014608240048065036b130c2ab41b18916196a051c46d007711ac01d81b101461cd20d8c0370077002405181b4806318cc018803b036203445a1421d8012082210dc7270407122434a41b582b612242438686824f043c33d867707a219ca027c227036a013c416403784061a64243869e80670aa409340218c6600dc01084a7006508661d08ac2842f1dac3b44215821a103c020421183a2005a106c71b09161bc2102c2050e4d08260f6871a840f135c28b8474840b121438d4203891e122439b420185ae28820fec0df1395074607681d083f7135c09941e183c21f6208ec1ab009600fc08e8016827b0d8c160403b827a00c401d825909b206c45a141f988022b1402041f5892212da0f8c1f10912123438c41f18d2612143474043808607be28e850a83db123434a41eb861610d20e4c44b007e072402581aa83d30b140408aee83cb204c07683ee83c31374592412b89c204aa0eac44903c2070a0e4c4b5007e11c403c81c883a705f436b41d1864e0b2a0e6c2c305ea0b02053c15d014e00720e5c4df0386025a0e4c4490356020425d41c3864211ea015c155034600aa0e0c1c103a2073c49a41bb83760f320e0c807039220220ddc0fd078506e623f847d0cfd06ae23b8479009a00fa0cec51f0a0903ae0c884e301d610fc0d64187830e07340e7880c830f202c0e9893682fb05f4131825f115905f6130893a8257137c165409389fa00ea033c0b500fe285a019c0e909fa024c200803300c60d7c1948067002604aa049c2a5074900de27e8032804303a413b8021012600dc03e402f89da13bc3834009805e0024369410586fe2af2004c17d04f60414004802f09061a120bec02f09021b22082c02f08fe1b42023c04b008e01bc03c823503f502a606f810480ab0f84173845709ba0ed2017c1871555002653281a90339001602c84fb00aa2a0c20982a7001200140d580a9027229a4017818d02f906de13e865a836706a457f41ab8c0a) (ReplayFast.packedGroup 6 0xc9401d4003817a000c011801b0916111c1c083231605000e0118003017a122c0228446800702f400086470046198400d8acb0006122c2238019001617ea00cc6e100321bfa001c01b0046122c223800b09ce0e6c0014023800207b200cc23b0031000e1918003168a126c26f84d7011d006e00084850e4d00661e881308023092c064400b80ae0142001ca2514fe067c5a2807102ca002a000c44d0006006c000800f857a078a003c0bb0c95000600d89cd001e000c226801100021a4402d81f08003001c11f801d000600a428385e10bbe16ec39c85c3091a1a24346868b0d2e290c1fc83970032032c2c483c104b205ac07180008037000c00d848d0d05006e13f80b6803317cc1fc829715e200b2008cac1001f000c2614007803a02ca002c2d7010e0c840f981d90145000e002844d000e000c00e89f7158e28bc01a80e48007001c002844d0186000c1ed80f303ce0bf426982f1037e0402001c06707b603cc281846d0a5a0e2c50a800300220e340bd80e7028a01f2003c005000e007c0238007047e1134236850109d227dc0d189cb01aa0312003cb11000e02e400784691622001c05c800f15b20e5c27780c3000a1134283848b0bc2111c036851100320194036837f0a02006c53b806d06fe140400d827304e203bc22f810e80370a5c2f8851307ee12445088b61166e07644f4401989c208e426f807f0bae0be416b843905960c84358400f89de0014226846d0a5a0e2c1f1800f0a2229bc24585df088e170c1ac812102be0fdc2f882b302f60a5c2488305099608b4084400f800a113423680190179001e057800509ce1134515846c800b001411f8255004e001c2348ac6800f009c23480051396037c00e83fd01aa08fc12a81a3019600a4283847f0bc216ec003811d02d9001e0028027098217da002c027089a00bc08a84690186019c00280070cc22b6428883d709d6003c02c802300a62c3c00d400f87ba03cc281801102d601aa003c0f30152003c03f873f0bf100161ee80f3000a001c0698413002201f4045809f007a07fc0888a9701c100be0138469014a045419580dd004e12f412e8b110cc22b6401783970a0e17842ef85e90b76170c2df8a43010214441fc82b3084a108c1e08b470b8e0264056836e8103009c08a80c3017a034c27e820b093a04340ed84b7055a18dc045813301010296013846907c2139c01380a501b20b8c0cb838114261364270835b062e03ec1398b110cc200bc14b83d50a0e177c39c85f315061442052c0a5004e11340d780bd03b613045a84027889a11b401382fd07ba0e845a94027804e27dc07f8ac1019903fe01380a480cb019413f86c2804f1134236802701fe03f4066c0291622198456c84ef072e141c2f085bb019a016421340ff889a11b45608027804e0452062c0c501fd0456245844680372c042fc829700fe006c0fa8512821f12dc00b406980d207ec50e410d8a52127452e820b0a4205a409c410b855a042a073c0e705ee128a084cb25063a01f2066c4850d66191438580cd0df9041e09e847482070c8400b40fd803a0462020c753008103e619082d708922ba207bc2f903990376087827f02ad02a600a81ae810b0214258801d04f50216076844d010a002413d8651138218ec022821303590216042848502b5021607683ff0a1a00240f080b1010a09ec2fb80a900ae008408d8aa70196037405540b1816209f405bc48d0c9502c6246868480af0c8c4e383a1081a1724512816501ee0cec02b80b1016e132207bc4c5099204e2042ca610a5a014202dc52d00b50146191850b09a613441f683f314fe059425080b702720542022c3230342011426e805080b70e14191833b0b96016c04f808481db122c075c1b70d9100ee045803a814b010c05280eb13ee155a075c043014a034656886ac814b029406840e98dce1bcc55386e481a3122c352406b80d61622033c4cd00cd033e1f18092814b27dc05240bd88fe1ac2057c4e707360fec06740198a5a13f4074849d13ea034c00c8520814b010c0d8827d017902263288088810f11240e1407589e601d2020c8130081019e27383990a0603cc1aa817f00ab0bdc03f404388ce010a01fc03f010d010e23580af01a20294021806700a9035e332827f0d5d034605283df1655030e304827f0c01019e2a3815d0296019a05fcaf70d65003627e82a5001a2b6a052c0a508d602be0a6848708fa1bb2052c031014a02e40188ad9014a00bc235815d059a141c2f085bb14f602fa052c15d0086029405740c188fa121c39640bf8e16121c37340a5829610f42a384e5014a086205dc27f0d0502be2a3815d00860b6c03f843d0062139453880af01732b641e98b10815f0574166803115b22c44288859714f501561f0846b05ce139402a845701ae137c26b8441087e02bc05a808103d203ec0378a86815f13740a740a7861e115a052c2490119028622b80870329019e1708066811f03040bf4085861a07aa031c30f061a045405c80e080c30c8c53f81a105820d8c042806280bf05d40bd80b6808700c413d403f94b606f40504033822e0472018c18913ee2704019803109aa0022019c547001100c601884f100620954122824309be136c27084e9014e1a72018c1b504aa09141218009011a0572010c65d04fa1b2a00ec01d139a007427e80210ca2))) (q (q (ReplayFast.packedGroup 5 0x119c30f4007800601ec03b8417000a00d403c806f009a012453a8afd07e9001600180c30c59000e00384670006006c0024007800a001c0018027034e00ec04d4007800600140b78015025e003a001c00708ce000a003c005139a000c2358003000a009c0d38017000e008c017801101aa023405a809d003a0ff4065800d01d2051c1e9848f0d1500360a385070bc216ec4e4802d001900be001846b000a000c0038023006d00b607b82108047005c00280270006069c00e8007047e0b940cd809d07fe011c09d8022804f27dc0024007835227da001c011000a007400080170196001c001401793960012008c1fd0009001e38e8705154e1be2002c001000e00140168011020a28540344011800200b42338011088e0194000846b0059004600283e301260004016800708d6017a006c0c10225001600280f3000e009c272846707ba00340178045163100361ee846b08ce03cc22a830316a600fc1784005800a119c0134005804e001c02b802f000a2c5c006844708d60192006c297004e003454d8061007a0174330800700b20d5c03a851102160aac0274005800e009c02b802f08d60144020801116920012008c027000e015c0068041005e004454d846b00a200f4029800584de03c4077801700aa001402d405394b629a40294057804e11ac02b805080230034008802708d60144003830d005e0c1c03184530422016a031c0b508ad0036013846b00190176588870c801b001c013800d088206940178467014e0b9c172830b0cc20144223806306ce173402e81f714b6019a006c02708ce0032030cad90dfd014e3308051088e0d9c0298143038a08843588073100500f633080dd012a1c32006c06109fa003401e806980aa0142033c043038219aa01ec3ff007901860328061088d0196243805080c3009c003805f80be10f4030405f80a2016e23e86b080af0b9402ac487088d014e06b872080a302fc393404794b62c5c147403d80fe00f2022c055020100ee27284dd087e00ea020c02f014100f600b80ef02662c5c139403b8a0601fc07a8016805f11040d28456805b034438d40278002034400140078002009c068846b004e001c24480be804f000438d846b0435008e18f802c80071c6c000c003000218b2001c003004600044e6812f004e00a60148148805b0e9c5898b1d07d900a6224812c804f122c1ff86f0803703cc007812f13ee0e8c0f38ac680330c9c0838040800700043168003019e000c1f180230002122c223837f090a1c9c296838708d20d640bd847f0d62017c2658637045a01a40638ae5032a11d2001c0010d6a006c0118003017a13f410582ad01a6) (ReplayFast.packedGroup 4 0x1bc40058148802f0a6411e84f5072e0fe42f983d1005d0056006827d006a1ad2006c00d08d600340108001002e1b4450a8002801b008400a800d003a0004004860f002e1b4406d8003004604fc0bc802b00720042006c021002a000400686d509121a1200ac0350002001c3514011824600c408f801500660062001c045000e011c000803709d60024042848d09d22b9c57f8a4100220ac427084db09be091401d83cf007e0f5c01286df008200f42fa851507ee2b341e181c70fb20bdc134802b0812000c326403d8002021452084df047200242c3848b050e00f40eb87d9039500ee024803b0002021452084df00121f6407680f9012d01260238011006e0e5c02085970759010600080851482090c1228009059a0b3c01e8041070203f2023c00106020212022c01d000d010602083368087012c026807900f612e2020c04d020500fe00089b8802f000400b403d800203aa01dc001023500de00084b0806b000456f403188860722017c5c50bea113c597402789d20012011c0db01222bfa010c0010dad006e26a8042802f02142ab401180020082007c0010aad00360d48030800f000413d4005800209e2001c939039e203a000c003000a0004517801d0069000600289cd00060004003861f14ca066c3014007800a00740018001000e)) (q (ReplayFast.packedGroup 2 0x1c52080db0019004600080b0801b05e401c813f001a004404b4015804e142a006c0271455002e005800d04fa005400287270312080a00ac00d04fa0814005c015003e0054006827d08d61c6c00586e1091a1a54014808880170054006827d0e2a054c37f801d0e5611ac38d862d002e1c34246848b0d2a) (ReplayFast.packedGroup 1 0x2c33580050002000c00780090a8e006c0d38007002602aa003c1a7003a10f42a3846b011a00b40414003802200040018009010a285400a852b0086)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15302 : (runProg 6 (evenMask 217) (s15302,get4 s15302 0) p15302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h66 h76 h84 h94 h96 h100 h109 h110 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s15302 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6678,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1129,(R u109 Z2430 109),(R (R (R Z4140 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z329 71),Z7197,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R u62 (R u54 Z2780 54) 62),(R Z5187 u84 84)⟩,⟨⟨(R u76 Z579 76),Z7388,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1817,(R u121 Z3059 121),(R (R Z5616 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z7778,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z2068 100),Z3550,Z5974⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6927,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1174 71),Z2472,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u71 Z363 71),Z7245,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1579,Z2855,(R (R Z5314 u32 32) u96 96)⟩,⟨⟨Z631,Z7467,Z631,Z631⟩,Z1903,(R Z3258 u125 125),(R (R (R Z5645 u32 32) u96 96) u124 124)⟩,⟨⟨Z885,Z7823,Z885,Z885⟩,(R u121 (R u109 Z2121 109) 121),Z3645,Z6066⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7048,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1268 121),(R u121 Z2542 121),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u65 Z424 65),Z7283,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1692 65),(R u116 Z2909 116),(R Z5401 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7638,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1977,Z3359,Z5775⟩,⟨Z961,Z2212,Z3715,Z6150⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7163,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u28 Z1347 28),(R u116 Z2648 116),(R (R (R Z5120 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z491 u66 66),Z7340,(R Z491 u66 66),(R Z491 u66 66)⟩,Z1746,(R u121 Z2963 121),(R (R (R Z5519 u32 32) u96 96) u124 124)⟩,⟨⟨(R u71 Z742 71),Z7706,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2021 71),Z3427,(R Z5848 u124 124)⟩,⟨Z1070,(R u100 (R u76 Z2283 76) 100),Z3859,Z6358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6813,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1141 7),Z2435,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u71 Z333 71),Z7223,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1484,(R u62 (R u54 Z2787 54) 62),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R u76 Z587 76),Z7394,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u116 (R u100 Z1854 100) 116),(R u126 Z3200 126),(R (R Z5621 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z7788,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2072,Z3606,Z5998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,Z2487,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R u71 Z368 71),Z7259,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1595,Z2863,(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R u109 Z644 109),Z7478,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1920,(R u126 Z3292 126),(R (R Z5651 u32 32) u96 96)⟩,⟨⟨Z908,Z7831,Z908,Z908⟩,(R u121 (R u109 Z2128 109) 121),Z3661,Z6086⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7120,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z1276 121),(R u121 Z2550 121),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z436,Z7289,Z436,Z436⟩,(R u65 Z1703 65),(R u116 Z2923 116),(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),Z7662,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1987 7),Z3382,(R Z5786 u124 124)⟩,⟨(R u28 Z972 28),Z2239,Z3756,Z6170⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7177,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1384,(R u116 (R u100 Z2698 100) 116),(R (R (R Z5124 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z517 u12 12),Z7348,(R Z517 u12 12),(R Z517 u12 12)⟩,(R Z1763 u66 66),(R u126 (R u121 Z2998 121) 126),(R (R Z5602 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),Z7714,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2046,Z3445,(R Z5858 u124 124)⟩,⟨Z1075,(R u109 Z2336 109),Z3863,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1149 7),(R u109 Z2441 109),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u7 Z338 7),Z7233,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1496 u94 94) u125 125),Z2825,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z7440,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u116 (R u100 Z1861 100) 116),(R (R Z3232 u61 61) u64 64),(R (R Z5634 u32 32) u96 96)⟩,⟨⟨(R u65 Z847 65),Z7802,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2076,Z3613,Z6014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1230 u84 84) u96 96),(R Z2503 u110 110),Z4532⟩,⟨⟨Z387,Z7264,Z387,Z387⟩,(R Z1601 u96 96),Z2868,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨Z657,Z7485,Z657,Z657⟩,Z1931,Z3317,(R Z5741 u124 124)⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z7843,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,(R Z2183 u110 110),Z3689,Z6110⟩⟩,⟨⟨⟨Z268,Z7141,Z268,Z268⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2584 u52 52) u58 58),(R Z5077 u84 84)⟩,⟨⟨(R Z464 u12 12),Z7300,(R Z464 u12 12),(R Z464 u12 12)⟩,(R Z1735 u36 36),(R u121 Z2951 121),(R (R Z5437 u32 32) u96 96)⟩,⟨⟨(R u7 Z720 7),Z7672,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1996 7),Z3390,Z5808⟩,⟨(R u28 Z984 28),Z2243,Z3776,Z6234⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7185,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1389 u92 92),Z2758,(R Z5150 u84 84)⟩,⟨⟨(R u76 Z525 76),Z7370,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1789 u36 36),(R u57 Z3029 57),(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z7724,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R Z2055 u36 36),Z3473,(R Z5868 u124 124)⟩,⟨Z1105,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3880,Z6478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6916,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1167 71),Z2454,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u7 Z343 7),Z7240,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1566,Z2836,(R Z5266 u124 124)⟩,⟨⟨(R Z621 u45 45),Z7457,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1894,Z3243,(R (R Z5640 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),Z7811,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2112 121),Z3635,Z6034⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z7028,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1235,(R u57 Z2512 57),Z4594⟩,⟨⟨(R u65 Z415 65),Z7273,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u1 Z1663 1),Z2875,Z5373⟩,⟨⟨Z683,Z7597,Z683,Z683⟩,(R Z1972 u110 110),Z3351,Z5758⟩,⟨Z940,(R Z2188 u110 110),Z3696,Z6134⟩⟩,⟨⟨⟨Z293,Z7153,Z293,Z293⟩,(R Z1339 u94 94),Z2613,(R (R (R Z5089 u32 32) u84 84) u96 96)⟩,⟨⟨Z472,Z7306,Z472,Z472⟩,(R u100 Z1740 100),(R u121 Z2956 121),(R (R Z5442 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),Z7697,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2013 71),Z3417,Z5813⟩,⟨Z1053,(R u76 Z2272 76),Z3837,Z6318⟩⟩,⟨⟨⟨(R u71 Z325 71),Z7193,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u28 Z1396 28),(R (R Z2769 u118 118) u125 125),(R Z5164 u84 84)⟩,⟨⟨(R u76 Z573 76),Z7378,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u100 Z1794 100),(R u121 Z3055 121),(R (R Z5611 u32 32) u96 96)⟩,⟨⟨(R u76 Z797 76),Z7771,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u100 Z2061 100),Z3498,Z5958⟩,⟨(R (R Z1124 u94 94) u118 118),Z2407,Z3885,Z6614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6690,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1132 7),Z2432,Z4232⟩,⟨⟨(R u71 Z330 71),Z7198,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1447,(R u62 (R u54 Z2781 54) 62),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u76 Z581 76),Z7389,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u116 (R u100 Z1847 100) 116),(R u121 Z3060 121),(R (R Z5618 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z7781,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z2069 100),Z3570,Z5978⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6931,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1175 71),(R (R Z2475 u46 46) u64 64),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u71 Z364 71),Z7247,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1591,Z2859,(R Z5325 u124 124)⟩,⟨⟨(R u109 Z632 109),Z7469,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u109 Z1905 109),(R Z3259 u125 125),(R (R Z5647 u32 32) u96 96)⟩,⟨⟨Z895,Z7824,Z895,Z895⟩,(R u121 Z2123 121),Z3647,Z6070⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7052,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1270 121),(R u121 Z2544 121),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u65 Z427 65),Z7284,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1698 65),(R u116 Z2911 116),Z5404⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7639,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u7 Z1981 7),Z3372,(R Z5777 u124 124)⟩,⟨(R Z964 u84 84),Z2236,Z3716,Z6154⟩⟩,⟨⟨⟨(R u7 Z302 7),Z7166,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u28 Z1349 28),(R u116 Z2649 116),(R (R (R Z5121 u32 32) u84 84) u96 96)⟩,⟨⟨Z493,Z7342,Z493,Z493⟩,(R u100 Z1749 100),(R (R u121 Z2964 121) u125 125),Z5550⟩,⟨⟨(R u71 Z745 71),Z7708,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2023 71),Z3428,(R Z5850 u124 124)⟩,⟨Z1072,(R u100 (R u76 Z2286 76) 100),Z3860,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6814,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1143 7),Z2437,Z4278⟩,⟨⟨(R u7 Z335 7),Z7227,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1485,(R u62 (R u54 Z2789 54) 62),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z7429,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u116 (R u100 Z1856 100) 116),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R (R Z5622 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z7791,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2073 100),Z3608,Z6002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1206 u32 32),Z2489,(R (R (R Z4462 u32 32) u96 96) u124 124)⟩,⟨⟨(R u71 Z369 71),Z7260,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1597,Z2864,(R (R Z5345 u32 32) u96 96)⟩,⟨⟨Z646,Z7479,Z646,Z646⟩,Z1924,(R u126 Z3293 126),(R (R (R Z5652 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z7833,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,Z2151,Z3663,Z6090⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7121,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z1277 121),(R u121 Z2551 121),(R (R (R Z5060 u32 32) u84 84) u96 96)⟩,⟨⟨Z440,Z7291,Z440,Z440⟩,Z1706,(R Z2928 u118 118),(R (R Z5433 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),Z7666,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1990 7),Z3385,Z5799⟩,⟨Z973,Z2240,Z3760,Z6174⟩⟩,⟨⟨⟨(R u7 Z316 7),Z7179,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1385,(R u116 (R u100 Z2704 100) 116),(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124)⟩,⟨⟨(R Z518 u12 12),Z7349,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1765,(R u57 Z3019 57),(R (R Z5603 u32 32) u96 96)⟩,⟨⟨Z758,Z7715,Z758,Z758⟩,(R Z2051 u36 36),Z3447,(R Z5860 u124 124)⟩,⟨Z1076,(R u109 Z2339 109),Z3866,Z6386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6909,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1158 71),Z2444,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R u7 Z339 7),Z7234,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1498 u94 94) u125 125),Z2826,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z7441,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u116 (R u100 Z1863 100) 116),(R (R Z3233 u61 61) u64 64),(R (R Z5635 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z7804,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2080,Z3620,Z6018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1231 u84 84),(R Z2504 u110 110),Z4540⟩,⟨⟨(R u1 Z389 1),Z7266,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1602 u96 96),Z2869,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z663,Z7487,Z663,Z663⟩,Z1937,Z3326,(R Z5745 u124 124)⟩,⟨⟨Z917,Z7845,Z917,Z917⟩,(R Z2185 u110 110),Z3690,Z6114⟩⟩,⟨⟨⟨Z270,Z7144,Z270,Z270⟩,Z1322,(R u116 Z2590 116),(R Z5078 u84 84)⟩,⟨⟨(R u76 Z467 76),Z7302,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1736 u36 36),(R u121 Z2952 121),(R (R Z5439 u32 32) u96 96)⟩,⟨⟨(R u7 Z722 7),Z7678,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1997 7),Z3412,Z5810⟩,⟨(R u28 Z987 28),Z2245,Z3823,Z6274⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7187,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1390 u92 92),Z2761,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R u76 Z529 76),Z7372,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1790 u36 36),(R u57 Z3030 57),(R (R Z5607 u32 32) u96 96)⟩,⟨⟨(R u76 Z785 76),Z7726,(R u76 Z785 76),(R u76 Z785 76)⟩,(R u100 Z2057 100),Z3475,(R Z5869 u124 124)⟩,⟨Z1108,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3881,Z6518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1169 71),Z2459,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u7 Z344 7),Z7241,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1574 u32 32),Z2852,(R Z5301 u124 124)⟩,⟨⟨(R Z623 u45 45),Z7458,(R Z623 u45 45),(R Z623 u45 45)⟩,(R Z1897 u45 45),Z3245,(R (R (R Z5641 u32 32) u96 96) u124 124)⟩,⟨⟨(R u65 Z856 65),Z7814,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 (R u109 Z2115 109) 121),Z3639,Z6038⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z7030,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u57 Z1242 57),(R u121 Z2535 121),(R Z4614 u124 124)⟩,⟨⟨(R u65 Z418 65),Z7274,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u1 Z1666 1),Z2876,Z5375⟩,⟨⟨Z689,Z7601,Z689,Z689⟩,(R (R Z1974 u110 110) u118 118),Z3352,(R Z5759 u124 124)⟩,⟨Z943,Z2194,Z3708,Z6138⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7154,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1340 u92 92) u94 94),Z2632,(R (R (R Z5116 u32 32) u84 84) u96 96)⟩,⟨⟨(R u76 Z478 76),Z7336,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u100 Z1741 100),(R u121 Z2957 121),(R (R Z5511 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),Z7698,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2016 71),Z3422,(R Z5814 u124 124)⟩,⟨Z1056,(R u76 Z2275 76),Z3840,Z6330⟩⟩,⟨⟨⟨(R u71 Z326 71),Z7194,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u28 Z1398 28),(R (R Z2770 u118 118) u125 125),(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u76 Z574 76),Z7380,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u100 Z1796 100),(R u121 Z3056 121),(R (R Z5613 u32 32) u96 96)⟩,⟨⟨(R u76 Z802 76),Z7772,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u100 Z2062 100),Z3505,Z5962⟩,⟨(R (R Z1126 u94 94) u118 118),Z2426,Z4086,Z6638⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6698,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1137 7),Z2433,Z4240⟩,⟨⟨(R u71 Z331 71),Z7199,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1461,(R u62 (R u54 Z2783 54) 62),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u76 Z583 76),Z7391,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u116 (R u100 Z1850 100) 116),(R Z3069 u124 124),(R (R Z5619 u32 32) u96 96)⟩,⟨⟨(R u1 Z819 1),Z7783,(R u1 Z819 1),(R u1 Z819 1)⟩,Z2070,Z3585,Z5982⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R (R Z2477 u46 46) u64 64),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u71 Z365 71),Z7257,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1592,Z2860,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u109 Z635 109),Z7473,(R u109 Z635 109),(R u109 Z635 109)⟩,(R u109 Z1911 109),(R Z3260 u125 125),(R (R (R Z5648 u32 32) u96 96) u124 124)⟩,⟨⟨Z897,Z7826,Z897,Z897⟩,(R u121 Z2125 121),Z3649,Z6078⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7064,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1271 121),(R u121 Z2547 121),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u65 Z430 65),Z7286,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1700 65),Z2912,Z5405⟩,⟨⟨(R u7 Z707 7),Z7656,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1984 7),Z3373,(R Z5781 u124 124)⟩,⟨(R Z966 u84 84),Z2237,Z3722,Z6158⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7169,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1378,Z2665,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z514 u12 12),Z7345,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u100 Z1750 100),(R u126 (R u121 Z2996 121) 126),(R (R Z5598 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),Z7711,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2030,Z3430,(R Z5852 u124 124)⟩,⟨Z1073,(R u109 Z2332 109),Z3861,Z6374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6835,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1145 7),(R u109 Z2438 109),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u7 Z336 7),Z7229,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1487,(R u62 (R u54 Z2790 54) 62),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u76 Z594 76),Z7436,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u116 (R u100 Z1858 100) 116),Z3211,(R (R (R Z5623 u32 32) u96 96) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7793,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z2074 100),Z3609,Z6006⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,(R Z2501 u110 110),(R (R (R Z4464 u32 32) u96 96) u124 124)⟩,⟨⟨(R u71 Z370 71),Z7261,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1598,Z2865,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z652,Z7480,Z652,Z652⟩,Z1925,(R u126 Z3304 126),Z5721⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z7836,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R (R Z2157 u46 46) u58 58),Z3665,Z6102⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7124,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1288,Z2560,(R Z5066 u84 84)⟩,⟨⟨Z459,Z7296,Z459,Z459⟩,Z1712,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5434 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),Z7668,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1993 7),Z3386,Z5803⟩,⟨(R u28 Z975 28),Z2241,Z3762,Z6178⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7183,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1387,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R (R Z5126 u32 32) u84 84) u96 96)⟩,⟨⟨Z519,Z7366,Z519,Z519⟩,(R Z1787 u36 36),(R u57 Z3020 57),(R (R Z5604 u32 32) u96 96)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z7717,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R Z2052 u36 36),Z3469,(R Z5864 u124 124)⟩,⟨Z1079,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3868,Z6434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6911,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1161 71),Z2446,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u7 Z341 7),Z7237,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1499 u125 125),Z2827,(R (R (R Z5245 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z7443,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u116 (R u100 Z1864 100) 116),(R (R Z3234 u61 61) u64 64),(R (R (R Z5636 u32 32) u96 96) u124 124)⟩,⟨⟨(R u65 Z851 65),Z7808,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2083,Z3632,Z6026⟩⟩,⟨⟨⟨Z141,Z7021,Z141,Z141⟩,(R (R Z1233 u84 84) u96 96),(R Z2506 u110 110),Z4554⟩,⟨⟨(R u1 Z392 1),Z7267,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1603 u96 96),Z2872,(R (R (R Z5350 u32 32) u96 96) u124 124)⟩,⟨⟨Z679,Z7496,Z679,Z679⟩,Z1954,Z3328,(R Z5748 u124 124)⟩,⟨⟨Z926,Z7847,Z926,Z926⟩,Z2186,Z3691,Z6118⟩⟩,⟨⟨⟨Z287,Z7147,Z287,Z287⟩,(R (R Z1336 u92 92) u94 94),(R u116 Z2602 116),(R Z5082 u84 84)⟩,⟨⟨(R u76 Z469 76),Z7303,(R u76 Z469 76),(R u76 Z469 76)⟩,(R Z1738 u36 36),(R u121 Z2953 121),(R (R Z5440 u32 32) u96 96)⟩,⟨⟨(R u7 Z723 7),Z7679,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2007 71),Z3413,Z5811⟩,⟨(R Z993 u52 52),Z2248,Z3830,Z6278⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7190,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1391 u92 92),(R (R Z2766 u118 118) u125 125),(R Z5158 u84 84)⟩,⟨⟨Z535,Z7376,Z535,Z535⟩,(R u100 Z1792 100),(R u57 Z3031 57),(R (R Z5608 u32 32) u96 96)⟩,⟨⟨(R u76 Z791 76),Z7727,(R u76 Z791 76),(R u76 Z791 76)⟩,Z2058,Z3489,(R Z5871 u124 124)⟩,⟨Z1114,(R (R u109 Z2347 109) u125 125),Z3882,Z6586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6925,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1171 71),Z2461,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u71 Z361 71),Z7243,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1577 u32 32),Z2853,(R Z5308 u124 124)⟩,⟨⟨(R Z625 u45 45),Z7462,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u109 Z1899 109),Z3247,(R (R Z5642 u32 32) u96 96)⟩,⟨⟨Z864,Z7818,Z864,Z864⟩,(R u121 Z2117 121),Z3642,Z6042⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z7033,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1248 57),(R u121 Z2538 121),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z421 65),Z7277,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u1 Z1672 1),Z2878,(R Z5380 u124 124)⟩,⟨⟨(R Z699 u94 94),Z7635,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1975 u110 110) u118 118),Z3353,Z5768⟩,⟨Z954,Z2198,Z3710,Z6142⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7157,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1341,(R u116 Z2643 116),(R (R (R Z5117 u32 32) u84 84) u96 96)⟩,⟨⟨(R u76 Z479 76),Z7338,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1743,(R u121 Z2961 121),(R (R Z5512 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),Z7700,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2018 71),Z3424,Z5815⟩,⟨Z1058,(R u100 (R u76 Z2277 76) 100),Z3854,Z6334⟩⟩,⟨⟨⟨(R u71 Z327 71),Z7195,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u28 Z1403 28),(R u62 (R u54 Z2774 54) 62),(R Z5179 u84 84)⟩,⟨⟨(R u76 Z576 76),Z7382,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u100 Z1799 100),(R u121 Z3057 121),(R (R Z5614 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),Z7775,(R Z808 u96 96),(R Z808 u96 96)⟩,Z2064,Z3512,Z5966⟩,⟨(R (R Z1127 u94 94) u118 118),(R u109 Z2428 109),(R Z4126 u84 84),Z6658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6801,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1139 7),Z2434,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u71 Z332 71),Z7201,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1469 u30 30) u61 61),(R u62 (R u54 Z2786 54) 62),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u76 Z585 76),Z7392,(R u76 Z585 76),(R u76 Z585 76)⟩,(R u116 (R u100 Z1852 100) 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5620 u32 32) u96 96)⟩,⟨⟨(R u1 Z821 1),Z7787,(R u1 Z821 1),(R u1 Z821 1)⟩,Z2071,Z3591,Z5994⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6940,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1195,(R (R Z2480 u46 46) u64 64),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u71 Z366 71),Z7258,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1594,Z2862,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨(R u109 Z641 109),Z7474,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u109 Z1914 109),(R Z3263 u125 125),(R (R (R Z5650 u32 32) u96 96) u124 124)⟩,⟨⟨Z899,Z7829,Z899,Z899⟩,(R u121 (R u109 Z2126 109) 121),Z3651,Z6082⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7119,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 Z1274 121),(R u121 Z2548 121),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨(R u65 Z431 65),Z7287,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1701 65),Z2914,Z5412⟩,⟨⟨(R u7 Z710 7),Z7660,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1986 7),Z3375,(R Z5784 u124 124)⟩,⟨(R Z967 u84 84),Z2238,Z3754,Z6166⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7173,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1381,(R u116 (R u100 Z2695 100) 116),(R (R (R Z5123 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z515 u12 12),Z7346,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u100 Z1752 100),(R u126 (R u121 Z2997 121) 126),(R (R Z5599 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z7713,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2044,Z3443,(R Z5855 u124 124)⟩,⟨Z1074,(R u109 Z2334 109),Z3862,Z6378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6848,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1148 7),(R u109 Z2439 109),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u7 Z337 7),Z7231,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1495 u94 94) u125 125),(R u62 (R u54 Z2792 54) 62),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z7437,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u116 (R u100 Z1860 100) 116),Z3231,(R (R Z5624 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),Z7798,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z2075 100),Z3611,Z6010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1224,(R Z2502 u110 110),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z386,Z7262,Z386,Z386⟩,(R Z1600 u96 96),Z2866,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨Z654,Z7482,Z654,Z654⟩,Z1928,(R (R Z3315 u96 96) u124 124),Z5722⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z7839,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,(R (R Z2159 u46 46) u58 58),Z3670,Z6106⟩⟩,⟨⟨⟨Z267,Z7140,Z267,Z267⟩,(R u28 Z1302 28),(R u54 Z2566 54),(R (R (R Z5075 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z461 u12 12),Z7298,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1729,(R u121 Z2949 121),(R (R Z5436 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),Z7669,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1995 7),Z3388,(R Z5805 u124 124)⟩,⟨(R u28 Z978 28),Z2242,Z3763,Z6218⟩⟩,⟨⟨⟨(R u71 Z318 71),Z7184,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1388 u92 92),Z2735,(R Z5148 u84 84)⟩,⟨⟨(R u76 Z522 76),Z7367,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1788 u36 36),(R u57 Z3021 57),(R (R Z5605 u32 32) u96 96)⟩,⟨⟨(R Z780 u12 12),Z7723,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2053 u36 36),Z3471,(R Z5866 u124 124)⟩,⟨Z1103,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3875,Z6474⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z6912,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u71 Z1163 71),Z2452,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R u7 Z342 7),Z7239,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1553,Z2830,(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z620,Z7456,Z620,Z620⟩,(R u100 Z1866 100),Z3242,(R (R Z5637 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),Z7809,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u57 Z2086 57),Z3633,Z6030⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7027,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1234 u84 84) u96 96),(R u57 Z2509 57),Z4562⟩,⟨⟨(R u1 Z398 1),Z7271,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1659,Z2873,(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z680,Z7584,Z680,Z680⟩,(R (R Z1971 u110 110) u118 118),Z3337,(R Z5750 u124 124)⟩,⟨⟨Z938,Z7850,Z938,Z938⟩,(R Z2187 u110 110),Z3694,Z6122⟩⟩,⟨⟨⟨Z289,Z7151,Z289,Z289⟩,(R (R Z1337 u92 92) u94 94),(R Z2611 u118 118),(R (R Z5086 u84 84) u124 124)⟩,⟨⟨(R u76 Z470 76),Z7304,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u100 Z1739 100),(R u121 Z2955 121),(R (R (R Z5441 u32 32) u96 96) u124 124)⟩,⟨⟨(R u7 Z725 7),Z7684,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2012 71),Z3415,(R Z5812 u124 124)⟩,⟨Z1023,Z2254,Z3835,Z6294⟩⟩,⟨⟨⟨(R u71 Z324 71),Z7191,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1392 u92 92),(R (R Z2767 u118 118) u125 125),(R (R Z5163 u84 84) u124 124)⟩,⟨⟨Z545,Z7377,Z545,Z545⟩,(R u100 Z1793 100),(R u57 Z3032 57),(R (R Z5610 u32 32) u96 96)⟩,⟨⟨(R u76 Z795 76),Z7729,(R u76 Z795 76),(R u76 Z795 76)⟩,Z2059,Z3493,(R Z5872 u124 124)⟩,⟨(R Z1123 u94 94),Z2401,Z3883,Z6610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6926,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),Z2463,(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u71 Z362 71),Z7244,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1578 u32 32),Z2854,(R Z5310 u124 124)⟩,⟨⟨(R u109 Z629 109),Z7463,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u109 Z1902 109),Z3255,(R (R Z5644 u32 32) u96 96)⟩,⟨⟨Z879,Z7822,Z879,Z879⟩,(R u121 Z2119 121),Z3644,Z6046⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1265 121),(R u121 Z2541 121),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u65 Z422 65),Z7278,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1689 65),Z2888,Z5383⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7636,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1976 u110 110) u118 118),Z3355,Z5771⟩,⟨Z958,Z2207,Z3713,Z6146⟩⟩,⟨⟨⟨(R Z296 u66 66),Z7162,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u28 Z1346 28),(R u116 Z2646 116),(R (R (R Z5118 u32 32) u84 84) u96 96)⟩,⟨⟨(R u76 Z482 76),Z7339,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1744,(R u121 Z2962 121),(R (R Z5514 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),Z7701,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2019 71),Z3425,(R Z5841 u124 124)⟩,⟨Z1067,(R u76 Z2281 76),Z3858,Z6338⟩⟩,⟨⟨⟨(R u71 Z328 71),Z7196,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u28 Z1409 28),(R u62 (R u54 Z2777 54) 62),(R Z5180 u84 84)⟩,⟨⟨(R u76 Z577 76),Z7383,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1805,(R u121 Z3058 121),(R (R (R Z5615 u32 32) u96 96) u124 124)⟩,⟨⟨Z811,Z7777,Z811,Z811⟩,(R u100 Z2067 100),Z3545,Z5970⟩,⟨(R (R Z1128 u94 94) u118 118),(R u109 Z2429 109),(R (R (R Z4138 u32 32) u84 84) u96 96),Z6674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15302 ok15302)
