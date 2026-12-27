import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30482 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328918618) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 139646433181760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503843529) (lf 8191093033839028895752) (lf 15503843529) (lf 15503843529)) (lf 69826572574799)) (node (node (lf 81000833945388945089052676) (lf 117661435084876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123788) (lf 1144040757645852762) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 8191183112428646236180) (lf 936861435992506508) (lf 936861435992506508)) (lf 136905573990584)) (node (node (lf 99516339626131) (lf 85769021292572) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 1130496975025029142) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 972870984980430890) (lf 121510599237781) (lf 121510599237781)) (lf 3195163)) (node (node (lf 8117414157133615939732) (lf 8486466144289054965814) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356211759) (lf 1130504673351368752) (lf 35738356211759) (lf 35738356211759)) (lf 139652943691934) (lf 3473755))) (node (node (node (lf 1597579) (lf 126454307012636) (lf 1597579) (lf 1597579)) (node (lf 7046750245) (lf 1144046255204073536) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (lf 140203773452463)) (node (node (lf 1433745) (lf 14362165334) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1144050653250650218) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 6125039693076896153626) (lf 14966972619) (lf 14966972619)) (lf 1148555359906676926)) (node (node (lf 10256777044238822162438) (lf 94564040310828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 1130514567479771162) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 8191291221909447508030) (lf 14430134423) (lf 14430134423)) (lf 3408169)) (node (node (lf 10805829783) (lf 102261024358458) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196298414) (lf 1130517868430622782) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15504023779) (lf 3391851))) (node (node (node (lf 10000343173) (lf 131953475846196) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 1117004865827766348) (lf 7046897673) (lf 7046897673)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (lf 132507124760752)) (node (node (lf 5435957257) (lf 131956697071716) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 137997836943368) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 7969930276531855818784) (lf 132505178595533) (lf 132505178595533)) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 98963160563764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 1130534359092019232) (lf 8120639541) (lf 8120639541)) (node (lf 12691900407449987481672) (lf 8781650096957661364312) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244351)) (node (node (lf 10625756967207516225552) (lf 102261695660090) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663171) (lf 1130534362850115672) (lf 1663171) (lf 1663171)) (lf 134155788124324) (lf 3219847))) (node (node (node (lf 109960827576452) (lf 737344) (lf 109960827576452) (lf 109960827576452)) (node (lf 837764100167843978) (lf 9372062998708729348180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 6051225691885624573972) (lf 1679437) (lf 1679437)) (lf 2007269)) (node (node (lf 1543675923) (lf 9150404801462079504412) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1130485979774369812) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 6789194543922755797030) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 18143888187405) (lf 8855274924974350483510) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 1130507971215212582) (lf 102816351084699) (lf 102816351084699)) (lf 14832738461) (lf 3211601)) (node (node (lf 12013887651) (lf 1144024264971190336) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 5903651732698609958920) (lf 125908377182403) (lf 125908377182403)) (lf 66528037642341) (lf 837769595577647158)))) (node (node (node (node (lf 155655) (lf 139647305891936) (lf 155655) (lf 155655)) (node (lf 3691307043) (lf 131948912312384) (lf 3691307043) (lf 3691307043)) (node (lf 15503909071) (lf 6789149491433807593480) (lf 15503909071) (lf 15503909071)) (lf 69826438291535)) (node (node (lf 112711552966797) (lf 131955086458956) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 1144050653250650202) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 7969714098252183502870) (lf 1695823) (lf 1695823)) (lf 2056381)) (node (node (lf 117108525670533) (lf 1144000075715657756) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 1130514567211335702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 7969876242132420296752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326235)) (node (node (lf 1302559) (lf 1144014369366687798) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 1130517867491098672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6510338137) (lf 3318163))) (node (node (node (lf 873787397950750852) (lf 139648446742556) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3825524745) (lf 9150539933640156676168) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745161) (lf 7674755336560062316552) (lf 57730333745161) (lf 57730333745161)) (lf 1144046262788145326)) (node (node (lf 1695883) (lf 868442) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1130488177992351752) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 6789149501329412243482) (lf 16040845519) (lf 16040845519)) (lf 1040449)) (node (node (lf 118208171532435) (lf 1144008871808335916) (lf 118208171532435) (lf 118208171532435)) (node (lf 855785096552530086) (lf 1130534358689366042) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332287348821) (lf 909834883848290372) (lf 53332287348821) (lf 53332287348821)) (lf 3244331)) (node (node (lf 12819095707) (lf 1144016568389730362) (lf 12819095707) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 1130534361105285182) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15504007331) (lf 3285391))) (node (node (node (lf 11074117765) (lf 12214337590) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 9150611993433217990732) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829040083011) (lf 6125039685380314759180) (lf 58829040083011) (lf 58829040083011)) (lf 1666396739890462770)) (node (node (lf 9731940489) (lf 17046683754) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 1130488178260787212) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 8191102056431446442020) (lf 132505178546321) (lf 132505178546321)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 98963160825908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136351858475188) (lf 1130504672546062372) (lf 136351858475188) (lf 136351858475188)) (lf 136903762026697) (lf 3547567)) (node (node (lf 10805821584) (lf 1035930175990972474) (lf 10805821584) (lf 10805821584)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798886) (lf 10469212167))) (node (node (node (lf 106507) (lf 868416) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1117010363385856086) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 6051252713483388846100) (lf 44535388872717) (lf 44535388872717)) (lf 8121147479)) (node (node (lf 10403094675) (lf 837755298638151708) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1130494775867523092) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 7231952430489609371686) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 88521223397517) (lf 918834384642506806) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224218816401005428890) (lf 137999850209318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 69825498701915) (lf 3342673)) (node (node (lf 6778363941) (lf 1117004865827602496) (lf 6778363941) (lf 6778363941)) (node (lf 125907571875973) (lf 7674539163777948139528) (lf 125907571875973) (lf 125907571875973)) (lf 7047258185) (lf 1116992772475125814)))) (node (node (node (node (lf 548899) (lf 10469507100) (lf 548899) (lf 548899)) (node (lf 100067236438178) (lf 125351439925312) (lf 100067236438178) (lf 100067236438178)) (node (lf 126458200178888) (lf 747672311913824264) (lf 126458200178888) (lf 126458200178888)) (lf 110621361578709332299202606)) (node (node (lf 7527046286980976582794) (lf 125358553464916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 1117019159478976608) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 7453250300183650320406) (lf 6375989323) (lf 6375989323)) (lf 8523735135)) (node (node (lf 954848892909928580) (lf 819749696221659180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930791) (lf 1130534358420930582) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 8191210153817619808312) (lf 52232775720983) (lf 52232775720983)) (lf 3178785)) (node (node (lf 6375612447) (lf 1035927976967716918) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 1130534360165761072) (lf 105015911309487) (lf 105015911309487)) (lf 6510338081) (lf 3424613))) (node (node (node (lf 2483101701) (lf 11543511084) (lf 2483101701) (lf 2483101701)) (node (lf 3288637449) (lf 1144024264971337800) (lf 3288637449) (lf 3288637449)) (node (lf 14564335817) (lf 936823496263729160) (lf 14564335817) (lf 14564335817)) (lf 62129856913457)) (node (node (lf 927837191354318986) (lf 15301640288) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8781505959783715651750) (lf 1130496974085505032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 8191327230915257237530) (lf 62127843418185) (lf 62127843418185)) (lf 925793)) (node (node (lf 117658348609682) (lf 1116987273641721900) (lf 117658348609682) (lf 117658348609682)) (node (lf 855784546461073558) (lf 1130500274231050272) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882121) (lf 8191327254005001420868) (lf 66526426882121) (lf 66526426882121)) (lf 3457325)) (node (node (lf 14966841503) (lf 8486421110491804434490) (lf 14966841503) (lf 14966841503)) (node (lf 4362592289) (lf 1130522267282505802) (lf 4362592289) (lf 4362592289)) (lf 1603338648727339076) (lf 3359091))) (node (node (node (lf 13221798021) (lf 12482773050) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9372026965513663807564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 6789149493632830849036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056419)) (node (node (lf 10805715081) (lf 774704903854850076) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026328720) (lf 1130496974353940492) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823360086160) (lf 7453313358275015016484) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3260681)) (node (node (lf 711654513434574986) (lf 9372062981116543303732) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1531963) (lf 1130522264732368932) (lf 1531963) (lf 1531963)) (lf 136354006204616) (lf 3342661)) (node (node (lf 2886000675) (lf 1144016568390074426) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 6493884492663606050824) (lf 55531042086981) (lf 55531042086981)) (lf 130857387704486) (lf 1138784))) (node (node (node (lf 1155211) (lf 112163608428616) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1117010363385905238) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 7969714097152671875092) (lf 114912724082885) (lf 114912724082885)) (lf 7986798647)) (node (node (lf 12013723795) (lf 85768349941788) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1130514567077117972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522515988) (lf 8191183122324250886182) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326229)) (node (node (lf 88521223348365) (lf 1116992771199598646) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 1130507971483648042) (lf 12685107357) (lf 12685107357)) (lf 105785658228184424664121374) (lf 3490133)) (node (node (lf 125905692565667) (lf 117653784674368) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 6493974564656153624584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1630363545429098570) (lf 102263910383674)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 131948912394304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 792708308187611144) (lf 57729796874309) (lf 57729796874309)) (lf 132507192058031)) (node (node (lf 647215) (lf 136353669906516) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1117024657037197408) (lf 7449468967) (lf 7449468967)) (node (lf 1712335) (lf 8191210135125922136086) (lf 1712335) (lf 1712335)) (lf 140203773386943)) (node (node (lf 954862087519248516) (lf 7527109346167288709164) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091763) (lf 1130496975293464602) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881943) (lf 7674728341350577111096) (lf 122610110881943) (lf 122610110881943)) (lf 3326241)) (node (node (lf 4228112407) (lf 9372026953419035902006) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866527) (lf 138001058168888) (lf 140200551866527) (lf 140200551866527)) (lf 1859683) (lf 3359079))) (node (node (node (lf 4630618117) (lf 12080119860) (lf 4630618117) (lf 4630618117)) (node (lf 7046733833) (lf 9372026963314640552008) (lf 7046733833) (lf 7046733833)) (node (lf 114912455598217) (lf 6124985642184786214924) (lf 114912455598217) (lf 114912455598217)) (lf 132507191877809)) (node (node (lf 3288473613) (lf 16643981408) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 1130514566271811592) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 6494001599448057430048) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195139)) (node (node (lf 50029725442067) (lf 1080958476085968940) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279136309) (lf 1130514567882424352) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 936859780147445834) (lf 66526963769417) (lf 66526963769417)) (lf 3473717)) (node (node (lf 53330676293661) (lf 954865381624414266) (lf 53330676293661) (lf 53330676293661)) (node (lf 1614019) (lf 1130525566220091472) (lf 1614019) (lf 1614019)) (lf 125909316706469) (lf 3252619))) (node (node (node (lf 1122313) (lf 13422362688) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1117009263874228308) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 7453313345080875483148) (lf 927853687049044106) (lf 927853687049044106)) (lf 1859763)) (node (node (lf 14027071633) (lf 819740898383806492) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1130517865075179532) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 999889284209819684) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 1286173) (lf 837769592289312822) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 1130496976098770982) (lf 103916399583387) (lf 103916399583387)) (lf 1558297154224209946) (lf 3342667)) (node (node (lf 15235063971) (lf 963880277192015936) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904068) (lf 6051198663690790535176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7047274597) (lf 94564040146951))) (node (node (node (lf 1155085) (lf 13422559304) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 7114326106) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 6494001592850987663380) (lf 114912724033677) (lf 114912724033677)) (lf 8120901689)) (node (node (lf 1220629) (lf 1144000075715313692) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 1130488178931875862) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530437) (lf 855775195645329446) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 103914386137229) (lf 8486421108292781178934) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1130522265135022122) (lf 1564735) (lf 1564735)) (lf 140202699579551) (lf 3277145)) (node (node (lf 125906229436549) (lf 6443188288) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 6493992579054663139336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856929895) (lf 954873077803057159))))) (node (node (node (node (node (lf 90117) (lf 9329000538) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 125351037239360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909065) (lf 738665112659066888) (lf 15503909065) (lf 15503909065)) (lf 69826438324327)) (node (node (lf 81000834017446539126980612) (lf 13690994764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 131948912394330) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 5903651740395191353366) (lf 990906280989769868) (lf 990906280989769868)) (lf 2089211)) (node (node (lf 117108525670547) (lf 1116978477548699676) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 1130500273559961622) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 7010591507102250238000) (lf 119311307415701) (lf 119311307415701)) (lf 3244315)) (node (node (lf 8117414157133615939724) (lf 9150548930943806783542) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956087) (lf 1130507971886301232) (lf 69823350956087) (lf 69823350956087)) (lf 1144036915261587614) (lf 3162463))) (node (node (node (lf 1335443) (lf 10469851164) (lf 1335443) (lf 1335443)) (node (lf 3825606695) (lf 1144050653250650176) (lf 3825606695) (lf 3825606695)) (node (lf 57730333810761) (lf 7969876220142187741192) (lf 57730333810761) (lf 57730333810761)) (lf 1144046262788341966)) (node (node (lf 1695889) (lf 136353804124246) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1130480481410842632) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 6789122479731647971354) (lf 16040714443) (lf 16040714443)) (lf 1040505)) (node (node (lf 10256777044239291965446) (lf 94564442964012) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 1130517866014703642) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038103) (lf 8191327250706466537534) (lf 14967038103) (lf 14967038103)) (lf 3522857)) (node (node (lf 12819112095) (lf 102261695447098) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196298398) (lf 1130522266477199422) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15369789635) (lf 3441003))) (node (node (node (lf 11074084997) (lf 136351522422836) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786848202788) (lf 1144026463994642508) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 50033081294923) (lf 6789095450437302304780) (lf 50033081294923) (lf 50033081294923)) (lf 16174940336)) (node (node (lf 3288604689) (lf 136354743648356) (lf 3288604689) (lf 3288604689)) (node (lf 4362477585) (lf 1130534357481406472) (lf 4362477585) (lf 4362477585)) (node (lf 132505178595529) (lf 6494001601647080685604) (lf 132505178595529) (lf 132505178595529)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 1116991671687970868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 1130494776941264932) (lf 8120705081) (lf 8120705081)) (lf 119311441764553) (lf 3277119)) (node (node (lf 88521290514576) (lf 1080966172667232314) (lf 88521290514576) (lf 88521290514576)) (node (lf 1728707) (lf 138003608305758) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3416479))) (node (node (node (lf 13422895236) (lf 786496) (lf 13422895236) (lf 13422895236)) (node (lf 837765199679471754) (lf 117654187360342) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 6125012668180596998164) (lf 44535388921925) (lf 44535388921925)) (lf 2007253)) (node (node (lf 1812111379) (lf 9371765730346996776988) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1130488178797658132) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 7010555472807673069606) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 1279039888305635348) (lf 9150422830154240180278) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227824150620029098) (lf 1130514568285077542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 121510263619740) (lf 3244369)) (node (node (lf 15235113123) (lf 112156226453568) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 6051225685288554807304) (lf 117111747322053) (lf 117111747322053)) (lf 7584161893) (lf 918834388870463542)))) (node (node (node (node (lf 548871) (lf 94568469331996) (lf 548871) (lf 548871)) (node (lf 6912663591) (lf 136347495694400) (lf 6912663591) (lf 6912663591)) (node (lf 117661570236610) (lf 7010510420318724866056) (lf 117661570236610) (lf 117661570236610)) (lf 110621361578709332567834702)) (node (node (lf 6346382602072256233604) (lf 136353133035596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 125351439925344) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 6125057705276382412822) (lf 5436465227) (lf 5436465227)) (lf 1810621)) (node (node (lf 117110136348821) (lf 9372026939125384740892) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 1130517865746268182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7969930285327948841008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 2214846491) (lf 100062672453686) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 1130522265537675312) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332690018337) (lf 3514795))) (node (node (node (lf 1089541) (lf 102266124582956) (lf 1089541) (lf 1089541)) (node (lf 7046897703) (lf 963880277863219272) (lf 7046897703) (lf 7046897703)) (node (lf 14027399365) (lf 909801898499457032) (lf 14027399365) (lf 14027399365)) (lf 1144045712428351662)) (node (node (lf 1433759) (lf 16107044954) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1130491476527284232) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 7674728324857902694426) (lf 1712209) (lf 1712209)) (lf 991345)) (node (node (lf 118209782145171) (lf 918828888023990316) (lf 118209782145171) (lf 118209782145171)) (node (lf 855785096552530070) (lf 1130493677161185312) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 48934106603593) (lf 7969930296323065118788) (lf 48934106603593) (lf 48934106603593)) (lf 3260715)) (node (node (lf 14966579355) (lf 900822186095870010) (lf 14966579355) (lf 14966579355)) (node (lf 35738356228145) (lf 1130514570298343492) (lf 35738356228145) (lf 35738356228145)) (lf 1035953273856082082) (lf 3309935))) (node (node (node (lf 13221601413) (lf 12214599734) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 8855473095452583051340) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 6789122472035066576908) (lf 58829979623499) (lf 58829979623499)) (lf 2056437)) (node (node (lf 10805715085) (lf 136355548954736) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 1130491476795719692) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118984) (lf 747687705076613156) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3178761)) (node (node (lf 102815008792731) (lf 1116991671688233012) (lf 102815008792731) (lf 102815008792731)) (node (lf 136351858475188) (lf 1130507971080994852) (lf 136351858475188) (lf 136351858475188)) (lf 119311374647496) (lf 3195205)) (node (node (lf 10805805200) (lf 8855473085556978401338) (lf 10805805200) (lf 10805805200)) (node (lf 46734412161093) (lf 5682227753418909384712) (lf 46734412161093) (lf 46734412161093)) (lf 16040911075) (lf 524295))) (node (node (node (lf 221195) (lf 16107044928) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1144031961552732246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 6125039689778361270292) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147447)) (node (node (lf 12013707411) (lf 837755299040804892) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1130496974890811412) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7453313359374526644262) (lf 46734814781461) (lf 46734814781461)) (lf 3195157)) (node (node (lf 86322065875085) (lf 100061598449718) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 1130534359494672422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 69825498701911) (lf 3375445)) (node (node (lf 6778429477) (lf 116554675683392) (lf 6778429477) (lf 6778429477)) (node (lf 125908377247941) (lf 693629116385280008) (lf 125908377247941) (lf 125908377247941)) (lf 8121098345) (lf 918836587893719098)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109961632350236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 1117018059967332416) (lf 126455515504802) (lf 126455515504802)) (node (lf 126458200178882) (lf 765686710423339016) (lf 126458200178882) (lf 126458200178882)) (lf 110621361574202983892762670)) (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 131948912394336) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 8191147084731138834454) (lf 7449731147) (lf 7449731147)) (lf 8523735103)) (node (node (lf 954862087519248530) (lf 9371765739143089799212) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638441930775) (lf 1130491477735243802) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 855785091249979448) (lf 122610110882003) (lf 122610110882003)) (lf 3211553)) (node (node (lf 2080595991) (lf 9150620988537844842550) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 1130507972423172152) (lf 105015911309471) (lf 105015911309471)) (lf 6510288977) (lf 3457381))) (node (node (node (lf 4630585349) (lf 125355869110316) (lf 4630585349) (lf 4630585349)) (node (lf 7046832165) (lf 1080973869248675912) (lf 7046832165) (lf 7046832165)) (node (lf 14027399305) (lf 972852293282758664) (lf 14027399305) (lf 14027399305)) (lf 7584210993)) (node (node (lf 1187857) (lf 15435874400) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1130500272620437512) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 972862188887408666) (lf 62128917192781) (lf 62128917192781)) (lf 925761)) (node (node (lf 117659959222418) (lf 1144008871808598060) (lf 117659959222418) (lf 117659959222418)) (node (lf 1515577) (lf 1130504672277626912) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 972885278631592004) (lf 53332287332425) (lf 53332287332425)) (lf 3309873)) (node (node (lf 8191210140627843104918) (lf 918836585679126586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953509409) (lf 1130525565817438282) (lf 35737953509409) (lf 35737953509409)) (lf 1603338648727339044) (lf 3391859))) (node (node (node (lf 73735) (lf 12482986042) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 963886874932985940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 747674510937079820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056403)) (node (node (lf 11879456905) (lf 774704904928591900) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 1130500272888872972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823225868432) (lf 828752498369429540) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3326217)) (node (node (lf 837756402579759242) (lf 837769590544482358) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576050203) (lf 1130525563267301412) (lf 34638576050203) (lf 34638576050203)) (lf 52232909840411) (lf 3162443)) (node (node (lf 11208532131) (lf 9372026955618059157562) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 630578721601978376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243941) (lf 16644137080))) (node (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1144031961552781398) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 720657311219318804) (lf 114912724082829) (lf 114912724082829)) (lf 7986667575)) (node (node (lf 12013756563) (lf 85769021030428) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869924) (lf 1130517865612050452) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531270608053633044) (lf 828753597881057318) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 103914654638229) (lf 1144014369366474806) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058221) (lf 1130511270018580522) (lf 12685058221) (lf 12685058221)) (lf 105785658228184424395685918) (lf 3539285)) (node (node (lf 125906229436579) (lf 117654187327552) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 720650714149552136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1630363545429098538) (lf 1144016569262653498)))) (node (node (node (node (lf 1597573) (lf 10469720092) (lf 1597573) (lf 1597573)) (node (lf 3288653861) (lf 136347495776320) (lf 3288653861) (lf 3288653861)) (node (lf 44535120437257) (lf 828737105206640648) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735759)) (node (node (lf 81605370723245044590002182) (lf 139652204838996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1144046255204073568) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8191327228716233981974) (lf 14966989007) (lf 14966989007)) (lf 140204511707358)) (node (node (lf 1237015) (lf 837764094731173932) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1130500273828397082) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384919) (lf 7674755362948341383224) (lf 14564384919) (lf 14564384919)) (lf 3227943)) (node (node (lf 6375596055) (lf 9372062982216054931510) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 1130534360702631992) (lf 140200551833775) (lf 140200551833775)) (lf 6913040483) (lf 3408231))) (node (node (node (lf 4630683653) (lf 12080382004) (lf 4630683653) (lf 4630683653)) (node (lf 3825606665) (lf 9372062992111659581512) (lf 3825606665) (lf 3825606665)) (node (lf 119310502109321) (lf 6789068428839538032652) (lf 119310502109321) (lf 119310502109321)) (lf 16175186128)) (node (node (lf 5435957261) (lf 17046683744) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 1130517864806744072) (lf 4362477613) (lf 4362477613)) (node (lf 101553901350691461298487312) (lf 6789149504627947126816) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3219847)) (node (node (lf 50031738724379) (lf 9372026947921477763116) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543159) (lf 1130517866417356832) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438565960) (lf 972891875701358672) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506485)) (node (node (lf 10625612834976808796176) (lf 963872580879171642) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 138002668781648) (lf 13624713411) (lf 13624713411)) (lf 134155788370116) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 13690830912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1080980466318442580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 7674674273965792755724) (lf 927853687049044106) (lf 927853687049044106)) (lf 1728691)) (node (node (lf 14027202705) (lf 7527091322972686172188) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1130525561656688652) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 6789167522324991524902) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 18143888236565) (lf 837769592691966006) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 1130500274633703462) (lf 105015911276715) (lf 105015911276715)) (lf 1558295504352788506) (lf 3457357)) (node (node (lf 11476983971) (lf 109957605818432) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 6124985639985762959368) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642343) (lf 94567328858156))) (node (node (node (lf 24740152582149) (lf 131954818023496) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 136347495694426) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 6789149498030877360148) (lf 121510062301325) (lf 121510062301325)) (lf 13872496543862660726840)) (node (node (lf 46732801187861) (lf 918820093004709916) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447603) (lf 1130491477466808342) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530389) (lf 936839988938145830) (lf 119311307530389) (lf 119311307530389)) (lf 3293463)) (node (node (lf 121506572181645) (lf 9150503894947532996662) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244535) (lf 1130525563669954602) (lf 35738356244535) (lf 35738356244535)) (lf 139652943757518) (lf 3342681)) (node (node (lf 810742502000967812) (lf 7114276928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167501956) (lf 6789140484234552836104) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 69826572574827) (lf 112159514902604))))) (node (node (node (node (node (lf 155653) (lf 139647305891930) (lf 155653) (lf 155653)) (node (lf 1026919682631049348) (lf 126450683084864) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430101699) (lf 6272640657369000624136) (lf 14430101699) (lf 14430101699)) (lf 61030076833871)) (node (node (lf 81000834017453136398098442) (lf 125358016593996) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580074636) (lf 139646433312858) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 7010456384819777716246) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056379)) (node (node (lf 117110136283283) (lf 8855473069064303984668) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 1130504671606538262) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 828759095439196208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 8117414155484147122316) (lf 100062001315894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705591) (lf 1130511270421233712) (lf 69823216705591) (lf 69823216705591)) (lf 1144036915261587614) (lf 3244383))) (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (node (lf 3288653833) (lf 954873078608461896) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852041) (lf 8191237149027105013768) (lf 48933703852041) (lf 48933703852041)) (lf 1144046262788341934)) (node (node (lf 1302667) (lf 139652339056726) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1130484879457419272) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 7010483408616565243930) (lf 1827023) (lf 1827023)) (lf 1040497)) (node (node (lf 84023517546408279781031942) (lf 94565114052652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1130525562596212762) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962176150) (lf 972881980096708670) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162411)) (node (node (lf 14966595743) (lf 1080966172667019322) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196232862) (lf 1130525565012131902) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15369789603) (lf 3457387))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786848202760) (lf 8486529206778466173004) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 58829174317131) (lf 7969687071156861091852) (lf 58829174317131) (lf 58829174317131)) (lf 811091)) (node (node (lf 5436088337) (lf 15435907174) (lf 5436088337) (lf 5436088337)) (node (lf 7583834161) (lf 1130484879725854732) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579145) (lf 6789149506826970382372) (lf 132505178579145) (lf 132505178579145)) (lf 3293443)) (node (node (lf 85232590957989897477251082) (lf 1144013269854847028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297269) (lf 1130496975964553252) (lf 136901614297269) (lf 136901614297269)) (lf 136903762043093) (lf 3309887)) (node (node (lf 88521290514576) (lf 1144016568389943354) (lf 88521290514576) (lf 88521290514576)) (node (lf 1859779) (lf 1130534363252768862) (lf 1859779) (lf 1859779)) (lf 61029942616103) (lf 3383707))) (node (node (node (lf 13422952585) (lf 15301640256) (lf 13422952585) (lf 13422952585)) (node (lf 1417261) (lf 1026938369496268886) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 6789095454835348815892) (lf 44535388921869) (lf 44535388921869)) (lf 2007221)) (node (node (lf 1812127763) (lf 837755296893321244) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1130491477332590612) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 792724800862027814) (lf 14430134419) (lf 14430134419)) (lf 3260687)) (node (node (lf 1279038238836817932) (lf 9371783759039157452854) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150620029082) (lf 1130517866820010022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1826911) (lf 3260753)) (node (node (lf 1351717) (lf 112156629106752) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 6125012661583527231496) (lf 125907840344261) (lf 125907840344261)) (lf 66527500738633) (lf 100064886997046)))) (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 139646433230912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663258818) (lf 7674593206973476683784) (lf 126457663258818) (lf 126457663258818)) (lf 110620845065368920025317422)) (node (node (lf 7526974222789667537028) (lf 117661971955796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1117018059967332448) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 6789149499130388987926) (lf 6376005711) (lf 6376005711)) (lf 137455329837244)) (node (node (lf 117110136283269) (lf 9372062967922403770396) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 1130525562327777302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 936845486496284720) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490077)) (node (node (lf 2214846487) (lf 1116992771199860790) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 1130525564072607792) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6510338129) (lf 3375461))) (node (node (node (lf 872488965) (lf 11543248940) (lf 872488965) (lf 872488965)) (node (lf 7046750217) (lf 9150548940839411433544) (lf 7046750217) (lf 7046750217)) (node (lf 14564270277) (lf 7969930263337716285448) (lf 14564270277) (lf 14564270277)) (lf 1974385)) (node (node (lf 1695903) (lf 16643981402) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1130493675550572552) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 882790196339834906) (lf 44535523156041) (lf 44535523156041)) (lf 991329)) (node (node (lf 118209782210711) (lf 94565114265644) (lf 118209782210711) (lf 118209782210711)) (node (lf 828762948696850582) (lf 1130494776672829472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426882133) (lf 8191291225207982391364) (lf 66526426882133) (lf 66526426882133)) (lf 3309867)) (node (node (lf 12819095703) (lf 9371846811632964010042) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 1130534361507938372) (lf 35738356162593) (lf 35738356162593)) (lf 1876069) (lf 3342703))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 9150621000632472748108) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 7969714092754625363980) (lf 58829979639883) (lf 58829979639883)) (lf 2007267)) (node (node (lf 11879456909) (lf 774704902110019612) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 1130493675819008012) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 6789194542823244169252) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211529)) (node (node (lf 102814874558611) (lf 1144013269855109172) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513974) (lf 1130514568150859812) (lf 16644513974) (lf 16644513974)) (lf 136354006221012) (lf 3227973)) (node (node (lf 1335331) (lf 9371981919621785370682) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 5903588682303826657288) (lf 55530505183301) (lf 55530505183301)) (lf 15504007335) (lf 1138752))) (node (node (node (lf 352267) (lf 16643981376) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 117654858498134) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 6493974571253223391252) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523800631)) (node (node (lf 14161191059) (lf 837755299711893532) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1130500273425743892) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 7674674288259443916838) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 121506572230805) (lf 100062001102902) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107381) (lf 1130500274902138922) (lf 12685107381) (lf 12685107381)) (lf 69825364451415) (lf 3424597)) (node (node (lf 55528894341157) (lf 1117009263874179136) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 6051252706886319079432) (lf 125907840311429) (lf 125907840311429)) (lf 7584161865) (lf 102263910252602)))) (node (node (node (node (lf 1138821) (lf 112160655638556) (lf 1138821) (lf 1138821)) (node (lf 126456052375714) (lf 126450951569472) (lf 126456052375714) (lf 126456052375714)) (node (lf 1646665) (lf 6789194527430081380360) (lf 1646665) (lf 1646665)) (lf 140203907735783)) (node (node (lf 647185) (lf 14227947604) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 136347495776352) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 8191183113528157863958) (lf 7449862223) (lf 7449862223)) (lf 8523604031)) (node (node (lf 954862087049461892) (lf 837764092986343468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 1130493676758532122) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 8781505964177399201848) (lf 14564384979) (lf 14564384979)) (lf 3244321)) (node (node (lf 4228112411) (lf 1080963973644107830) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866551) (lf 1130514569493037112) (lf 140200551866551) (lf 140200551866551)) (lf 53332287299617) (lf 3506533))) (node (node (node (lf 1409392645) (lf 11543593004) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 1117002666804510792) (lf 3825508361) (lf 3825508361)) (node (lf 14564270217) (lf 999873891047030792) (lf 14564270217) (lf 14564270217)) (lf 62129856716849)) (node (node (lf 1140957193) (lf 868448) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 1130504670667014152) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 6125057710773940551712) (lf 62128917192777) (lf 62128917192777)) (lf 794689)) (node (node (lf 117659959279767) (lf 9150611975841031946284) (lf 117659959279767) (lf 117659959279767)) (node (lf 35737953558581) (lf 1130507970812559392) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769429) (lf 999906876395864132) (lf 66526963769429) (lf 66526963769429)) (lf 3375413)) (node (node (lf 1318945) (lf 8855355991966666555450) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 138002266128458) (lf 1597507) (lf 1597507)) (lf 1603336999258325028) (lf 3424627))) (node (node (node (lf 188423) (lf 12483035194) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 8855401042256591503444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 792710507210866700) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056371)) (node (node (lf 14026940553) (lf 9371720694350722990108) (lf 14026940553) (lf 14026940553)) (node (lf 131953275027600) (lf 1130507969470382092) (lf 131953275027600) (lf 131953275027600)) (node (lf 1728595) (lf 7453367401470543560740) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 837755303000948874) (lf 7379535399074901999670) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1414164371814629418) (lf 137999715991588) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1558297154224275530) (lf 3195211)) (node (node (lf 11476967587) (lf 9372062984415078187066) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 5682263782215928414216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500755045) (lf 837764092583575559))) (node (node (node (lf 1400971) (lf 117661166649416) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 9150621006130030886998) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 6125057704176870785044) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 14161240211) (lf 1080949679992602652) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869908) (lf 1130525562193559572) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522401300) (lf 8781478932684030279718) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 103914654638221) (lf 9371846809433940754486) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058205) (lf 1130514568553513002) (lf 12685058205) (lf 12685058205)) (lf 105785658223678075989245982) (lf 3178841)) (node (node (lf 125906229502117) (lf 117654858416192) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630361895557480490) (lf 7114063879)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (node (lf 3825524773) (lf 139646433312832) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 855758702970912776) (lf 57730333745221) (lf 57730333745221)) (lf 140203907735727)) (node (node (lf 1187979) (lf 14362034262) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1144050653250650208) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 8781623039076013375510) (lf 16040730831) (lf 16040730831)) (lf 140204511707326)) (node (node (lf 10256632915856606773254) (lf 837764095804915756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 1130504671874973722) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 7969903268128231079992) (lf 14967038163) (lf 14967038163)) (lf 3260711)) (node (node (lf 6375858207) (lf 900822184887844922) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 1130511271360757822) (lf 140200551833759) (lf 140200551833759)) (lf 7181475939) (lf 3539303))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (node (lf 7046897713) (lf 112156629221452) (lf 7046897713) (lf 7046897713)) (node (lf 119311039013001) (lf 7969660049559096819724) (lf 119311039013001) (lf 119311039013001)) (lf 16175186096)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (node (lf 3288702993) (lf 1130522262853320712) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298454544) (lf 747685506053357600) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227907)) (node (node (lf 50031738740763) (lf 9150404814656219037748) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543157) (lf 1130525562998865952) (lf 4362543157) (lf 4362543157)) (node (lf 12691900403601495457864) (lf 8781623070961850581072) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3522869)) (node (node (lf 10625756950164884652048) (lf 9371909862027747311674) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 1130534362313244752) (lf 14161584323) (lf 14161584323)) (lf 134155788370084) (lf 3449251))) (node (node (node (lf 9664798852) (lf 14227767360) (lf 9664798852) (lf 9664798852)) (node (lf 783720904639398026) (lf 1117009263874277460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263389532298) (lf 7969876222341210996748) (lf 113263389532298) (lf 113263389532298)) (lf 1126034062429536434)) (node (node (lf 7674638256168252833928) (lf 819740900128636956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 137998105378828) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 7453250308979743342630) (lf 14430150867) (lf 14430150867)) (lf 3326221)) (node (node (lf 18143888236557) (lf 8486340043499488362550) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 1103483074916057126) (lf 105015911276699) (lf 105015911276699)) (lf 14832804045) (lf 3490125)) (node (node (lf 12013854883) (lf 1080973869248479296) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 6493920521460625080328) (lf 117111747289283) (lf 117111747289283)) (lf 62129454243913) (lf 1116991672963498036))) (node (node (node (lf 42334217805837) (lf 136352864600136) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123812) (lf 139646433230938) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 747678908983590932) (lf 121509793800333) (lf 121509793800333)) (lf 16712106200)) (node (node (lf 10182836931262867980292) (lf 85769021243420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 1130493676490096662) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 999890383721447462) (lf 117112149942421) (lf 117112149942421)) (lf 3326231)) (node (node (lf 6936696433977169445004) (lf 9371864823832450269238) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244527) (lf 138000118644778) (lf 35738356244527) (lf 35738356244527)) (lf 122609909481630) (lf 3359067)) (node (node (lf 1026919682631049378) (lf 131948912263232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503794371) (lf 7010501413119470108680) (lf 15503794371) (lf 15503794371)) (lf 62129856929871) (lf 112159514951756))))) (node (node (node (node (node (lf 548869) (lf 136348770959456) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 7114326080) (lf 1368103) (lf 1368103)) (node (lf 15503909059) (lf 6494001586253917896712) (lf 15503909059) (lf 15503909059)) (lf 69826438324303)) (node (node (lf 95118293082253) (lf 13691076684) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1144046255204073562) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 7010483406417541988374) (lf 990906280989720716) (lf 990906280989720716)) (lf 2056413)) (node (node (lf 99516339626117) (lf 9371981903129110954012) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1130507970141470742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 855780693203468336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293467)) (node (node (lf 8117414157133615890572) (lf 1035927976699183158) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216705567) (lf 1130514568956166192) (lf 69823216705567) (lf 69823216705567)) (lf 53332690018385) (lf 3277151))) (node (node (node (lf 1597603) (lf 136349911810076) (lf 1597603) (lf 1597603)) (node (lf 7046832167) (lf 8412670170690432434248) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874249) (lf 882780300735184904) (lf 57729796874249) (lf 57729796874249)) (lf 1080995317645164718)) (node (node (lf 1433739) (lf 786522) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1130485978969063432) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 7969714100451206758426) (lf 1958095) (lf 1958095)) (lf 1040481)) (node (node (lf 100615985488019) (lf 1116987273641459756) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 137999044902938) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 7674755369545411149892) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 10671579287) (lf 1116994970222854202) (lf 10671579287) (lf 10671579287)) (node (lf 1144019320927797406) (lf 138001460822078) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15504007363) (lf 3244399))) (node (node (node (lf 10000375941) (lf 102266795671606) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8855464088253328293964) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 6051252709085342334988) (lf 50032947060803) (lf 50032947060803)) (lf 811059)) (node (node (lf 5436219409) (lf 16643981418) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 1130485979237498892) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579089) (lf 7674593222366639472676) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 85232590957988797898440714) (lf 9150503893848021368884) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416630964) (lf 1130500274499485732) (lf 12416630964) (lf 12416630964)) (lf 136903762043081) (lf 3350935)) (node (node (lf 10805821596) (lf 1144016568389992506) (lf 10805821596) (lf 10805821596)) (node (lf 15235375299) (lf 138004682096744) (lf 15235375299) (lf 15235375299)) (lf 13208400242012188368994) (lf 85771235328007))) (node (node (node (lf 1138699) (lf 15435874368) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 117654858448982) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 7969687075554907602964) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 10134659219) (lf 7527109337371195686940) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1130493676355878932) (lf 12550856883) (lf 12550856883)) (node (lf 963886882651390098) (lf 7010591501604692099110) (lf 963886882651390098) (lf 963886882651390098)) (lf 3293455)) (node (node (lf 88521223397525) (lf 900819985864589366) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150619963546) (lf 1130525563401519142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53332690034775) (lf 3293521)) (node (node (lf 3557138469) (lf 112157300195392) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 7231817306008113594376) (lf 125908377215173) (lf 125908377215173)) (lf 8121032805) (lf 100064887128118)))) (node (node (node (node (lf 548883) (lf 102265050841116) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 1035953265466703936) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200129730) (lf 8191102041038283653128) (lf 126458200129730) (lf 126458200129730)) (lf 110621361578709332567638062)) (node (node (lf 7527046280383705464964) (lf 14227865684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 126450951569504) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8191102048734865047574) (lf 7449747535) (lf 7449747535)) (lf 2089087)) (node (node (lf 810733704834072708) (lf 9150395803058917769260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 137998776467478) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8191327243009885143088) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 4228128799) (lf 1144014369366736950) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 138000521297968) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 53332689952801) (lf 3391845))) (node (node (node (lf 1409359877) (lf 11543461932) (lf 1409359877) (lf 1409359877)) (node (lf 3825606693) (lf 109958277054536) (lf 3825606693) (lf 3825606693)) (node (lf 13490495625) (lf 8191291192222633558024) (lf 13490495625) (lf 13490495625)) (lf 62129856913489)) (node (node (lf 1695919) (lf 17046683738) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1130494775062216712) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 936833391868379162) (lf 53331750395977) (lf 53331750395977)) (lf 991297)) (node (node (lf 100066162565266) (lf 94565114314796) (lf 100066162565266) (lf 100066162565266)) (node (lf 855785096552431766) (lf 1130496975696117792) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769431) (lf 936856481612562500) (lf 66526963769431) (lf 66526963769431)) (lf 3326251)) (node (node (lf 14966579351) (lf 918836584605384762) (lf 14966579351) (lf 14966579351)) (node (lf 4362592305) (lf 1130517869235929162) (lf 4362592305) (lf 4362592305)) (lf 57731139018789) (lf 3482023))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 9150666036628746534988) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 6494001588452941152268) (lf 58829979607107) (lf 58829979607107)) (lf 2007219)) (node (node (lf 14026940557) (lf 7527046286976412385308) (lf 14026940557) (lf 14026940557)) (node (lf 131953275027628) (lf 1130494775330652172) (lf 131953275027628) (lf 131953275027628)) (node (lf 1080978823360118928) (lf 792723701350400036) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227913)) (node (node (lf 6862900449933387776138) (lf 9150611980239078457396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16644513972) (lf 1130517866685792292) (lf 16644513972) (lf 16644513972)) (lf 136354006221000) (lf 3260741)) (node (node (lf 2885984291) (lf 1080966172667363386) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 6124949611188743929864) (lf 55531042054213) (lf 55531042054213)) (lf 16040911015) (lf 786439))) (node (node (node (lf 614411) (lf 17046683712) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 1080981565830070358) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 6789122476433113088020) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798679)) (node (node (lf 10403111059) (lf 85767947288604) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1130507970007253012) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 7969822193439333613606) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3277077)) (node (node (lf 103914386186381) (lf 100062672191542) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 1130504672948715562) (lf 12685107373) (lf 12685107373)) (lf 69825364451407) (lf 3473749)) (node (node (lf 99517413499043) (lf 1144030862041055296) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 6125039683181291503624) (lf 125908377182341) (lf 125908377182341)) (lf 61030076604459) (lf 102263910301754)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 1117019159478976576) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933703852101) (lf 7010555456314998652936) (lf 48933703852101) (lf 48933703852101)) (lf 132507192058063)) (node (node (lf 647199) (lf 131955623329876) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 139646433312864) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 7969849206241004863510) (lf 14027448523) (lf 14027448523)) (lf 69826438225983)) (node (node (lf 7822230220957683957892) (lf 7379535393577343860780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1130494776270176282) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054551) (lf 7453367412465659838520) (lf 14967054551) (lf 14967054551)) (lf 3277089)) (node (node (lf 6375596059) (lf 1144014369366818870) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 1130525564609478712) (lf 140200551866543) (lf 140200551866543)) (lf 6510223393) (lf 3539301))) (node (node (node (lf 2483134469) (lf 131952938975276) (lf 2483134469) (lf 2483134469)) (node (lf 7046897701) (lf 1144024264971386952) (lf 7046897701) (lf 7046897701)) (node (lf 119311039013061) (lf 6051198665889813790732) (lf 119311039013061) (lf 119311039013061)) (lf 62129454063665)) (node (node (lf 2214731789) (lf 16107044960) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 1130507969201946632) (lf 4362477615) (lf 4362477615)) (node (lf 101553310987325458780586000) (lf 738678306798600224) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3187075)) (node (node (lf 1269787) (lf 8855473077860397006892) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 1130511269347491872) (lf 3825655861) (lf 3825655861)) (node (lf 66526426865737) (lf 8191291228506517274698) (lf 66526426865737) (lf 66526426865737)) (lf 3424565)) (node (node (lf 35736342749213) (lf 9371864826031473524794) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 1130534361910591562) (lf 5033730115) (lf 5033730115)) (lf 1603338648727093284) (lf 3506547))) (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9150548947436481200212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 7231952416195958210572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795)) (node (node (lf 11879587985) (lf 6863008536317934354460) (lf 11879587985) (lf 11879587985)) (node (lf 131953275011216) (lf 1130514566540247052) (lf 131953275011216) (lf 131953275011216)) (node (lf 5839167571) (lf 936838889426518052) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 7527109351664846848054) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414164371814629402) (lf 1130534359360454692) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1558297154224275482) (lf 3260747)) (node (node (lf 12013838499) (lf 918844280247222336) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 5903624711100845686792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273498697) (lf 837764098019508268))) (node (node (node (lf 1663115) (lf 13422510152) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 9372062999808240975958) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 738671709728833556) (lf 121510062301381) (lf 121510062301381)) (lf 8121032793)) (node (node (lf 7748434236364146507923) (lf 1116978477548437532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 1130534358286712852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237843) (lf 8191210143922015158310) (lf 121510599237843) (lf 121510599237843)) (lf 3227927)) (node (node (lf 121506840682637) (lf 918834385582129206) (lf 121506840682637) (lf 121506840682637)) (node (lf 12684992669) (lf 1130517867088445482) (lf 12684992669) (lf 12684992669)) (lf 140202699579599) (lf 3227993)) (node (node (lf 125905692565637) (lf 1117010363385823296) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 6272631650169745866760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999) (lf 136348770959424)))) (node (node (node (node (lf 1335435) (lf 125354795368476) (lf 1335435) (lf 1335435)) (node (lf 2617548809) (lf 1117024657037197376) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 7453367386077380771848) (lf 48933166948361) (lf 48933166948361)) (lf 140203773452495)) (node (node (lf 1302673) (lf 14362083414) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1117018059967381604) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 6051252716781923729434) (lf 1695947) (lf 1695947)) (lf 140204511576254)) (node (node (lf 10256777031044682629126) (lf 9371783753541599313964) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 1130507970409906202) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 909828286778523704) (lf 122609976631447) (lf 122609976631447)) (lf 3309863)) (node (node (lf 10805829787) (lf 102260621705274) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 1130514569895690302) (lf 860289795624386718) (lf 860289795624386718)) (lf 7181492323) (lf 3359083))) (node (node (node (lf 9463472261) (lf 12080463924) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 1144026463994593356) (lf 7046832137) (lf 7046832137)) (node (lf 972891882211803272) (lf 6051225687487578062860) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507124760752)) (node (node (lf 3288473609) (lf 15301689444) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 1130525561388253192) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 792721502327144480) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3252619)) (node (node (lf 50031738707987) (lf 98962489475124) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023605) (lf 137999447556128) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691900407449987498056) (lf 999913473465630800) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3359035)) (node (node (lf 87046201075363972919820304) (lf 102261024571450) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 1130525566756962392) (lf 15235326147) (lf 15235326147)) (lf 1099004218327990436) (lf 3187075))) (node (node (node (lf 109960827576452) (lf 14362001472) (lf 109960827576452) (lf 109960827576452)) (node (lf 837765199746654346) (lf 1144030862041153620) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113263322349706) (lf 8191327223218675843084) (lf 113263322349706) (lf 113263322349706)) (lf 2040053)) (node (node (lf 1204243) (lf 819740901202378780) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1130534357749841932) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 765703203097755686) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 15944730714125) (lf 837769593363054646) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1130504672680280102) (lf 105015911211163) (lf 105015911211163)) (lf 14832803997) (lf 3178833)) (node (node (lf 15235080355) (lf 1117002666804314176) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 666607518621007880) (lf 125907840311491) (lf 125907840311491)) (lf 8121032807) (lf 837769590141796359))) (node (node (node (lf 80999653353768227677749252) (lf 116561923440716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1080990361923141722) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 792714905257377812) (lf 990906280989769924) (lf 990906280989769924)) (lf 16712106168)) (node (node (lf 10182981046450943836164) (lf 1144000075715526684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973740181) (lf 1130494776001740822) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 7453340383171314171946) (lf 121510599237829) (lf 121510599237829)) (lf 3162395)) (node (node (lf 8117288054694580748428) (lf 9150539923744552026166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823350956091) (lf 1130534359763107882) (lf 69823350956091) (lf 69823350956091)) (lf 139652943757470) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 136347495645248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430101705) (lf 7674584199774221926408) (lf 14430101705) (lf 14430101705)) (lf 69826572574823) (lf 117657073041494))))))
set_option maxRecDepth 524288 in
private def p30482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x373403480ad036206b422f8bc516222edc6df80e50aa61b0a6eec7c10e0136be56f81470fb2382c5a080b71b9a0a8403482650d0a1a0c138826316ae008c01380371bd62ca40ae807f0daa1adc37f83a5015a06c40d6845f178a2c445db80e50aa6050a3ecc6890d0a0a041428075054e09223abc6850d061c1604f8dae85830a14124c1d504c5051e6e88b7f0fb209247058b9104d22b7c0658dd116fe09247058b910fb209a456f807104ce2d5c024808b02d22ca40ac87d91ba22dfc1248e0b172209a456f807104ce2d5c024808b02e22bdc144806d0d06038c1608147162201540c98de3023a1bdc35f86e3013617546df8bb7178a122c6ee41478fb237445bf82491c162e441348adf00e2099c5ab80490116023c0a385d5176e154c5e285230d0615ea0a3c1471b791b0e0a1809b0e021f043704147972209a456f817115ee038c230806d1bbe2ef42458e090eae1b0c3828147049a22a2704c06d0d0a115412688528017050c38087050d761b0c37087570136002c2284ddf88c21a0c6ab8479178a2eb46df81971c110b061248e0b17221f643418ddf176e031c5de8d57178a154c1604e0b8346380e342868311570a841d242c197220b0431e88aa9bbf09240d187d91ba22dfc342868300ee0e9405782a11722117413480c71bbd378e12481a31bc62e6c3428683061e0c541d482ab16d509263ec8dd116fe01b45a08dcd1c06027c05281b1035a06a45e28b11165236fc6e180e5049202dc05e80c515be2b0c5de803f011e11842398479176e2eb42a98e09876e050c228824b8e0a1ea43ab424981ca015403686850d0637d404d8249049627440a089c10dfe15a435b8e078e2206f26fac0e500aa37d2701cde31b76380c1938b6b1736088c6f982a1172138166e387109c07378c6dd86850d0619541968e0185560e926ffc6851bdf01cc0a94dc39b8605740388ade9bc71a143418de31bfa37bc5c883a5013e0b326fec6850d0637e60d183a49bdf37445bf87d904ce2d5c1348adf009201c46f18b411bde2b0c6fc8159011636dc18e8dfb844a2daa6fcc05301863734144806d1be606c40d681a9178a2c445948dbf1bef039404d8df58dbe1b8437186b70d761afc38887010dee06f40a18567023d37ce3428df18d060e926f7c0491bdb032402e4deb835236926f4c0e7025d378e0508dd116fe1f641508b9104ce2d5c1348adf0556378c5b54de78df21ea438e4de58de61efc3654de38092376e02e82251585371638988d18f821baa3ecc7d90d0a1a0c46883a48fb3376c3ec48d181420aac1508b6b1722089410d8ac316ae1f6e021805c8fb31f6c3ec8dc51ba22dfc04f81b1035a06a40d18bc516222ca407288d11b79374634280751ba13786239845c9bbf2ef42398ade9bbb355c5de4ddb836206a45e28b291bb3154c6de4dd7807e01723d0c7c30f41375618f812e9ba71c7c04d86c70dcd37263428dc89ba30a9c12f42058d0616020fec1fd003208126e7c6850d060c7c1d0443b8876018a6e2c1890d0a1a0c6e283a49b9b0624342818b031a2ca45888dcb80e637226e2c1890d06029c0578dc50d0a066c0cb8b111652372607781569b8f1efc36f4dc58b022f12468cb291682370c6df806b0d121a1c3428553125a246c12788d10286060c0c087010e0a011c04786bb0d861184370875708a2026c1db80c5175a11e45de4dc382b2056c0ae8af715be3706023808a9b7f12446dec5d5176d36ee3428683074136e66d98b569b6f1a143418db5813e02841d44db383a608426d8c1d3042536be05083a49b5b01140304dab803636a601381fa9b4f01146a94da58d0a368e03981569b4306c41d1c4a50b010e861d180ab07411a7630a869c9b3f198c1f1855d0a0936566ca873e8d03198c2a2868083bf07740ef865c9b3b197c2a4867c9b3704ec0b14d999b0200a26cbc65f09ba151408585069b2b1f1439a4d9389b213c23dac7b50c911db63de876c9b231a0c34e467f8cbe19fa6c7c76b0efb1f143be4d8d81ae0b326c5c65f0cf93626324877f0f7a1ed2684c68506ca0d9c176825c98bb293c32e470b8e161cde3de8736949f008c01285aa949b078c154825c89a70a9412e44cb8996028c2694a4b89ae13ba524cc5d04da3422523c1d703aa361a522c3651b0e01d40ea82a704b91786069805c8bb70f0422c45d580ee127c1e0845e8ba7176c2ea85d30bc229322eaca4f0baa292a2edca49148e176c52243698d0a0dbc1b44d878d0a0da26c2c4a5035e148c2be4d838f521be26c0c1d703b219726bfc49f081535f606c8d7b887a017a6bcc63b0c8635de1518d75895202c26b9c6570a4935c624d8d6f834a15f26b6c48b097535ae068805c9ad3034421d805e9acf1a0c6ab8d5a8f071efc3c141cb81ce04420e3c1cb013e071a6b2c65f0d01358e341868513a1358606980609abf035c16a4d5d8f7e1d7a22cc077093e11626adcab90aa62afa6acc499085615fe1dc840c8af715fc056857a9a9f12646a74d57834a126c2c04d55893210cc2064d5381aa10e402f4d51893210cc2054d4f886613420f9c1f903e600a26a6c56106ee1a326a5c5610d191eee3dd878f8f861e3a537c44b0ab5296e07a815094ab295452d852d14dd2956297853514a9352626f84e10051351e0ed82a5043135162b384db0aa9350e25884b51481) (ReplayFast.packedGroup 6 0x1a0c73087058e0a0172730c0431cbf086c5954e558e2a38263dc86ce9bbf175455c49399b9e002c0338e55028e1a0c57f8ddf031206340c9819b165a2c5c5b38dfd00e636946d78d57015e0a9c01287d9159e18fc5b28b5908be09a431a8b630bde24e2033c68500ce01ac0368b1716b206a47044e55816639526efc00b15fe01540a38e5b051e026c37186bf0dee377a72ec0a10391377e72680550d0a1a0c6ef4e5b892639662ea8b629caf015404d8e230249395605f80b9155e375c5674e4d81be03947264e53818e026a6cac2f31b2a0d5a39fc7c50e7d394631a86311775393e06c81c89c9b37ac58b4e4b818602fc5554e4994361a8c50e4e0f80de1a0c7078b1901361b8437186bb0d7e1c0437b8143024a154c287858516f5391e6e880b301862cbc0d181c89c8b06340c98b1294cf14445334e4384ce2b324cac683132e26542ff89909c831f0436b4d679ace2aaa348c691150938fe0678e3d8092022a71dc7c10e4d38b62528e2c9c73062c0ae809b010238de36f87bf0da938d6038803f011527363428683139a17ec4e449058d0a29fc4e5813b120938ce02f8de18d121a1c01f804103091ba624b8de08d93026c36486e89c631b8c04d4de180e23782717c6850d06195419683a09c5b1a0c5c04e099b4a0a9c6fcc02304c537266d78b309703148c2c2493b892624de2ea8b86919b01cc6e4424b8d0624dc49c86031275002e00587d91ba20aac0a386850d0623345688df904952cce37b811c963b037c0728deb1631092e5b680b900d20a3c15586850d062cbc1d083a5064e06240d881a916022dec1258b18919b051c0058e0d0fb20aac34486870d0a1a0c03682951c1238b41d083a5061e0c9c0c481b10352060c71782691666125458e80b904d22e0457d8af907662332599cb3d164a2ccc466c15d11992e0602a829500da026c37186bf0dee015408e800d01ca2e042ea8b209c5f2b2c5638adb1592030c02a84951c2703947094e2d855637f2715c0d10fb5387e063848f1c3d1cce399809a9c4338842478aba9c13051c00582ab0d0a1a0c5698df91c113896287857a9c23010402e4e09852a01b415586850d062cc41d083a5016e0c9c0c481b103522c0c5c68b1b049712540ae8df680170aac00581d30496002c15581470d0a1a0c7088e25031206c40d681a903460e841878e089c53388c04d4e139c56026a5cbc7b90ded2cce59e83b3172d2c761478b0516662c7402a80e5018604747098e238dee1ee43714e0980e238240248e231c5138ae3728d830239388e02e8e23156a08f45604e299c322cc458d8b6d16062e3414a805501ca125408e86f70d7e1b8c04d80bd018a2acc5c48e2788660182712c2ab1be5388e11d823f173138861478e171576387e04d86350e671b9c16386c78d8e1cca70ece1d164a066c57c4e1d8326065c5864e1b8bde2c2270cc06b00da2c6270bc0c7017e2aea005c2ab0d0a1a0c00583a49c1f2c640c98b0095cf01c40b88dc0845f1efc379400b80161a2415580711c1209f40a3809f031206c40d681a90346383c036829515ce084418e8dd7045d2b9e5a38afd162a2cac5a980c3092a37dc038815902b6022c0238ae69bef01546fb4dc78136371c3654e158baa2ce2709cb05172e015424a809a9c1f068c0d481ad03620624342868316da2c645808b7b165e0a3c03580e500aa1254061809b0dc61afc37b8ddf9bbe0e825a4c2ab04970c74108400b8d120aac0388e0904fa051c00c8023004e37ac5a4809f015a06240d881a3011e022c22f846102b2002c0d68e0e8017008c6f581cd00321a241558e0904fa01b414a8e1300aa002c70a8b1b171a2e1c07284950aa617bc22a824b0285385611882671702017455c4b81852a01b424985ef125a094c39386bb0dc2026c0618b130aa62cf2005cb47162a2cac5a98b4d01ca030c0054b4985561a1434183a9063a384402e822f168e2d2411d8aac845f08bc5598235170108be118822f1569384e34482ab1c1209f434286831c260ea418e8327160a2c0c1178afc9c27008c6f58027015a06c40d6845f16062bf457c8b09161a099c2f785531259383e7078b009c231a14341809f0749383e5978b6d16322dec5ba80c3051e01ac072800b892a154c0054e098d0a076c131475788560fd201ec1cf00da11e42398bad176e00f41db80128d871a1434181a90749093e01f8060828f051c7048e0d17362d5c1278757046a1b0a706c6850d060c741d04e09828e2d5c127875716d6087c3614ddb854e0e92361cdd71585051e1278757028e09ec0248b910d86376c5b54df5861e0e82361c6c30312093c0a3827716fe01b413d8b91051206c45e28dbf035a2c4402a81a31682030c04d86e30d7e1bdc0d48b2901ca02ac0e98de38422377e187811c9b9b0aac1964daf82d237fa361cdaf0d862b0a6d7cdf305562dac127814704f608945c846c3849e01243ab805c849f093c0528dde849f2b7c0a387d91c162d0405b82a100d21a243438daf16fe1b0c6ef81b1035a06a45e28b111652060c0ae80e500aa36fc6e686831bea026c1488b6b04220c3c08e86f30dea1adc35d87110e0206f40a181410ad2093c4844ddf828e380c3ec46c3828e1f6415086850d060e9456f81470fb2382c5a080231bd62ca40ae8daf16fe1a2414181d316d60a4402b8027016e)) (q (ReplayFast.packedGroup 6 0x3bac779cb551de33abc5be4eef965e3abc5954eed817a2cfa775c209152e067c0d58189015a02ac0298ed70f521be438b8b3f1dbf062405280530d0a04740dd80df1dbd08260d48209062e3ba61168ba69c0b026c70281c0841306a446682091dcf089476c4209919a39dc563802d03562c3477081a9160e0a5c0cf8afb017a062402980ab1dc6026c37087c10d721b7c3df86d5152e027c0528685041211240aa815900fe3b9613282cc889323340cf8afb015a029401280df01d2117c0098ae1161211240b080809cef23346ea821f15fa39dc71e4ee380da01a45808ec5158d3b8624885d516113b7e0ac81549dbb124404d4edb8922398276ccb83062e2c0a73bc8cd1cee2bf276bc29103a201b434186e50e3a026c10685c30c0a18ac6df8bc49dab03940c9806d06a60c5c0a08ea7172e1c0a769c99713451cb637382510f121cb2768c685168e2db4124c07504913b3e151862a9d933b245944eaf83aa3aba766c45f16993b2e05784d09d930d4c5bf474d8f721d32763c29d16b13b16038868504ea097a3a2c7450f121c1a761ce3701353b060ea81fa9d7f1b8404d4d5d813612f46ae86de9d7b0a8c31d4ebb817a02d45968e43159d3ae607180e1162e233457f4eb796da0d4c5c14eb580ea3a1a759c0cd05993ac61ed81f29d5f1a1403a827104c12d260e98b489d57014c05a8eaa9d5b02f405a8b31165638f45654eab80fe016c754ce090db13a9e072811c9d4b136c2b385568c2f035c30b4ea38d061a140d488aa8c2f067c6d28023119a01cc32a8e0b0c2e0cc20a9c0730d121a1c342829f059a027c06681531b4a03a40c34617853e02c410982d50c2e126431d4ea1853e0b3274fc6890d0a0a141418e9d853a098a743c6851d0d3a6e02980bd031a06ec08e8e99972e1c5274bc0411ad53a563b487470db93a4e58a8e91819a09ec1664e3d80e2033413d8e3c9193232435488689d1f035c0e446c98d921da2746cb171d1708b45934e89808a018a743c1db054a098a41fc83f112a03ec41146c58e5a004c3c486c49d0b0a7c1084e83802e00fc740c18702a939fe04f8e109cfb18e43144e7b853e36ca73cc231162939de34486870156027c0cf82cd04f6061a49cc93916b52a5e43486830d521ad454b4e758dce026a739cb1f119a2c1a738ce0b0fb139ae16e82f486af0b741ab4d6381a638424cbc685132e39ac6b14e6d8d0a39b2737c635139d39b64d189978d06265c1bd83851439265e341899706fe25ba735c38312bd398e16e82f29cc317545cf4e51973e124c5d44e4580e61a147224e4783520ea2722c26104be008c0558da49c87067c6d74aa18d5e2a82466c1a71199375603986851ba938be0398685005a00bc56a8aef1bab03a40b5815495cf032c57346eb8dd61f043664b99963217bc59046bb8566375400586bb044608f45b446bb8566375400586bb16be089c5cc4d5b9ab62aa26eac685055e1a0c1d282af0d761a0c05681ad0c56173c7174d95893a02c2361c4a90b011aee15986bb12720abc3618dd51b760c746ca8aaf1c1f08fc5b44d95808236526f9c4911cb137561578dfd1baa0c742e782169bab1a243438181165a2c5c574815b10151b0e1598939055e1b0a6e0c231168536de0648e3495c703a46f54ac5813e02946e0482b90562b8c562815b15912b8e0b0815d15c520ae5728b1302be2b2a392c0c315951aee35d8725055e0acc6ca80171bd6086c4154d958d06017405180d5105f190c314482b8d0a20ac41780431bc22c5409d880a96a30c140fd4a49855e37ca496c68507491c9612581890d7624b46d280171ad6092c35d892d03123694074801700e61a140a986890d0e1c92496c189125a005c6f08a491baa1ada524c0d1038524b66b586b7063e36dc02e490585ba3652392cded030d1ade7228af903162bea125c2b30495182602b86e50e3a026c304820c857b1efc392424b828e24e402b828f057a030c4968e0f1c8e01bc04d86df0d6e1d7c12547059cc6390c568424b8d0a1a0c38281b51272002c0a386890d0e005c01f80411bd6061c1258e610ca210cc31e85d11ca22c8c5dd85c51209092e01f87d9008a010c061800b028e194425586350c7e398420a8435097a12e42e8859508c6092c5248b509cc3006c005865100ca028c2e8840c9c8f24e42ea8e17844e2ed2707c48f09262b026b3c1b10b012b062ea8baf01aa10cc032492d92721aee112822715810b0e2ea8b74857b24e40a38e61057a089455542bd9cc2373c14786850d06068c6fe80a1014e02bc15383a103860c3c0ac8e0f057a1f640448daf08ba1aec49680bf1c2e2ac45548d670bde0b0c4fd492d9c3224b235dce1916422c2455c80e5017e1aea707c683091e124c24a85d5175e355c5d946bf805a020215ec5d5057a089455c42bd82b21a1434183a1061e37f415380af0346373c02b828f00de1afc6d78e0f0bde0af4496c225154e2aa407286ba857b02fc70b8aa91ace0af449646bb80ae1a0c04d8e570dc2089428786bb155216143808d5b0285383e5808b1d1c8e383a35fc06f00ae0a3c733809b0dc21b8c35d86bf0e4e1bdc7358b01163a39a2735c06f051e07442f7822504a609a45514e69823a2c02733c0bf01722a8a732c21b044a2ab2731c26d04d22d12730ce61034603440e1805d1bc2005c6d24e618d0a) (ReplayFast.packedGroup 6 0x2f40c4805302b238bc0de8ed59daa1c52775c415015a106c5ce8edf8772102a717c6890d0e06d410381830d0a1a0c18783a1062e2c7c072811b03660624029857b0a1e047c37987bf0d9638bc76f8ee38a2e2e8a76fc415015a027c2ca8ba1083e133423c8b9c9c5f1a2434381b5040e060c0ac86850d060c3c1d08317163e046c0d98565017a014c02d8031044a38bc76c4ed78d061c0c76ac7b90dee3a4e712811e95cb1a14341837d061e0e845b0837b0706215a1bec0bd0236081c0c4805306fa181458b806b1d4e1bcc37c87bf0f521b543728ae501363a4c75ccb4304722da2749c207162e01ac05e809f01560adc5ad8e3d059a2b3c1328e8b805a3a4a572c6551be62d9c0d8833116c23bdc4cb844d1cb118161038e8b0312089405e805300d63a9c37c87a90dca1c74302821f15c918163028eb89d77170c3154eb9843e08b47794e9382ba01fa714cb7f1d5e2d5a302c05303123a9c37c87a90e561c74372806b017a02b404f80ab0d060744148809b041a170c166862b04ca094c1288ed70c0a0d4c0d88ba895cb062405680ab0d063b440e882910136083449d85c30c562e421bec1b5040e1a24343818306fa38a403586890d0e06d4103818300a606247148ea7043e089437b87b90e0603940ac80ab15ca050c0a085531c5e3b445c6824703623ada717c0ab1d8a3a445a98b4503623b545a54e29840e02ac112821f1c512b960da8ae49c533a4c58d4ae58d121a1c10381830156089410f85d5169a3a445c3437d840e056405e811b0312014c58b806b01ca3a9c37c86f70f521ee437287030282050c72c806b031219542a98b6703620cc45b0899706fa113404d4207831202b405580a50caa1a1446681a90356067c1038ee31dd62b941988ebb16c22d9c5968f0f1e222d64722826304ca008c013815508be05645b1806f1c520eb477b8b5b1dea3b143d48acf0db601fa714cf0f1d7606ec74d87171d721ea457486db1baa01fc5674ae5815a02ac3418eb51e3238a47858ae49c5301b403782c295cb3ad47758ee3033e06a40c480531c522dc459780bd1c5e026c3718ae50f7200145994e2f9d6a02b40558683053611245bf4ae59dc6067c75a8b2f017a06a45b88eeb0312027c05580a500a61a1436f86e30f7e1ee436a87110dee047476f80df075a05545b68159059a2b94132807e9c533c1c7758ee3035206240298efd000a38bc08e82931c513bf67838eeb1dc606a40c480ab014a014c3428efd02aa008c06f811d0df21ea4372809b05260a5410985cf17513c1e0cf8059017a392c05a8f0716613bf60cf80591e3a3bf40d48f1d1e3e056478c8eeb1dc62a5c0cf818900a6026c36f86e30dca2b943df87b90f523c6c38886f70e8609a4126812316622e0c0de856b071d3c7e149828917053c760ac81a9031202b405580530d063c747838ae501360a4c14a844917512b967758ee3033e062402986df0dc61efc3dc87110dee04740708ae51dbe1ad40de4ae5959637545724f07952e067c05680ab0d0602f40608b3b15961ba47838b389e3b05640cf8f1b04ca054a78dc0b51dd63b8c0d48189015a014c03f8eab0db21b5c20a87b90f821bdc37081230136143c14982951752173c2084f199d6a3bac771819f035606a40c4809f015602940298685174a2cf45bd80bd00da0a4c78c809b0dbe1b8c3df87b90daa1c4437b8edf023a0eb406f800501c22e340aa8af5059a05646ea826500fe2b6a78cc1ab1e2b3c5478bc5d517653c5605680ab0d06124c2248bc49dd73bac0d5830f040e2d9c77d8b5304722f0a789c5ef17653bae103819f0352062405680ab014a014c3428eeb1d762d845968df31e1e3c445ac8e4504c60994011802703aa055422f8b4302b22d8c0378f130f821b5c03f8acf1d8a08c45ad4f138dc21c4c04d838103753c461038f0f1be606a45b08ebb152e062405680ab00a61a0c036829301361b7c3df86cb0baa2d8c2f78b6b0c522da402d823f084e2d6c31c8b649e1f00b40178acf1baa2ba2786c0530066108402d4f0b892a11246df4f0985362dfa783c5ef1cfa2d02780cb7106262dba775c30f01563bac7808db31e0b17545a64f039d6a3bec5a24f019dd60c3c05680ab014a0844013845f04722ed2775ceb5061e2a5c77585ef1df63bfe5a2823916f93bee0558db29dd70c3c7754db9861e02ac6dc4eeb8156084410b81d30b9e2d5c11c8bc69dc7081c54b88cd15fe3ad458085d5161217bc5888ee1815a02ac73bc6830893173c31542098b1e12f2103ca97033e06ac0d488cd031202b405580a500a619543418685040e0cc41048eeb15f62c1c58680bd052e3b8477d8ee31cee026c56386df0dc21b8c01687bf0f821ee436a86b90e36087c57e8eaf16020744224820d02aa170c0ac862b00fe2c44126869712c93bee4668eeb044a2c0a775c19f00b23bac77d8efd817a392c5984efb9dd6082446681a90caa081c1988a97033e06ac0c480ad0156014c112821f17062e345988ed11dae1ea437c87171dea3bdc76f4ef9892a36fa775c1a9045a2e9c77580ab033e087c1168eed041223340d48655040e0cc454b81ab031202b40298ef31dae1ea477b819f03562cfc77a8bc29def1a0c342898906fe256277ac7170df2062405280530d0a047409180df0ace05540ac81bc9dd7067c10f822d1dda))) (q (q (ReplayFast.packedGroup 6 0x2ea42fe809b0dc608c411d8eb88bfb1a0c2fe860114390ece03380ad0d0602ac770862900163ad4103868507660aec51089fd134a28641268b7f16322dc434b813f02760e145bd81af1d362c021d9c0671d6a02b434180ab1dc218a400587c3040e062402983b31c321a0c34287331442269450c86071d922ea21d9c3ad17520ecc2498e6087670ecc1d68207163e019c75a8e190312014c04d82310dc63ae65a58eb90f723bec58386f7061e3a9a78ccba5035e2c1a788c6df01353c2e3748b9e9dcf0eb41a989149dc30df431e4eb996962e4c1908efa8f873c7c1468b7086fb3b84033cee71c1e019c0d08ee7165a02f41038b1700d63ae40c480530f862d9c6f9809b0dbe1efc3af80ad0d0602ac1be86290c5a18e45b48b650b1e109c25e4f078baa122c5d94ee79dce1f0c7494ef5817e0304598863916753b9e773837d00ce06841038225043e08b459f8b27171e02b434180ab0c521a1431c8b5517761754757858f176a2df42a98ef386a626fa773c067035a3ba275cc067035a3ae414b8ee89d73019c0d68b6105260a345ac8b5b1d5e3ae21bec067035a0df414ccee705320a6c5b04ee796d60a5c5d4437d9dce019c0d081ad0f8602ac052868506fa2dac5a08ba9178a3bcc5bf826303aa087c5ab4ef3840e2ca4035818900a636fc04d86e10f821c9c380809f06a6074412882651b8637640a2437d9dce019c0d687c3040e0df45b38ba5164a3bcc5bd83531dea3bde2498f169deb3bcc5bd81d1040e2c94035818900a6026c37087c10e4e095c2f78f169de702ac052868504c62b360ea821f16a50df603381a1035a1a0c5668ef31dee3bd47838b2d16c22d8c5ad869706f93c1e05582251da3087c768437d875a0df277bc2071ddd3bce56682071de63bbe58b822516352b361038acd152e2c5c77785d517313bbe1038e8b9d5e087c58a4acd80ce06847798acd165a087c7774acd892a3b9c0c4805300d6026c7798ef50dca1ea43c386df0f7e1b5403381a1035a081c05580a50d0a3bdc7838697159a154c5ba825f1d8a09947458ad69e0f01ac05580a50d0a2dc412f8ec504ca3a2c56a4acd80ce06840c480ad0ca215d42b8850f0b16163c5668b7916ee10c477ec5d108212b3610380ab0d121a1c3418ec51d5e060c47f815d043e2b3277bc6890d0e1a0c5b08b6316b21a5c2a98ec503062b3c0ae88fe9deb02b405580a50d0a110422f802704c60b0a779c4951dce0624029806b01361b943d4874300ce06840d685d503121a0c3798eed1dc62e7a776c69706a60ec41c546f38d0a1bcc59a4eeb8bde2702773c067034206b43e1820701561a1405e80bf016a03045898b35167a2d045988acb16763b143748b2f0de72ce41a985ef0aa62702033c0670de53b8e2a986918bde1a423e1c067035e1bce57f822d161d182605580a50d0a07340e88263160118162498e1480cf019c30286f30f86046c32a83790662182275dc26504bd1826103822d164e08b410f8225062e0a5c0c480ad0156014c341868500d63b8c5988eed1dde07441a9896507121d043a187b90f521c6c304820d1d762d02771c317034a3a4c341896b12e615a44b64ed58bde2dc2726c1a503622cd2379c6f30f87181403380ab045a2e9c6fe8b3e8f671f0c3d986488de71814033811b0caa0de419886f31c9a3a4e1168bc29cb309941284e4d834a08b459f495b964a069458946f3862e3bdc34186f306fe213a379c6830d0a25942b4895a8c0b019c08d82070156195458b8b2d1bfa06941988b6116ce1bcc3028ae58d061a1477b837b07062712379c067165a06945b380ab023637f45b086550662081c58b80ad014a1a143798b5904c6009c22f8b630aa625ae341868512d628041c2899e8de7019c59681a516ce02ac6fe8b61040e2c5c3428353133e18162a98e5886fb154c50040678d061a145728df51d260df4572860503622d9c6f98e4d00ce081c58b80bd031202b405580530d063a9c74d86f30df205743df87a9159e1c443728ec50382026c5ac858f052a2d9473e8b6a9d272b943028e0f9c1e2d6a6ddc22515d308b45c746058c0a0c3c6dd4ae595d22b943024ae995ca06d408d820703660df40c480ab00a62c5c5b080e51d4e3a4c74d86f7159e05640ad87b915d21d045628ed516b20a4c76bc35307112b960da811b040e06cc1be80ab0d0a2b9458b8b611d262b3c76b815902b62ba45628ed516b20d4c4284ed59d8a09dc76a4ed79d262b3c1038b17031202ac05280530d0a38bc1a98b5904c63b140ea8ed59b822d6a749c207162e01ac1be80bd031202ac05280530d0a05740dd8e2f0e2e0d4c3d48b590db6097c132802d00fd38be072806b1dae0502572c1b50236081c0d980bd0312014c3418317163e039457281591daa06ea572c31702363a4a1bec11b0d061a141be830f07422b9418b8e2f1d271afc749802d00622b545a58e3d1dcd3a4e1038b1f01ca06d408d81b3017a0624029868300b61b2c3df86f31d251afe0da811b040e06cc34184151dc62e8435f8b9d083e2e8c28b857a9dc710947718eea8d7f081c58f80e500d606d408d81b3017a0624056809f00a63bcc08f86f30f7e1b5477a84cd08c211e435f8ad49deb027c052815b02ba2bbc56a804708f20232779c6831c4938be10386850d060c3c1d08317163e03940da811b0366) (ReplayFast.packedGroup 6 0x143c77d4eff8baa056410380671d6a38640c4805301361b8c3dc86f70dc21f043aa86df0f7e1b2c04c838902ba3c0c770850f1df6115c5ca8ad71c7a08d45a64efb815a014c1da80070816105402d4ecd82b2019c75a8b2f16de2d160ae8ad11c7a08d45a24e2f8dc21f043aa87270e0238640c480ad013e38bc0a28143001e3b341a98ba90baa115c5cf4ecd8dca1ea43c386e10f821d545b882c3165e2dec5bf84510d2e11842b8858f0b162ddc5bc8431099938be0c4809f014a05646ec8dc31c5e2cd42ea815b02ba2e7c5778ad50bde011c22a8461011938be341868506a627144e085d51c371a5c7894dc396822ea46e1835304ca052400682509bb31a0c5b88b7b16fe2bd634b88ae8133081c0338eb51c32062405680ab00a602640d181a51e421b3c78e8f1501361b9437387a90f121d0c3d5837d0baa04fc1a9844917661a5c1c5838f061e1acc10b85c30c2111261a986830d0a1122562cb0d0aa62c2209fcdd9178902660338189015a02ac57a81b1035e0264367813f158a175473b8dbf9ca20d4c6df8e159622124c5844dbf80a638ba562ceb51cee3962367c6cf05260a5473b8ba88d9f3ad45b88e77166504fe04c8af5035e081c0338eb51c32062405680ab00a6026c37087c10e021c9c2ea8e77071a04fc0a0800d01ca095c70d8b10827f2bd404c838d0dc61ee437b81b10aca0624341813f06a63c221c6c6e30f721bdc36f87bf0e2206c40338eb516e236fc597409995ea06bc70a837d01320e345a0409980ce3ad472c8099027204ec0ac8389040e38640c480ad013e014c0ad815d1d9a124c2ea8b0915e22b5c71e8ac5169a099401881cf04a21ca43dc86bd0d9e1bdc009805b1dc20ed420a850f08153b360ae8099027204ec3428dbd1b862b7c245844d0886099413d8bbd136609545ab803d0e521ee435e4e598586124c5bf4e1595ea06c40338eb506fa3854726cb331e31385657a81b106fa04ec0ac820700ce3ad470c8189013e0294029809b0dc21b8c3e087b90e021c9c3aa86f71bee175470a8b411c9a2ce41d985ef08a60954230807d04ca02445654e15827204ec0ac81af0712081c0338eb51c320624341815b02ba3c145708ac71c7a39626fbc20700ce3ad470c818900a6026c37187b90dee1b7c3df871107122dc41618b7f1c2a38f477f4af5840e019c75a8e190312014c34186851e3a3c5476681b306fa051c14a809b0dc61ee437b8af51bea2c3257acaf500ce3ad478e82071d9a06cc1be8147052a3c5470c81890aa6175459c8df716112bd610380671d6a386478a818900a63c7476681b306fa051c14a809b0dc21f04393815902762bd409d8159040e019c75a8e1907123c540c480531e3a3b340d9837d028e0a5404d86e10f821c9c2a985d51672056c0ae8af115ae38f456282651df53b360338f151d6a3c741038e190312014c0d68f2106a60a4c04d8f250dc21f0438087271d993c5605680ab1cee3be478a4f2582b2019c75a8f1d035a3c841498353040e38640c4805301361b843e0872706fa3c945e28af5967a17540ad815d17662bd456d85ef158a099412a4f259e420d4c2a98dbd0d2e3c8e341868510ad3c865d285d50aa62e7a78ec2c30aa62dea78dc5ef173d3c665b8829517513c2678c8f059c4a3b826facdf51d4d3c0e5828ac71c7a08d457e4efb840e019c75a8e1904a209540e78b570bde3c12766cecd02813b8e28185509d9b00347664e5996022b1c57e8ac5039e3962770c053023d3b36128826507123ae604f80ab05993a6e0338eb5040e39e654b8b991651115e2f784569b7f081c0338eb5163206240298dbe9c2b019c75a8b2f040e2c640c480530d121a1c568818302ba35745bd8dbf835e2c047538e2f06f606ea6aec6830d2e154c47f4b3385263c2250ec1111055256e2c78d5c8e8339345d281a31679180670487628713019c05680ab071218045c18e77001518060338eb507122db41038b1b06a602b405586830d0a17545c38e77172211262f7869313a10ece1498353001e00440a4844f04ad0e2603380ad01561a0c22483b3040e019c75a868300160e247268b1f17522dc45d28ee31cc10e2630080671d6a002c3e183b3040e1a0c3428b33071a0e245898b2f06a626a44d185ef14390e362498740871306941d9806700163ad43e186011666081c70c818900a6026c37287a90e860e3434b895b16f60d4c1c4830f1df608c45a9438d840e019c75a8e1900161f0c0c4805301361b943d487430c020e34187838b1b7e08c47814dbf840e019c1a98efb1cf12cce10380671d6a38640c4805316823b240d28bc51b7e026c37287a90e860e241188db88c03081c03383b300160ebc3004a1d8d2e3c5c0d28e148e83181424a874093fb099c48f4741834a3c5a300ceb50d06393458f8ba916e22e9473085ef0aa617f63548a848767019c05680ab0d063b84314800b076617f41d68ba90c622e9a2fecee100ce02b434180ab0c52002c34483b3057e3ad43e182070d0a18042fe8b2916fe3b9c13e81d300ce3ad41038ec9165206240558053047608445cd830f06420e24588874101ca1ee459945fd80ce02b405580a5046217f41088f031cda009c0e985ef1d9917f610380671d6a38640c480530bfa026c37287a90e860c3c1c685fb152d180610380671d6a38640c48053163e)) (q (ReplayFast.packedGroup 6 0x2ce405880d7075e2e1a09ec6850279019e2a98095007a1a0c34280a300ce2dd44e983a51e41274e2a98bb7175e0d4c34b863b0d061a144e9863505aa2e1a58ec197052a154c77681c91671019e05485530d0a019a04ac095163a0a8c1568b8d165708945b34b1d894e025473b8e9316cd26f63428e87137929ae05f80b515a5025604a82ad0546154c2ea82068fdf1d7c25c4207970e06061128b62812b154c01e86830d0a0254103849d0c5206045334207807a1a1c34184a70c521fbc03b845d040e117a3f7c683012a29aa3ebc58f0fdd0e267058b86840f0eec10380b0812b154c04a803d0d121a0c3428389093a18a431c809903022dd45c38acd016201c456b828104d21f5a566cb8716ea1a2434280d9019e2ce4517cad705021afe1348ee681331a24342807504be098c05881d501310e2601e86870d060e2403b84a308ba117c05886290776081e10384868713154c2538e7716c608b45da413d80ea019e743826303aa019a04ac095027a0abc5178ba4827b00f43418685145e0e945d24095827604f40358053012a1afc2558acd050e0a8c15782a907122dc476d8b83016a00b41348ec300fd2b3635f849d007a1a0c3148acd030301dc0c0845c959b1a0c04a8a6b8aa600f43428a67874a2e7a35fc0950d7e0abc79046bf94ce01dc251845d0d0e117c1dd86bf090d299e04a8553007a1a0c34286f3173d28be342835316f601d474382a9137b098c5668b668f0b170c253862a8de70abc1d246bf807a1a0c31480b1040f03343214181898e02c204ac5530d0a0d4c78e80751d0e0aa413181d5012a019a04cc0cf0509025634280750552098c01384a308bd019e5b1821f169900f634180ab015a081c01e80bf016a03040338b1b15922c8c3748e7d1d35019e03380ad01561a1404c81a3034a17540c08e77012a1afc5d28bb3178a0d4c77546bf812a06042ea809903461a0c34286bf1382271437986971e351bce34181810d0a1afc4e286f30e8326ec2b589be8de7062410380671d6a38640c080990342068c04a80ab015a39dc1be87030f721bdc58880e500a61b16287811e8d7f025405580ad00ce39dc0c085d5013206940d181a10ca60d4c5838ba9173e17bc35f852514ce2e8a35fc099034602ac0568067007a030473b809506a62ea405a85d5173e17bc56a8ba10302027c2188a2f099a11e45ce8421174d025605580ad00ce00f40608e77030202640d281a303423ad43418b7116022dec5bf8b770d2e0254535851116f210c4518840b07722dcc2108b7c812b02ac0568067007a39dc75a8b7f0132068c5b881a516f61a5c0d08b0101ca060404a818900a6143c2ba87850f721bdc08f4181807a02d406080ad0baa02640d281a30342019c75a80ab0d061a143298f211e3a06041a98e77027e1afc5d986970d8a14945d8851113791b1604c81a5015602b4033803d016a030473b813f03463c842ea86bf17661a5c56b8baf1d6a3c741a9809f0d061a1421889ad099a11e45d5842117691afe04c81a5015602b40338e77027e3ad478e81a308923c821c4cba517422b542a98f0a83032b1456386e91615026601e80c1016a02f40338eb5165e2b2c59d86e9167202645a085ef03020de43a085531151060601e80bd016a2b2c0608b3b0dd22ce40338eb5165e02645a085ef0d0a2cd40c08353076e270459b844708f226ca0c0c03d017a02d456580c116761ba459c80671d6a2cbc04c8b410bde02fc5988093040e386434486870caa2cd43798353167a06bc57d80e507123ab4595818103a609ec0248e7b16a20caa1c4c0530062073c3628256813300f405e80ad01561a0c77a8628807b019c05680ab007a175473b8e9a807b081c0338eb51c32062405680ab00a6026401e81a1034606943678f1501361b8437287c10f521c0439387550f0e39dc2ea868307120df45b780e502920d4c35ecba5071b1a445cf437d96220df45d443898d062dc45bd8b7f0d2e15c435a8a0086fb03941a98148807b026410380671d6a38640c480ad0156014c1c481b1035e1b3c1be803d0baa0e3435e87010f821b846df809a8d7b050c0a280e506a62c1a1c6c0ab015a019c0d886cf040e3ad470c818900a639641c6809a807b0df41c481af0362026410380671d6a38640c480530d061a140ac8b1d0d7e175470a8e5101ca0d4c4e289c10292181c3818b411b7a1ee40ae848b088a1af437b8adf1d4e2ef44d7803d1b711afe0ac8b1d06fa02ac0568067071206c436781af0132081c75a8e190312027c029809b0dbe1b843df87c10d961c0439387551b8617545b780e502920d4c59a8b9f0d7e115c6fac00700b52dbe5838b09168b0ecc22b4b1d86fa02ac0568067071206c43678eb51cb237da1c4c099040e019c75a8e19031202b405580530d061a141be8e2f0d9e06b40a3829516022c741c481430e061ee437b8df48713019c75a8e2f06fa02ac05686cf028e0a5459783891c1a2dbc0ac8b449c5f0df40338f150132081c75a8e190312014c04d86e10f821c043aa8e2f1c1a06b40a38ecd0286003c0728b010baa3bfa766c20700ce3ad470c818900a6026c37087c10eaa02641c48ecd0baa3bec00780e51dff115c5844efb8baa0e24766820700ce3ad470c818900a6026c37187b90dee1b843e087550dbe1efc36580991dfe2bec59c8457023e) (ReplayFast.packedGroup 6 0x2d64596829d01ae02c21bec5d500d60654029809b0dc21f043aa80670d061a144dd842515ba2efc1a989c516e6065403580670dc21f0438083530292037c01e837d1782146c0984bbf8dca1ea43c386e10f821d540ca806700d63bb459b4add882a01ac0ca805301361b8c3dc871b0dc21f0438080670d060ed40078011081a05242e1820d070a22ba4ddc5d50dc21f043aa8701032a019c03586830d0a37d44dd8353138a05140ac8add16e7115c7794add807a3bc476d49bb8baa1b943d487870dc21f043aa819500ce01ac01e8683166e3b1434b85711462161c4dd829d027a3bfc22884b3150d26ee1618b7908a210b42318b7293570654033806b007a014c3418685054618a431585d50c5a3bfc5df8add16ce2da45ac842705260d4c04d89c513561b7c20187bf13761d7c2b584bc95bb0654033806b007a014c342829701361b843e0875516aa109c5da8b7d08a211941a98add0fda03340584b5580a6026c36f87bf0ebe12e4116821f176a2d542328e9115b92efe0ca806b00a6003c5df8b6716d2109c5ac8ef50526026a77fc68500ea097c77dc2cb01613bd6033806b007a1b7c37087bf0f821d7c380820902862cb40ac8ef181ae07125dfc19500d6014c14b809b0dc208b410f87c1176a2d54380872707663bc24dec06700d6014c34180a9015e12244de8ba5032e17542538b9f05321fcc04d86df0dc21efc3e086d50eaa2efc0038ef50d231a445b84ef58d0a111c12f8ad504ca11940414bbf88ae11445b88465088e2b524dec48900ce01ac02986830d0a0654253829901361b8437287c10f521d543c385d5137a2eb45df8eed06a6115c4e28ef38d2e2eca776c4ab0d0e1a0c76286970ae212bc2288a3f0586111c2414ec597662dec228844708ca2b6a5dfc05300ce129c244806b032a0a6404d8bad007a1b843e087010dca1ea43c38eed137a109420a86e70f121eac37187b90e361a0c1da800f002205241a98bbf0a1e103c2e1820d070a184425a8a7c977f065424480af01521a1404a8575161a2dec5df82630a363b125d6c6e10f821c9c380819500d636f459b83b317593bb60ca848916ce16345b549bd8baa1b943d487870dc21f043aa81950912019c6fa8bad137a163634b858d0ae126f624480af0152019c03589bc975b1b843e087550e02065424480a30152019c0358dbd166e11441a9846108c611940a28bad15be0564025808c937b26f45d9845716f515d634b85749beb1b7c3df86cb00a637d2773cb59088e2b3a76dc0670d0a2f145a08b370b1e3bca766cad5088e2dc2762c02302613ab605181c893a3119451e49cd81ca3b824e5c09b1c46047a417c683055e20ba4dbc6831742355c59a4327826e1a0c342818b0d6e2cd419383a8936701dc22f45ff8c5a1a0c34289d10bfe1a144e689ca93631a1c03c846509061a0c34289b3136e180c4d84ea7862e3a6e2f7895e9d270a7c0584e7b8d0639646ab8b2f088e2b2a72ccad9088e2dda72bcb7f088e2b7a717c6830956123c6de8e29855a20ba70ec41b096d38561568e769c270eb44d14e038d0600f424485809bef39540e04095832a01ac04a4bbb8d0618a431c822d1775370e05180af059936fe24d84a917791b1601e80530d0638b42528aff0b0a03943624db980a63b640918b02975302bc2c0406780ce2e8e01e8b518d060e8a59bcb7f00ea3a1c5b5821f1c512c7601e8138959b0a3414b8b5a8d731a0c15486290132190a09cc6830d85025607283171cad019e2ea809500ce2f1401e8bb3027202cc05e80bf016a030459e8b8d15b62ee47058071174a111c5bd85ef06a61ae414f89c9893202c235ccbc516ce1ae42e28bc28d73194434285d11391111e14e8ec4827302540338bc51766124c0358137007a014c341868502722e9435c8b7b052a111c5b382ab07520c3c1938e1d1c262b12223c067088e299e01e8e028d7300f434186851bb504e604a8067178a04e475a844916f504e604a8067178a124c035819500a60a6c04d86e10f821c9c5b3813916f617bc1a981d104ad04e60338b67012a2f14249806b032a014c14d809b0272111e1128b8c827301d437087c10d721b7c3df86d500ce01ac0298685053a3b1412f826315b609940e6802d071601fc22381390025242e05182d4920f01dc4834909877603342434907892e036c05847f3828e2ea21c4c6830711019e2ea8066871700b40414389921624242fc890680cf154c0338b37012a154c5db869707122dd41a98f22826b154c5b1869706a6065c37287a90e861e1c1c7838b061e0c5c56286b50ae6143c09a4389812a3be4035819700ce0a1c0298553053a2e1c05f80a71d0e2d8c5db82a7173e1a5c1c483af8b8a2ed21c4c09b0dce1e243d586330c21019e03380950aa62edc77c819700d600f40298a6716ea0a5458e87f3173e0ebc05e80bf07122ce23f9cb750d061a141a986970fe602c406d8acc963b12640334a678aa604f2033c0950aa63be40cb806b007a014c5d780c100ce0a1c04d86e50f521d0c5338b75163a2cde5cf82ab0542081a58ec0a10aa62c745db4a67814e3a1c14e820680cf154c5d780c1012a2edc77c819700d6014c033813d16ea0a541d7c09b0dca1ea43a183ae93a72ebc34186851672163c4e343af807a1a0c3428a67052a065c341868506a61a5c77687f30716)))) (q (q (q (ReplayFast.packedGroup 6 0x129c3d9813d1cfa2a0a518c195031626dc1be49c3959e38fc5a149398f6615c41128b648f6704f43d9858d0f6615c409e8b89093a0abc5c78e77045a2d6a3d9c571027a2e24033806b00a62e0c0ca87b317220a6c04d86e10dc61f043dc87010e4e1d5437b893712723ad45a28b6c927312645c18b91032a019c5ad8db9171a20be34b863d0d062a143288a870bf2174454047b3827a15c45c4849d1c2a15c409e8b89093a2e0c0ca806700d600f402986830d0a2b345ad809b0dc61ee437b86b91b723adc5b98b8c8ae315c4247848b13562c746de474186a60c5c4ac4571827a1ecc2b8800b0e82200e11d822512722d7a3a0c13d0f6615c42c6c00b1c3515c6255813d0f6618fc033806b007a014c34186850ae216343a08eb51c9a29fc0ca809b0dc61ee437b882f0c6a200c4e1892d06a627342c2482f8f661d0475a8e4d00d6014c03384ab027a18fc2b88a7f032a026c37087c10e4e1c0409b8a308e83163401e86830e8215c472887b3053201ac029809b0dc61ee437b8571095604f431f8067105e200c11286c516cd20be3d98dfb0ae116362b884ab027a1ecc31f8067105e3ad47268a7f032a163253fc7f316e218d42ea8a7e8b1b01ac029809b0dca1ea43c386e10f821c9c3808eb5095604f43d9863f00ce04dc252892d0b1a28c65bf8ec9146120be2b88e5100ce1ecc255813d0c7e12941128b6b16ce200e34186350d2e2a1a2b8c4ab027a1ecc31f806700d6014c3418b831722200c0ca85d5053601d47438b8701362d6c37187b90dee38a46dc8b8d0d2e20bc2b84db9807a1a0c2c285230a1e36e22b8c19500d6014c14d809b0dce1e243d586e50f521e1c37087c10eaa1ecc03385750d2e143c2b88611096637d42284e29827a01d47438b5b048e02bc768482f950a17e454347b3895604f43d984a7105d1ece255813d0f66129c5d647b3807a1a0c25387b30e8306540c987408f6738a43d98e51844a2d823d9c4ab027a190c72845c78b8e1ecc3cd4e7d807a1ae2728c06b00a638a4146809b0dc21f0439387011ca20d4c5184e518d0638a4253862905522a0a714c13d094e385470dcdbb16b52eb63418e28950708945ac4a7f973e17bc5414a3180ce01ac34281491386003415f825090071a0c3428eb7172227044e283278bf6270a102c683150e2a0c3018a7e827b019c01e8683027a3ad414f83270912081473b8ef914621fcc34880db01622014303880294633be40338e0312591a46341858117710c9e09e829f007a1a0c34283a5064e04f414f8eb500ce00f41d98e77175a28c43488e1a975b2e843f980db120e2eb405846918d0a0d4c5e087ed0d21386e3418b7f16e22ddc34b80db100a02c21d9c4a5094e1b3c5c083b3125a2f06341868506a61a5c4e24b81894e12645de46cf89322dda348c0b101b62ef2193c13d053e00f434186910d9e06540c983271c161d061be8b81160d1b3e3a08691027a00f43678e1514622d445d24bad97762e7a518ceb500ce00f434185811259273628780530a462c04072811e925b1a145bd8bc50baa0d4c7758bb28d9f01ac0298691027a0a7c367809b1d6a019c34189cd125a2dc43f985d5071927363488e15027924b6348813d053e3ad40338137007a1a0c342892d01ae02c43f688050d2e3b22496c6e50f521e1c2b2813d1d6a019c34186851db61a5c4e2857106a6163c59747fb88ca1fea348c13d053e00f43418685074a1a423a0c13d007a1a0c14f892c8d7b1a0c342874113891a4634884a506f91a4609e8eb5094e019c341869116e21fcc2ea84a50d791a4609e8eb5094e3934035805301361b943d487870956019c3418685175a16343488353138227142fd863b13851a462528b7a86fb06540cb8ba4827b00f43418685115604f2102c489040a26aa09ec37d027a2e84348848917461754728469186fa04f45d0806b007a014c3418691174a26dc24d818b1746161414c850f01361b8c71687b9160e1bdc4e6469186fa04f45d080db00ce00f43418a3117461fcc2ea8b9f177602c414e8690977701d476a880297471a0c1518e7c94630df409e83b389322e8209ec37d007a1a0c09e84890b020ecc77c8ef717890ece2448683054618a42ea8639177212445d7413d97460df4033803d0d061a145e08bbb027a2d9c5b28b6b0d2e036c4e2880501620d4c763413d832a01ac029837d17822eec14c809b0dca1ea43c380670d061a142ea83b3027a0d4c4e08e1b138904f62ea803d16f228c4161829d02792de65dc8b7b01b62b72518c1951776019c01e86510d061a5c2ba88050ae2143c77480b1053a2ddc51884151df928c60338683146210c45bc8d8b0a5e2a22774c1370d121a1c06d80cd01ae396459d81831d8b05746ae4df58ca20ed459bc5d108250ece0ca806b00a6026c37087c10eaa1c9c38080670d0a2ef459b8dbd01b60d4c0e883b308a21fb40a2825108c201f40ac826501222b7a5ddc683054618a431c8bbb16c92f061be80670d061a14253849917722d945de8697138a0d4c5bb8eaf043e2d3a5dfc35316e71a544e249bb8f821d521bec37d007a1a0c4dd858095bb01d414e80b0937b01dc22e49bb894a0df64d5837d1dd22d824d5c48d1e0d0df60ca89bd00ce01ac01e80530d061a144d5829901361b943d4878706fa2d9c5b58697138a20142b883530b1e) (ReplayFast.packedGroup 6 0x55c348833101be0a7416185850a1e15c448985ef16c62c240e8831702421be43d4871d075e0832489c8cd16ea2c040cc89068ae32dac1168bc685870a743428073007a055c06f88cd00ce2a5c0298683013215c448382c31e2e2d8c58481d10d2e0c5c4b2811d049a1be448987a905921c744cc85f90419241e3428073007a055c06f88cd152e014c03784930bde2d645808317023a1be43d486e5013602f405a8b2f1b5e2b422b8c06701321a14039803d02ae037c466805316fe2f1449b806d1df21be43d486e50ae2026a429c067162e3a2c3674571817a02d42b846918d121a1c34286908d9f019c73c4145952e214c0a28eb517021b3c2f785d509322eba2c6c067152e00f45918b29120e2e620a2c06710a624ec04c80af01520c9c01e8685053225ac46681570046037c13185d5028a12642c6496b89322c8a49dc0af0152019c54b803d0d0a126c6df84a116462ebc0ab85ef0046098c5bb4853815e02a41938067007a1a14252809912763ad4599885302ae008c07482130baa170c75a8b3300ce02640608489152e014c200896b00da026c36f86e70f7e1e2436587ab136e17bc78b8bb50d2e18bc30849b78182014c57b8bc7005e109c02d496b895618ec3418b7f16f62df434b862f084e28e249dc067094a02641938299018202bc054803d0d0a214c46681570046037c13185d5028b122454b8053028a01b404d86e30f721bdc49b85ef16c61ba4584493780a62c443748b6a828b122405780a900a605145ac8b0100de0c5c04d8e231cd1214e0608489015e02a40338a9700a61a1459485d517322c84757844704be01bc58a8ac904ca026c01884651c6e020a417c19916222c24401c5ef16011ba618b811c8ae32d046d78ade864f019c01e86890d0e1a141518571094e385419380670caa24e419888cd1d191b16343807300e201dc56484830ff62c8235cc29716b10c9e1518067007a1a243438685064e15c658f80731bfe055c07484a70ae10c9e1c682a300ce00f434486870d0a129c1938b230d2301cc6ff815701d215c62b880b0864f129c70a8067064e01cc7464327871a163425385d50d060a8c314862d064e0a4c0368067007a014c5a880b1013226ac06b809b0dbe1efc3af869116c62ed42138b548d2318b41c6858d152e112c6b684b9084e2f0c2c78b3e8b1b019c01e80bd016a030459d8ad91b5e2c8a193c38d00ce00f434486870d0a0c9c75a8b1900e637fc0ab80e9094e3a4c2b8c0cd01ae061a1c6c49d174504f6033803d0d0a2c7c5b8807302790c9e19382a300ce00f434184a70c5217543168eff05862ddc5ac8b7d00de122c14b842716a202645aa4327816a030472c414580ce00f43428b2116ea04f66fc8156813306640ce8b0d119a2c92048cb751d5e2d32033c091017a02fc0338099166216341578dfc8133299c033c327007a019c04880bf016a030404c8145017a1a0c09e89b715aa1fcc5d286e9071904f609e8327812202fc1938a6b16da01c47438b5b012202fc574432780ce024405a80c1013202f43418e571cf63b341938eb515ea2dea193c091016a3b9c05e80c11cf6026472b803d00ce02cc341832716f21a5c40280b1053a08b45be4327807a019c04880bf016a030404c8499028b1a145c48ba1177a39641a98bc113822ee42f78baf09421a4204cc145093a2e8c04880bf007a030404c813d1705051604880c1016a02fc5c48ba11cb204f61a980670d0a214a048c13d01220c9c0a281470016115c1128e5a828b0514193c091027a019c3418685064e1ae477c84570ae21b141a989c1138a181c5e28d5716821ece1d6899e8d8b024435c8ef91c062e9235cc091091238543628e5100ce00f432a86b90f662cac36247b381221b141128df28f0f09a448d46c58122122470a813d17060244033803d0caa24dc2488b8d0d7338b41988938864f024409e83271df2115c2ba84931c063c5a2bacb7f00ea3a1c6fd457181223be42b88e031771115e49d8b90864f024409e803d064e0b0c2488b1d16f50c9e24486b881332e245b682a90131024609e87b301220c9c0058802864f02440a2c03d149102463d98571027a019c035803d00a628c43628eb50f86026c37087c10e021c9c3aa882f0aea05145d087f30baa2e7c5dd85ef08ae1154007801108c2050c129815904ca09a456a80cf012105163e18a3100d61a141a987ed02920514193800d01c603940ac825104ca09a413385d50f0e2dbc5e08e2d12591e1e57b8adf16ae01344e143278d061a144e289c10c7e0c9c5de4575905e15c4518806b00a61ecc09e86c51d6a1f0c04d86e50f521e1c37187b90dee019c01e868316fe2dc41d985750b0a24b434b863d16fa18c4543457596fe019c28789cd0aea24b249ccae512d520be2b88a3100d6014c3d9813d0d8a3ad43e1809b0dc21f043938701127229fc4178ba094ff15c409e806700d61a141a987ed0292051400680e302b20944132826904ce20bc5798ad9169e2eb402680a3011524e675a8b77105f127470a46c58f6639442b88a3100d6014c49c829901361b8c3dc86f7027a019c53f8b6b0d8a20bc5b34a7f844a1eca4e1c0cf011524e62b88a310f6604f453f8f1f12723944035805301361b843e087270e021ecc033868506a61fb40a48145001a0564128826504d2099c11289c294ff)) (q (ReplayFast.packedGroup 6 0x2ada009c06b0d821a140098075053a097c13284471d5e06543f087df0fc5081631d868709060ecc3f385f900560c5c1028b650c5e2da22fcc6830f86265430185f913311f9e5b58317177a395c09f846512ed1f8e01e814715711f8606d89c88fbf004c03a8685053a0df61be8262828f00f45618493155e015c0a347c3930e264422589788e571a0c34288e311ae0dfc46c471d81b61be624d80b086fb034c1be46c18026129c14e86831dfe18a21d9c68709061a0c3428ac516162b1c23289af147e0e144bb437d803201720a3c03d155e2aec5568aa3052e00dc23280bb026b3b0c0414013802604d438e8b1e826b06540c9837d1c5a2c1a009ce19007a1a0c09a81471cf21f8c0098ab7173e1fcc06985ef0d820ecc2c086e9807a2adc79087c308660184020803f1bc220ac47e43b3894a0eca360c0d3089f1ba40e140138caa0cc409086830d0a0d4c0098b6316122edc02b81d101ca0c5c4b2895f0d2e180c5d9820d094a161438f850f0f121bec09240138caa0cc409083530fca034c00987e7062e1124588407b927200ae2a98ac5062e2d9a009c3530d061a143ef87e112b2257c22685530b1a17bc22780e516d62f1425281d10b0a143c04a81250df21bdc3d487b90d821cac381801304a20504015807b04ca05640458ade8fcf11245b547e5807a1a145578aa71d4e2b0a3f1c1471cf2195409a833116e22d645808b7f062e2d4436247d788fe10bc03046c58d062dec78e82078d2e26220a3c655026a0cc401e868705460e341038a97163e2c845548b1715f22c8c0698317094e02c403881470d89081e09a8207094e2d441c682a30caa0cc4343857101a602c403884830fae2e7c7908ba10ff62b523ebc68506a61f843f687f10fd62b14225831716c51d0657f8311160915c632a8331007a1a145578aa7156e356c3a04207871a0a8c32a8331007a1a1c5588b7116ea2d6458080d3062e129c05880710fce1f940a3c48308961f8a09ac1470ae239e430280d30392051c2b88e791c5a18140698121026a2e7c59a8f210fe617bc3e184331c66081c47e815d15a91f0e5d28b351742163c53c41359c5a39e470c83530f8611245b18b391e2e015c77c86971782274c09a84330136081c05b8ad68f870d4c71680d30d0a2d0409f86b9086638cc10388e90ddf057456f46b98d722f12374cde100b91ae635c8bbc8bff17bc2ff89ce876712641d98b9f17662edc1a9869713a50ece1d98ba50d9f11245e243b38aa60ecc35c8b350fe6163c2f78a788d731a141a98bc1137e163c5a04605807a1a1455b8ab915860d4c2f789c11c5a356a2b8ce8f0ae115d62a9803d0d061a145df8ab68ae30e34151803d0d0e15c454b8b2115522c8c58980d3094e02c471680710d8a2c94241844b0b1e1ff22b8c2a3028e00f42538e2d0ae22afc06980b1002a00f402e8abe8ae30e3471682a3007a1a142b88d5b1e42154c0698353175e2ce43eb80b08ae30e34151803d0ae20d4c55b8ba1166a034c2c78801016115c61c682a3007a1a143f689bf0d7a02c428d80d3157a161c55d445d975e031459c43af807a2aac0628aba85870b0c7168b7a85872dd45bf8b1916e2060634186970aa622ba0a3cb75028e060458c4207807e35820c0ce2d16f6154c6ec4147807a2ac406986830546129c31580b1002a007402f84030261051601f8dec82430484149829116c1048635c8b708133094400681d102922d8c2a98b6680cf1ea4377403d8baa019c01e86830d0a380454b809900ce048415382af08be051c0a285ef03010486342803d1be2019a04cca6700cf02647308067013239cc58f868500e600f40ab80df004604841618a970d0601bc1d78b611d6a2dc409e85ef0fe60ab422e8207033606345d28b350952355c5d6420780a6081c04d445d89123852103c0530dc61ee437b8de28133175454b845d01323ad436788cd105e117404c8eb50d9e1a14039803d02ae03a406f80250046048416188cd152e117c59980530d06081c6de8b0915e22dd4017806d0ae2026c2448e2f1df2181c5d78bb31aae18141d6886e8ae3014c36f86e30f7e1ee436586f700b6047c08e84150a1e0c3c2b8420788ba026475a86cf0d0a01cc01e815701d2037c012802302420b0c4668a9708be2ccc029868300de081c04d8491092611342458bc5177a355c5a083ad10c1081e54b8eb50b1a014c36f86e30f7e1ee436586f7040e17bc5758e69005e0c3c02d811f082a143c2b8c211064f02bc2054207847e2f1a04cc45d0242019c01e86870d060c9c46682070332063c04c8b0316222c2457d8d571b5e18fc5858483158e18d42328888840f0484103845d053204841938571048e1ba422b84930ae91ba6722826500de1a14039803d02ae037c6ff815905862334029809b0dbe1b8c3df87b90daa1bdc37482251e1e01fc56782771b811ba60298b030dd22d6a2b8c9070ae11c760cc80991c5a2be2348c3ad037516364018b1088bf2e1c5b685ef172111762538e150242383c1d7c1211b750c9e0338eee858700f405e80bf1b9229aa0a2ca8316d904f678f87c316d9048654b832702421fcc09e85ef1cc104f6090813d053a2dc2090c327007a1a1c0a281211d6a0a7c348858d0d9e12ac03b845d08be242474941218baa0c9c14c8145152e00f402986550d061a144298073119a) (ReplayFast.packedGroup 6 0x1a1459683ad133e154c3618b668273004c04c814702720eca2e9c48b1ca50ece1028389807e35aa14cc0e30281081634486870d0a0a04241820506a60df414c8b89177209a42a9891a86fb1a24140868515a62b6c2a981b312350a663428465123226bc134855317190816344828116da2b445bd8b770aa6119449581b39c561c120a3c01301322b3434181470d86015c0ca806b03120d4c0e882050dc21f04393825104ca06ca102c20517122cec5dc80c31db90816245809b018e031459841b3807e032403886871c6a023c719842f08fd06265b68b2f16f62ddc1d685530b1e27e20a3c68900261a1c341848303061b0c34482810d0a051c1a987eb0aa623a44d789bf133e246c03e81b91595051e5b68ad1165e2dec5bb8465075a163c4f24099959a0654035803d155e2aec5588ab300ae031c245835303a2026c37087c10e021c9c128826504d2099c5518aad00e2012404c8ae701962a9404580e302b2050204cc3530d061b0c3f2401380262c9c58b803d1552088403d8b1481232e845cf86890d0e2b54241818308ca057447d401380262e9c5b0803d156e08845a5807b80861782015c03f0bc1004e32a802b00f62d8c009833116120c5c04c8091176902665db86510d061a141a9896512be180c2e8895c802700ac03d8bb7007a2ae400980ab014a1a140d081af17661a5c04c835306fa2dd204ccbb3007a2ae44e984ab158101ee0158299002602ac05286890d0e1954328868501320cc403d81a503663abc22382630306009c0a386c100d600f45578aa715862aac5568aa300ae0c5c249803702ba02dc46f8e39089623720a3c685002602ac05281b304c6009c011801904be0994344868700f6069422381831d5e091c32a8099066200ac0358189015a192c3288653028e120c31d85d10b7a103421a842f0cfa141410285f907120ecc18b8b6513623b9a1c4c6890d0e060c1c28a1d0711081631d8bbd15be2f1c23285d28367004c03d81a50caa0264198802b013e1f0c0d98433049e195419887c30d121a1c3428183040a0d4c2ff85ef11da39fc41545ff8d0a2dac5a08adf16220c5c2eec15d11ad08163418b7f16b22b445808b2f062e057434988e283671f0c0d286510d0a06cc31d85d10d7a0d4c2ff86510ba218ec343868516d62c445e3831712ba1c1c4b0847f0bba10bc4aa407b8caa0264198802b002602ac05286510d0a01ec123844704c6009c10282070d8317446aa4207807a1a0c5578aa71586356c55f8317040d081632885d1040901ee360835300f61bea360cb7f16b22c0418b86c4813300ac009809f0156029434281a1035e026435c84331c661b0400c803f04c604fa360c09f00c104fe34286c106a604fc4968bc111d21bbc5a0413f8d0a154c09f8b3d15b617bc0ae88ec8df71a144af89590d9f17bc09f46c196fe2b445978ec516f51ae601e86890d0e2b0c6ad8abf15562f045588447030604867628aa28133004c0d781a1005602ac0528685024202641be87e30d9e11762a98bc10d710266056809f025a0262090c03d0d062b0c6ad8abf15762aac34b858f14f90266328805d00362cda015c06b0026062405680ab0d060e3431586290b8618b40158b63176a015c14b80991612039418b809103a2083438f87890df60472048c221012102665d78189015a06840d78b3908ba2ecc4d5809b0dbe1efc3af8209082a10642118bab17620ee428d840a8057004c055838d013e029401e86890d0e19543428099066200ac757844704c6120c00c8939024206940c186c10e560174557472b862e2c3c1108afc8d8324e4383813b0e5504862a98b5316ce08845e1402b8caa02641988013071a01ac0c4809f014a00f43438121005606940d986bd06a61b0457f8aaf16ca2cb402a80e5007e122c062809b0dc21f04380814102b21f5c04646c1834a027c01e86c1062e375c55346c183a2015c05580ad0d0618ac2e1838d03121a1c342870712be2564106847f089a1c7c02587890dce026c1d7842f1ac11af604f803d1bae2ac20d9c6890d0e1a14241818303660d4c38383b3062e2d9459687e7159d0ece3428afb16161f9c56341b396ee2cbc5ac8ad1160211940ae831711b500ae32a809906620e3400980ad007a1a1c32981b3076624e46ad8f1d005600fc1a9870708fe10bc1dc8d690a4a102a1d9c6870766120c35e835300f61c1a35ecb7716b22b4478e8465062e25da04cc01301560e3404f80a50d0a06840d780991d5e111c131801900ba01ac01e8aaf15462afc55d8aab075e2ab402b8297092211943604099802606bc1c681a101321af43f183530fca027c6eb47e38d061a145bb8b2f1e3a2dec2c7898514fa0e144df46bd835e0e3434381a1015a1a0c055862b013e1a2424181830fc60d4c3f287eb0aa61af420180648fd71a1456d8b3d17721f9e0ae846511cd1f9601e86851ab62afc55d8aab0b1e26fa383c68512be256422589568133048400981af071a1a1c0d080ab015a1a0c31585c30312027c187812d0e0e375c24180990fc62d9c1a985530d791c1e01e8d5b157e2ac41a986bc8133015c035868709061f8c1a981d1041a1c7c38d87890f721c1c3948ee501311f8e5bb8b2f15a23c745bd858f13a11f7e1a98e9a8f8700f455883530fc91b0601b8e388027004c01e87df1551004e009803d0fbe))) (q (q (ReplayFast.packedGroup 6 0x744128826504d22b7c71a8ae702b20a6457b420780ea00f43428aaf00ae3884132826103aa39920c0c03d0d0a2ac455d83530bde39ba02fc0950132004c01e805f15722edc5d98697027200f455c8e2b0301017e04a8013007a017c1038abf0273034403a86851c5604e402e42078caa154c49c83310342081c06581c8840f3974160405f8026026404a82070caa097c02f8b7b07660d4c2f78457132e0ac4727405f812a19542a9893900be0ac60d0833084bf00f45588d5b17822afa103c03d0caa2b0c5e280d10aa624e419881b3834207220c0cb4d170e1a24341868516ea09f41a989fc824301d401e86851566034471581210273006401f8e9f04c1048601e805d1565017e04c80950caa017c09083310712081a090c09500be032c038809900260ac405881210c0a393c1d94121807a2ac424c83b280bf004c04a805f013206cc1be82c280bf00f45598b6d00be0eca04ac09900262b340ca806b0caa1a0c3428095014a02ac0908b63170e2edc59c8057075a030c35e8bb3035e0cc45848e6d062e254c4b983530c0e17ec5ba8ebb0e65048604a80ab014a004c04c8685024206bc09c825f058209dc0c08b2d1cbe2cc20c0c2650caa0cc449c8acd032a01ac0c083ad018639b422683b108be2bfc02a86330e65117e736868300ae1ccc2fd821b12e60c5c57e43b196d6086c5ab41818caa0cc45ad8b911db20ec434185f8827319541988acd0d0a04e40c08b2d165e2d0457d83170fbd060649c819500d61a0c1d680c31cda11342c6805501361b943d48743030217bc3258b58830306545b58b7f062e3b5a09cc68508be3adc76941218026026409c8121172206045c644578d0a267c36789a2812b004c04c8acd032a01ac341809516c62e1c5db8b3900ae0eb406184ad0d7a2ecc22b85dd0b011af601e8ab916722edc0ca806b0d121a1c34186851df21a5c04d8a0113521b7c09d87bf11f21c446f08183037e03242c7858b175e35ec5d844ad970e2ce41d6803d15722edc341868505622dd42ba835300e203244d189a90bfe02c42fd849b0c7e269204ac013013212b404a8b510241192e18b85f98d2625ca2eec05700ea1a14057849b04be099413b8e1f04362d3a22bc68317520b02090c013013204840a2803d0d062b0c5558d5b157e0eb434b8a0082431a2434381830582028422b86890d0e060c0908b41167a3574708882a88af1a0c1d6845703022b6c2b8c15d0d2623e222bcbc515be154c0ae88ee824300f45618aab02422afa04acacd16b62cc422b8b9103022e342fc868315a602dc16080af0b0a143c04a8e2d16050b0603a86890d0a0b0412f44ad96a204e212bc03d0d0a2b0c5588aab0bde0d4c709420596da11245c840998ae21a24009809900ea0aa4342825f04c6075414282050196009c00c86830ca602b40d081a50c5212b412b86431afa14946a845718d12004c04c807505521a1412f826303aa0a1410280cb0adf129c058420581321a14154807504c60754009820516c62e1c10d8b4c840b004c04c807505521a1413181d500321a0c102809f015a18a425685dd04ad12b600c803d0bba2aca102c68900ea0aa4342825f04c607541428019007a081425480b10192095c5594205840a37b412bc03d1cca2aba102c03d0d061a145598b31171a03242a980b1093a2e242c789f9137e0dfc53e4099802602645b18e17170d02663418099015a02ac314809f0026095c0d081a5036612b432585708367004c0d9837d0ae2017c10241b38d120a0432a8331007a2ac45b68b5916f62c042a983170366244212bc683013202b40558629013e004c32a8139035e0cc412b86bd06a615bc325c03f0bbb389c321456f807a1a145578ab315562a9c1d6831712a5095e34480130caa02640568683015618ac09c81af066224e42e18acd032a01ac34386850502060c25683530ade095c59686bf159d095e02b81d104ae08341138317161d095e0e880570e3e1c6c3c487b90dce1ca412b8251089a09a4392809a8adf1954198868516b62cc476c85dd15a512b65b68b59044e2df204cc013159a0654035803d01322ae45b18b7500ae07441a9864b07122dd45c3803d15721a2434386830d0a0a0456b82690172246c128891f0e4e1f04370809b0ade2ecc6ab8baf090624642568469122e10bc5d5464b96ea0d4c5c3868316720eb436185ff8d0a267c34189a9176615a44d0457596ea2e1c3448685145d02660098683013217fc6ab864b00be0df41c486831aae00f42ba8abe86fb0d4c0098acd032a01ac344868505021b041be82690172246c3ea891d0aa611345b3809b03a21cb2360c03d0d0a356c3c38aa280bf0d4c06c86831aae00f434486850ca62acc5c685530fda38ac13e8b47123609ac569803f011e2b9c02f8d531afa367c5768b85171613b44dc464b807a2ac406c844e8bff026424e86830b0204e22fcc03d028a2aca2f0cd530909051e372809a8273004c09c81450d121a1c34282810306051c1a985e10bf2154c59e86bf15b517e6342899f12360eb41348aca8bc31a145988ad3171a05742a988e8828f2db45688b2f16f605741d6855311dd04e601e868515622acc5558d5b06a61eca04cc013013204e45ac8353028e0e245ad8b5916ca1a2434386850502120c567846504d224620a3c13916b20d4c0098b5b0d06) (ReplayFast.packedGroup 6 0x120a0c4c073007a2adc5598ab5051a06ec7438223155d054e008801300e600f43428153033e055c00b8d6b15722adc04dc06f033e37fc0b381591b5e233401e868315662a9c7338aa3154a0a3402a8199006a062403f86d70f821b842e9809b157612446ab8abe831300f413282691c8a2ac20a9c013007a093c009803d031200440a98eb5027a004c0c081ba84af3ad43fa81390b1906ee03788cd007a2acc7258aa7155601540cc83ad04ae2a9407081bb03562afc248809b0dbe1b8c3df87b90e221bdc0e0811d023e0c3c2b38938837700f44668aa700aa01bc3418dff02b206ec38a87170f721ea437b86e5023e026c28784890922161455f4257807a2ac455986890d0637540748aa30502369413481ab12521a5455f4153802600f40a9824f83022ada0a9c013007a054c0c4c1811571054e00988cd0caa0cc400881530303060412b86890d0e01746f6809f049d06060748e7f1b49054e49c8a97089a01bc56688cd012a00f45578ab31c962a9c18b819901361b8c73287b90dee017c5528305068d017e070811c8023017c00980730d0a00440cf81570046185c7424011802600f414c805f0026004454b8e850032008c6d2809f00ba017c75a803d15722ac409c85ef158500460098181061e017c14f8eb50026233401e8ab915562a9c558806f031e015414981391586124c2f7801101b6062455f869702a60b54132862d0c1e1e9c3d687b90e8e1bdc3978253001a04720c4c07303561c72008c03d1d6a2ac42f784930526233455380551556063c037829f15760ebc04d86e10f821c9c3aa815304ca094c00881cf08a62ab42328e911545017e00980730d0a017c0cf815700460624158c6851d390626342801300e6017c0cf8157002e035c4668655066200f40c4805d156d06263428073033e055c00b8daf152e23340c44207840e24e2102c2050e81062606b805d127200f43438aaf15722a9c5588317089617bc0c48ac3071a120a02fc01300be00f414cc181156d097e35981c084af010403986890d0e1a14741424f830e37fa02fc013119a1954198805e840f112c0c4420586260c5c5af4189856225a202fc05f0303034c03986890d0e1a1402e8dd7002e0104740409580aa015c57f405f952e2334039803d0d061a145578ab915562a9c02b829700de063c18b802b1586124c2f78ab11c8a3abc223829d04c609945568aa3004602dc01b81351b4a112c0d589890d2e2afa015c06f00ae00f434282a3071a2aec1d7848b01361b8c3dc871b005608340e681d104c62ac2015c2a30d061e12009c0131d6a00ac09c8e788057017c009802b03022e0c01e8ab701a23ad45b88b9f0d121a1c715805d169609f4020803f1bc201141338aef15aa02545ce4181807a2adc068818880bf00ac02f80d100ba37840e3405f80be00ac0098eb5027200f45598ab90d062b0c12f8d570c7e060204ac48502be119c467405f8056004c75a868901ae081404a82071c56017c06b8ea0840f00f455c84491585025601580d700263ad401e8ab11bae004c015803d1d6a2ac471580d7053e1a2404a41899bae035c14f8eb50d1238ac04ac283059902460d080b08057004c75a803d0d1200ac04a8ab7173e2e0c5b881390fe617bc04880d5031201840208043007e378413e87051056234a0c4c03d08662ada048c095173e004c75a8b7102721fcc2f78b35007a2adc0a28090827f29f435489f8812b00ac0098eb5007a1a0c342809515722e1c59c8b750aea0eb41a989a9134617fc09f8bb70bf618f44d2413f807e12a409f8bac812b004c0158095040a06241278353040e04fa128c1d303fd093e06a8eb516da2dfc59783ad0866093c59786890d0e1a0c0c1857115a10626009802b012a3ad4102825106a6081c0c4805d0d06027c051858084a318fc3418b6d16fe2cbc5bb83ad0c6a1a4c5104189831211741a98b8d167a0eb422b42078d0e1a14020803f1bc20114415848511d223b422588e6827f035402e40959d6a00f4559813904ad00ae01e802b027e2adc128813f0026081401e8095156d04fe015803d027e2ae4128813f007a2ae40098205012904fe009802b040a04fc10382518936034c343843300c200fc02284850999081e0098205027e025631d8094827f3ad401e8ac308922ac2015c0131d6a00f40158ab7173e2dc406981390fe617bc374402b80263ad409f8bb316ea0d4c1038bb70d2e004c75a8b75167200f455c86890d0e1a0c015807b15ae060c1418b4d02ba09ac46a4207807a2ae40698bb316721a141c68baf0b1e0174020803f1bc220ac475413f8026081435c8eb50d121a1c0158183027d08160098139894e385204ac68900f6034c14f8eb505a2017e6eb82828027004c02f8b171636089c593405f80be004c04a8b6081330aa431540959706089c5d3405f807a025402f81a501322ae4090c0d10391026603581950026026404a868300be355c31f81a504a20814090813905321a0c6ab803d157618d410380cb058306940e44207807a2aec34386830d0a2a8c2418465136a0dfc52841398272081a158c6830e0e0dfc4be42058026026404a805f040a1a0c6ab863f034a09440c0829981a2113a128cacd032a01ac5c88b6b177a015c24580c701361b843e087010e4e094401e81391585094601e8ac301a206540358b7f1d92)) (q (ReplayFast.packedGroup 6 0x94a3f1c5170fbf129420842d7819a023a167c2d701420b3a3ebc59b0b6516f626b852909e1053e2de878c823303a40a741138232005c08947d58c661e8a1fdc5a503e2116a1f8c3f100360fea3e2c0cf011d1f0e30282f28f830b846c347bf83ea0c2a3dec3e709ba0eaa1dec65708b60f0402883bd07e51ee626e84468f6f169401447b58b4a168c01447b385923bea3d8c36f0d191ebe30e80b08f5b042c185416581f605923d5c5d30f011ea62ce85f48ab713642ad47a7854e0d7c72347a580de124c304479f80e2032c0584799802e07ea23fc68b08fd1e4e1dc842d08151e46025808c871f0d4c1c7478b845e1b523c4c16100fd1e1e01f808c8f0b069c077814e8ef703cc170814e8def0ee429186f68ef302ec01c846901051dde21e80648ee318e42684769804a03ac07684130ebb172c32e475b8abe1a323acc3c507861972183c375060d1d561df83f28ea712642064751822a157c0c1474b886210423a4c77f0aa91d1e01f82b104f6023c26282d68e87186c226474185420b3239ec2a11b191cce21a80608e631294209472f891a1822396c1ad01611cae016841b08d21ca602d87279d520202097c1af025d1c961178e068e2f0e941d383710e2d1c8e15182cc8e3f0a54718471b83620e7a0a0c353032a050238bc2e71b0d1c4e1bb82828e1f0a840d8871c8e1b06c437f4157835a055a383c5c308191c16098802508151c060de80811c821c4a37fc2af1ae91bee30786d88def129420541779c12183c5cb817700b51bbe23480808ddb126420546e98b2a06f2373c4790dcb126426646e382f21a32370c0cf02f611ec04646df87720fca36bcd8103fd1b3e32f868c81fb241407e46c58b1614440de8e99023d1b0e30487ee8d8313b407f46bf948e07ea35ec3b908251ae62ae868c8aff129c2bf46b78a0a1cd2350c39f055e113234fc4c50c851a7634c82af074d1a6e0678479011d05de07f852b023d05d60ba81770d190efe1df83bd0cb9036606c84cc826b01a409a4695816e38e2349c0c11c39082624682088cfb01a4755464b8d0a291202fc18d00bd114e0c68ee0871701a41c5403d807a356a02dc05300b505060358140810701a4041425380da094a0a1c06b02850526035814880ff01a403f420d80de114a02bc0570419049602a8124823f015408f412380aa048a08ec05502391146037845088ab01bc22a408180d20202042c069010909560368254812b197c04a46498f7a1ed2319c7bd0f21185e3dc87768c1f1ee437646098f7e3c42303c7bf0ea518163a4873c8bff1d2439145fd8e921c3a2fdc78b0ee117e63c5875c8bc31e2c38645dd8f5e1e922e9c7af0eb517063d787928a0b1f1428245bf8f8a1e7a2dec7c50f3116ee3a3877a8b1b1d1c3b445758e8e1d422b8c7890f5514363d487788a171ea438b45098f821d2a283c7b70c9114163d8864889a7157c6cb44ad8d061a72241c0751499117e03a84d288bb03546a7408f80e2023a22dc6610b790c2e332830a88af01dc22d426380ea098a12dc07504b5097603a825c84c301d4130444f8d061a821b2c68506c91136341869a88931a0c34f44478cc6141a046c0710119022e038808a878319842dd43b38cc217021d8c6610b7d0ebe331850c8757198c284438d8cc614121c4c6630a150c263328308861b199418643078cca0c1a1b5c68506d50d9e342836686c71a141b1438780e6296a0a8c07302a1053e039814e82ab01cc0aa40138882004a1bec03d1bbd0b0e1e08d7e8563010c6b04299808a35a2148c03d157d095e01e8ab8849f00f455a4207807a2aca102c03d156106ee01e8aae831300f45554181807a2a9a0bfc03d154505f601e8aa882af0abc6ca4153834237a209ec7390f5e1cc209cc17f0d1605f204ac5470cf9004e0088ea300221a0c3428013074100ae3a3875880271a1400882a10d061954009832d035a0e92009c30f0022382c150806f0d061a146e783a50d6e029404f81b1002604f4342801105421a0c1d2809f0056375c342801105421a0c1d2809f012a0b32015c30f0056004434282a10d060e940d8803d1ab604e2015c01300221a141508683074a06c404f80a51c16373c35b806f005604f675784471ba20ac4132801900ba00f45548aab1ab62ab455180e5006e057405b807f02861b5404dc7bf0dfd00ae342801105421a0c1d2809f1c16373c35b80a500560b346eb80958d1201ec141402b807a2abc55882910bde00ac561401380221a141508683074a06c40568e0b1b9e1adc04a8aff15f22bec3048b0d158a124404d8013027317f44fd409b8022373c34282a10d060e940d88af9158a382c57d86890d0e111c0c18ac702ba23bc35488fe802701bc3418b010b1a0a441c6862b1616170c0628dd304190046008815300262e1c5ca823d1769004e54b801301363ad45b885ef02721fca04dc01316c2054c0098b930022088c5c140138026233400881530302067c6d78dff02ce19541958a971272113422581891d6a04f4102809b0d0a01cc0ab8017004606ec1088207055a0c4c78085ef173508163448eb5050201bc3418685160a2c0c5708ac716020eac01a80b904d2095c4948915070e04d20c4c0130caa23340a9832b152e00440c0809b033e36bc3438205040e120c6d384848303004c0088153030206220ddc6870bc2) (ReplayFast.packedGroup 6 0x2bbc1314b078aba11c424b838d09be26ca3d8c6850f612c16341865c960706e44584acb9366125c2434a61815a0e9a504c1b9104527be4f786a9159527be4f786af14c11aae35586b30d5e1ad454c46ab96061ab43558a089607287c3588a0a954339243548aa095ff2bfc580c6ad0d5e1a8c5064aff95fe1aa435a8a9c95ff288c3538a0a95fb149c6c54a8394361ad454a495192a21abc541495192a21aa44a1493f95fa1ab4357893e95fb252c35a894295f70a741314af98036080257bc4e300512bd61ca844e95e717ec3ca4af193660f1c1dd83c095df078c0ea845a95db0f944ae4aeb834e03bc0a84ae981b60b52573c65f0d0a1972572c0fb10512b8601482ef15bf139432e47d58b3a1f544b04ac989b2156c6c784ee953703ec40846c3818e1b0a549c4a30c7d26a614e8ac8934326a435389a08fab1f542fa4a2194421aa435a8a5e944327ac35389ee8d4b1a9435986b515351a9651086a70d4a2822510ca210d62283250cc945129a1aa449f494992921ad43598a929293281c3588a189283250435a894895b707ac63b4ad98c921e8a56bc19f01612b5652e86af13d52b4e51a86af13b52b463578a0695372a6c3548a08959f03ec40e4acd8d6a1ab44f64acb8d4627b24a2c6b50d4e2512564c2a90c792b1e0ed82a504c5045e0748116945b14cc29a852914592236297888c958b19843464a838d46251246ec05911b91b160c886c48e8f03343a349b981822a0a380c0b70e0126664dc8998958702f40de49af83621fba1c7c293071d1da625387688dff01c437f426d806e09b20cbc229135d05260cb814892d3198c4b446ef81761bba46cc2a111b12aa60d285828f1300d43c4472b81761caa104c0c5041119f6016867c83bb07745544a7f891629fa560c1ab02a129e60668a78947300d451c4abf834204c23fdc2ad0ff51a760d8869c80bf015402f4abd8d0a05540128def015a26cc0d4801092770dcc49d4abb83560e1a370c0470dc10ea634283a895730974154829d0c812ade2c881bc956b12a415480b09567129428b8792956319fc6c585d105560c7425285170f2636cc1d84aaf8a860e3247fc5d911fd2ab614f82168e431e3c3904aab8046005c1004a3186d628c41b14aa986360852553c1d304292a966f2805a95470b841b68364952f12a40d886990b0129161e888d291f3291447c8ca6950f034c16a4a859b0e09c432546ff81921bfa541c4250b2a12f23c3c0c90f0d04660d58118826b02ec24781348b5316a40144a8187721bb253fc3b708c6114222fc1db08bd0e9622683a48c4b074c10c46238c4602bc3124a7984ea012c0454a6b80ca018c051801b0815299e2ae838894b705a40464a5189b213ba380c0350e0129360c680c30fd529260fd83b0948b05840ad8c44947f066c08e4a3982c202dc04047038c1e1c0a380c1610e011bee01a80b70df509b613680828d931b2425d4a3186e20542517c91f0b6d095e0098256943b168422d49cb939630424e0c66513811a560358694940315743dc46fb82c21bea471c19311c527f60f58e6293a7274c5eb8bc902ba2f524e9c9d3179a057c5f049d382c2056c5e546fb81021bec07f49d18e6e0bca1eac03300b60f5428486cc8b63166c2d849cf8d6e0bca4e6c50907a5272e10d8c18938b089c5fc49c386da1a324e0c3751a9526fe5f7822717e126e6116823f197126de63f8bdd045a31e24dac9051cd526c6663822d17fd26be112821f199926ae10f8c30934b0dbc1b2497d807e25f221dc04508750eae00d8021004e35241d5499f894e10324ccccbf044a32f24cbc0ad1d5926561dd84569323038c0af81429313077c108498786e2352a0a4c553029104960c980e50249261602a819b1ce925f6064806092f317743c0497782620cc24b9c6ad0d561abc504496b8c2a11324b4c4dd0cb92596020806292c30f3c4afc59d0b6117961e685e50b6125762d083c08bf317e43ca495985ca0414185495787b60fa4014495399b633ac2f78cf48f8716742d987c30f2d24ee0388075127307d4141480986f23642402c5471ac90c566888c99062a33da400c809100215ac40248098ace15b44044937803e0842283c507125b17ec277492b8bf6141a494cc6f18ca057461d48fd91fa1cea48fc5c10e710bd616d82f4923b18442b88e74923731a40ae8c369233301411c8cde922f16742d943a9814e029403b86830752004248ac59d049a17ca489c5451b1524466358bd7045a31ca484c24d089633fc648831719b9241e17a89058c0a1dca3a8c071003a00540398751027123fe0f487d691fb17ec278438b805a016c754838a91f71fdc35a880691f3057c62648ef854a076c10948ed853e36c2475c1e103c61972474c65d03c6361a473c0db099d238e07287ea91bf01bc248860891bb08fc1118cf291b7033413a808e91b3035c46bc1a30161235606b81a5016108ee25384108447088c60c822919c9088e11e822304763042469c59d0b69233e3f980b100e6361a429c4a7089920be28b83c5089a172c206482b805a119404048038aa611423fec04d02291fee2e782188feb0a841cf46c180761b023f9c075054e02c23f8c4ed0a751bae20f84ed0dd6016a3f7c0f306ba368a375c6eb01fd1fb60798da28fd701544e547e780a200a23f2c5a70cb9099e14481cf04ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1458748758cfe21d41a34b8f90c62db635988b690eb2d9404a887506e20b845418b870cc21a143ac8b7890eb009c43a43bd877a1ad4353886e96d3120c5acc3470cfd2cde1e0805103f52c86337850789ae141a1dec3bd06722c3e33f866109060d1a4f6c68516d10ef635a86ad16a22d9458783bd13d92c3e58286b50d5a2d444818b3d161a2eb433c89de960b2d945a883bc95a314a442f4ab1815a13321dec37105c22e6c0a68b870d0a19e41de4a998b422ac233cc37105c22e1c5418b8f0cf20f0422d814d1d6114de271865c8a57112c1e58ba515921e0429b852b0bba2cdc2d086610cba138c1f981f307612a0e08381f906150ef633086cf02da0ef4185865d0b4607ca4f5c77f0eda2942322c44b14de156432283c693a3255c1e049778b422d941b88a8313d625dc0a689d092ef16845418b651b1614542a545d38d0a0dc4367856116ca174c54c809512ee0e4431580a309860b343214a99877a2a0c2d1899e89070dc417383950f762d1c5848d9112ee120c28f8b048d7f2c8435f845a93d72e34173864b04ba0ec400c802710ea02541f949d192ba27441ed84e693a3100c1de45d385ce18ec31e80db059a0e4414e83628943128422b4339867224fa1e3c56515a10ce619c8b3d0d5a1abc4fc433996a20ce41e38aff15aa274435a8b6506e22b34586890312e21fdc26c867908960b6c09b8a6f0f02174c4f583c9161e2b224f5c95d153219c450b49d195fe2b544c682db1262201c5b28371141619e409b89d1174d19e65cd8b2105da0bbc4ab43c793d619e433b86ad15fe240c56a8b510d5e1aac4f283c708960d2468f49eb95fe240c56a8b5113d6136435786ad06e225b45ac89e505b619ac2258a9907922eba595c61b098618ea56ac3710cc22e7a4f5c6af0d5a2d944f54a9996420f0409b85991b1229ba19cc93f16a22b5419c86ad167a1ab45b2866d10fa136435a86ad118e112c5d589de8cdb1ab4586433995aa2d445d08b65067226345208a35171629ec54a82db079619b454c887d14a127463bf81e713a12a66520844b0ede1dac2e9877d08d615546a18565153225ac5958a908cdb29042258a9d0cda2db44ae8a1d00a20ef45b381fa96db2a445b68b368d7f014435f43398d5e27e435789e512da0b6c19c8b910d5e240c2258baf0796276a5d7c37114a22b243b981370c0a2e3417981e508b52b565b28acd16ca2b525d6c4d9089614cc5d5c3cb095e13bc23585d30edd2ea626c8556974f29045c58a7b14de2a525d2c4d914dd2e8e00c802707e52e861b8866115fe2e7e5a687bb168e052c3558b9d872a0b9c3428b091b22186c241857d0a3e19725cdcb8d0c96116a5ccc6610b4219725caca43079628da5c9c535172314dc43c4b8f8b4a168c5bc4b8d8cb2169412e4b8b94f6136452e4b8989e6297243ec8b910fa14cc44c4a5396b2282a516c07316fd21d601184e716cd14c65b983628a5714ac5168875113114ae2988b890a5514c65298a5d0a6228925c4c52d0a6e28aa5c3c073003e09725b8c341066b0cd45b8452b946a14ac5384b8589be2e0e27081f296c7112c5b14b81853a03341684b7f86ca0d9c03a8b7296fb01cc03a836690eb14bc29c887496f7027405281c90ea12de61b88b730052053412e4b7786e22d340a68371169a1eec0a5813096eb028c2be4b7385da0bbc014484d80e601c40c2433f815e028c1684335867e0cd44264b71866e25c2450c8a1089622025b7c55f15892b2e56584849417263419a8a0a96a706ac5a94b6d8b3e2b623ddc2e7072a1eec1984b6b8afa12a46c84af58d0a0b9c57a839516d30d8c241865c96cf198434282ed0b4a19725b2c55f06e21984342868c96c712bc69b4b6189f2362a590c3c116420eca5adc4dd0a8a0e325acc339067e25b25abc5d116ab129c2054b53815606c46844b518cc2261a5a7cd8103f525de173837106c60d9422f814b029a25da5a6c2e7072a0d925a5c247168f0b9c1ca8362968b011c0454b43923e1f5a301c6a90c0628125a0c29f0c792c5658a8a0a967f29ec3538a88967b29ec35a89fe9677009400d810e967315b42b48a708f77117c1b1425d9b0e0d94153825c8cf71eec33d4b27964e234a59bca9d0c062a4259ac0510e4301341c442438e42090a599c2e706d5273e16d89ce92bf1e544af492d879e25843cac92d0f292cc626b8a6894272a3435a8a1296331abc29689f294071ab43578a0288db174c2ee8a45163211b24c3c685130d292609b82471b0d0f1e1e38a4913652cbe35786ad12451ea612387a8920f241c27a4b2d8e72170447f4b2b8b3e2caa545ca110d6a2a2a595c6710a091ede1d9845b07da1eda594c2db05e52c9e48f82f8964b3af43214b239d9e190a590c6590c952c7e173832c963b2bfc58dc54b1b152c564c68b1512612c6613587a8962f0b6c19a82f2962b0b6c19a81ed05e517e62fc895e96270ccc33f43c7804e006c1e34a49815e028c52446038b3e180c2f84a9381b60b324d4c9a904b929261668a92878f0f1c1dd8a489623012404648f787820802478c8f70d5a1abc4784ae7923e0bda568c5f10bee1132541c2e715cd240e54186ad15a123de48186b511ed2c3e2c9846a961b27a435a8a409527125c5494b0b83d61f5a584c3950891292e1e88a4a8fcb1a1417387e494cb136426b8a6495df) (ReplayFast.packedGroup 6 0xcd42ac846b0abe198c09f83710b3a0f1c3578aff124627e44c381ed1722112c1ae84dd0b1223a4529813686bb1abc4fc835d13e6136c23643c78b3a0cd42ac846b0abe198c09f8371126207b453d8aff130e2904225848309ba16244748a0b026f04dc1e3448394f61674538835d09b6120a2d9c65d0b53169c2d44559827e240c19a85f3027e156449f86770a4e16742af86630d5e11ac1b8810b0616111c0f284d50b661e343be83710c9604dc09f89f9130e29bc5c845598b3a0cd42f9813f127e11ac09f837102160c2c325814b0616079418483330cc61abc2ac896d0cd6179c33d85b28c670f741c445f388d604fc4a58aff027e0dc419a810b0612198c2f9834c88d71ab423545b58b1a1c622c4c68512d213742af866306e22e1c5a387bb0be62bd40f1851902120e341df8b7888d70cd432284dd0cc604fc1b8846b11d2052c2accaff0d5616245a3446b866a191426e846b0abe198c09f855906e224fc5b8890315fe1ad42ce8987124e23a458681ed026e112c1e3c5b50efe1e8c1e345b58c661cdc17c82f301f2191c2da83888c8b04fc322835d95fe0d743554645827e15642358645120519260f684d28c8b17d419a8663027e167435a898713ee25c458682db067117d609f893e8ab30cd4356813f120604fc1b8810b0616192c0a5813703ca19942ce8aff0d561ad459e898713d2112c2fa85b30f1a1df42df83c7878e15622fac5d90bd2285c4ef896b080624822f9c55f06e21eec5bb84dd0f72146457a4335827e2bfc19a816d14060cd41e8c16d027e284a19ac33507a214ae357886288db25b4529866b139d0fc674a84b687a30cd409f8a5d14f62e2c1e8813f152a1674403837107e2252c3558d91089217dc30e85651a1204dc2ab877f0f021cdc2ee8b15169617ca1f8c665154604dc6c889870bee1d245c843d1866a04fc54a859d1716201c1ca898d07a2252c58a82db0e6a141433886ab0b6e2a421e8c335027e2a542ce8a5d14f624c41b88665130e2e4422583d107e204dc2ad877f0f0218cc23643f185c22e2c54a8d870c96091c18585f501f21e8c3b68b88866b1ab419a83f10d6a11ac26c813f02da0dc43fb8a1b0d56364422484ad0c3a17dc2b28d09026e155c29587810c9e17741b1824713c911ae09f8b3c866b04fc269813f07e211ac35886b5072a250c50d8971143e07b416d8645122e0cd43cb46458fee16dc2ec8a168b6f18544b5863d0e1e18ea235c6ad08d5164e30386d48b132e743dd452b8b3a27fc4c38d9113d217dc3a444d38d6a249a235c2e10cca04fc1b889030d6a2cf44c384d913d21dbc22583d10b12164c2358554890726345508b14866b181419a82f287e304fc566435d86e20e545a68b091b22052c30d857c8673112c1ae413f82da04fc458813f02da1ad4432413f82da0ce449984d30b6e14ac464813f143202540f583f10abe120a1f8c977119228841f885d507a2112c0fe8cd48b6f197c1b886850eb6134c499833906e214ac4648a2112ee04fc26c844b0b6e0b9c33c45b78b3a286409f85b70d5227cc4b6856d0c9116de35b8a0c8a57134c32f8b6889a70ce432286a9117616dc269893306720dc445a82e1012a229c447888310f2112c2f489610faa14ac3c645b786e216dc342865f0eb516de19c88b506e20ce417089331062223c57e85b70ede220a2dbca63147a135c1e885b68cf32bf43b746458672218a2dbc1e909de2bcc46943398cbe0dc4342875b0671120e3408333141d11ae3d5846a86bb19cc26d8a4286731ad4353886f0d6a21a432f84830672253449986b506ba1a8c430885b175a21621aec94d12660ce42db837116f621d435a885b14220d7452445b78d6a218219cc94d12661ad40b6837105c216dc43486b5012a27ac43084d90ede0ce42f489d68b6f197c2db81370c8a279c4fa89fb0a5219e2322cafd0c8a1dbc42d464593c627c432283d109ae1e5452243398d6a1afc19c89d6929b1ad442e49338d0a0dc451b487595922d4c2244749889621d2324c6490e911ade53e89330b3a263c539894d03da0b6c26d86730d6e2c5a564cb6b08912a8633982db0d6d292632f83710b6e0b845b4464985b619cc3244a439b12351251bc5610d9d28d61a2867e94232b443b74a0f8a8a2d6c3dc83c901f22c9a2dac3c90b6915a62b4856b113927be2ce85f291d31a14474825c93d714cc42c49e58be616742cf8a0e8b93082c2e449799b22257e2548448925b00640118114924312942be48758ab620164bc85f08f53009c273452b949214aa3b7c44b07a22944564876f026e17743d48d868d7f14cc49646a3868e201233cca1113ea0f444f58ea48c8b07a449045b78d0a09746c380230b6d174e3ac84128b6f009c27388ea8a571df42df8644877b0f445288af30b6d0ce61e8895e82db0dc43428b6516a20ef40b685d306722a841708b8715062e6c09b814d0cf21afc4f788750d4629042958a3490eb290c2958a368d7f29f43518b3e87470e8c292460387920f022e9c16d077a2d445b288c9144204fc26c89770896174c35f813714de1e042ee860315fa2b22301c3c9172a257430146bf960a0dc45c686be8ba7174c43a497793ca1aa452145d382da1a945a889770ba50fa61f481fa82db0dc4587833905c21a145628b9b02da2b541a6830897232c3435789e4961f)) (q (ReplayFast.packedGroup 6 0xdb43e04b23804e00941784b17819a023258ac0e10336047a587c6af10bd2c367208a38960b11e43c84afd83321e524f2c0c113c92a462bb874292e31ad454845598d6a25c2296c5590a5a22ea2e4c6710b912bd631d8aa50c792bce5118aad0c7927b61b08abb13d92b9e043828495c706c42be4ad58cc60ddc3ad4ad38a2e0b0a568c0eb005120262fb8808959b1f442db8b8e9533364454c844c92c32584014498f8952263a558c579089122be0d588ae939719840ba42318462272c60142318462089410f8cce8463332c1188ce4837f163c0df4aaf80a602fc1448146954b11343878d9095431a2c1404955807e25521ddc76f07760042541c04f0719298e5418a6302be328a54ac55f07112a3626e8aae950705845314a8182c2056c620495f85560842311c62312be189a154c2a904c529f624c8410832f088c0cb4a7b8aba0eba534ca69187129c6376801b00c129be61e8c6702ba31c2534cc6302ba31aa531cc4b02b6310a4a7c1e703d2253a49bc937016129761128c52806300c402d4a5983be084a072c0e5023d295e475825a94a70a347024a49831e3212522c42b1501290e016805a9483005c01283f491ef15d436e477781aa1dda374c04311ed0a9606286e883b7076c1528210947b36cc0218a3781420172403c0ef100d28be0208114945b08e45ed481990be06e440c482990de22ec0dc882889430eec2504613892a184a511c2ad042d287e24584b8841f083c0fd4a1b86da0c2a4a1c5531951050e01780e302b602f40a1894300b528660cd85110f291be60d886f8942310ac37b4a0f81c6062c0a14729883e119c3944a0d8b16064456146eb805e1baa505c4ed07a527fe21e80d50cf51f5e17a85bd920a16f202fc0bd00be00bc552431387ce0f02188c3130622323a282c2dd0a091e3e3c787a10fae27bc0f2824704f927ee331865d09f60c2a4fcc3e712b927de2e7867693e30dd454146ff8d062b12136c1b10dfd02e605c826c8f1302dc3c447bb86da1eea4f5c0e7157d27a62ea801093cf06343ca49e5883600cc02d48e380d6238a4f1c0431b31277e22682af0891275e02080608c4318846c845b78b6e12b24eac0fb1cd5273e1b9868c9337013c1f947af8c361eba4c7c2a311a9261e591863a92ef04ac3a4852492d304ac19649618d022b7a235c07300e20274052846a8e2f0dc40398075014a029c38b8a2c92ab0324047494d8b460f841e047818f020eca4a5c09d0c91250e6ee86cc908f0dfc4234933835602c2322c3ef0c89249e2708da292472b1c2e886198c32098a474c3770ac22b1239bc19f1b451aee02781148ad72ce42b58a7a89071cdc51143438b4a116a1a0c029029a2dfa137c283050a0b2413141f989060d0c1a0410183f20402126c24d04dd05fe10386bb02fd234e1f084df0711232603980751b0d22be0d88364914b126c2c14875813a029c1664355849a0d52439c09f1561215e10d8648900f069c09847f780a236a41f9472384361c8a35dcdd10d7609a410246ef80721bba3eac65903ae2cda3ddc2e106111eae0d48da28f33008c3cc47a380a20f023bfc183030e01cc3bf80e915c6013c00883bb00511e5e32c845a8f2b038408f478187e6168c22d46a3819a1a8a129c5ef04a51dfe01380231b4637ac056876f936600423b6c32d065206b4098410186ea04023a2c2ab04250d061a08838871f0abc315414181c605043a2838e8e931294206473793aa0dec4cd41f38ea6267c3204137826e2cc452c410183e61aac08045f58d02197211ec23d0be9040608083088e430dfc4aa4339805e016a0cbc19706711afe0f38e628d6f116c32c85a30b4a0c2c08080288d570b8c17280288c8b0dd41f086448d030ba434046a3843618fa34dc04b0d35086e05080a30c55065e10d81968d030bac014467b89361332324c6490c8519e66838c1d044a33e233bc2ad0425192e439853510f11926266849d0c79191e6808d2506a632ca322c10b0be517d64d3838512e115ae2b58a688be7256418582e30051086e118821b1811179e21b8d8a872f0e5c43645e5983634141128cf28b1306bc198456986f6215a2acc569114e15b444f452d915e159c452419799c2065c60a448390860cf4436423d87060dfc4b142238446090411e822b180d03ae07580ed0cb911b61758328878f0f1c670822d182911ae0e4813887a3082c54843c7844e08fc604439790ba14b442f42f3945e0bca1aec6350d910d2e1dc840e86732fec662822519990cd615083a685db0dc41cc814b06c905b61cb813f8c3a364209bc4d909b6295a07cc0f902da04dc09f8a03151904de35683d101f304fc4818339026e0b6432d83350abe0bb42938447071a03e41e483c708d620c2176c2ed0d5e0f1c19a859d067204dc17382e10c9e0b6409f8a53124627e44c381ed17220bcc1ae844b0e7217542e0834b0bca34742a18ad285db0ce409f8a7b026e0b844a5893103da0cd42af82e705da193c32d816d14162c5439c89870b8229042ea834b11a6112c66883c90e42080a19cc339027e240a235c1ed15ce234a19cc6ad066a0ce409b82e70c9e0b6432d813f078e2dc4324855f05e61ce42e088d307920e342a186b513be261c1e68b0c8673167409b82e70c9e0b6409f86b513ee25c44c38b0d06722cf21e3c13705c217d209bc13f1206) (ReplayFast.packedGroup 6 0x14ac04188b90d6a1642041c5910d6a0ddc1b78591177e0994453891310aa2074447813b0a1e136407d833d02c627540db87350e761df439f85e10bf6156c2ab835702ca13cc24884670072020c2b987830da916462c888628bfb362c29388990cfd1646430852b10da2f0c5df837706de20ec40880fb1b261dac3b9877d0bfa214409d8d9b0b222ea241dc5271b1614ac4364839907620e25e1c91310b92f0635a888e977f0dcc41c837310771ad441d4bbd90c21ad44534b798772214c20649ad8e4226b213fc6b704fd271e4e383c09597006c565470b825603da0b1c13b13aa1c2c0b149c78f6a07dc1d948f58bd623d24dac0a70d0237345bc4899866626d46c948439132209c07d8842810702dc04149a193421aa435a89c6977731cc5eb823f18d9241643786a710c50a5e16e888c85270a5c1498cda8c07180c45a437f916e21ac0dc882485ef241417b435786fe0d5a5dcc64f0caa196c5c948538aee214a5dbc6590caa196c4758ac705521742557c0f302a92a262b58a8891db2df468448dd831623b20a1c18b02851dfe0368aae8c9b1a143bf4225844a237206cc43101b108de32682368ee3036c3b84b8184ea2e025d5c04304a11f6606d8baa8c671574319417f8fb205fa521c0b51485283e0ad8a0e8f7b150c3de471780421c5a4dbc171136d275e21e89d6953b059c54e4b05834e372a35bc0cf16090dc61ba86b682ef03840bb434186e20d020a0c19502811dfe344877e91bb0acc46e4717802a1c5a06cc49901b12cde065879094b710ac3724a098196296a48ec04d1b3123b605b8b3681cb064c072419d833a1a5c48e42378cb2194411b42ab8556085a3abc3b90ead180e504886889df135432b860309dd0d0e10988ed06851af635e843e976b166c2e44bb387d625720b1c0fb02c51dc624e877084ff0a1413f836f05512c9e1f283c0871b15741c6417382e6071a525c04f164d23de15582188a5300e41e988f7010108a62948a4a843b08a410e49d1831a06f2174c65905d60ba44e842f385ba0bca5d8c3e507652ebe3ac840a975b0064011811097470aac38d49e18046009c5d187b707ed224e18287fc907b208444980fb10791a863508448870b0dec1c289e095ef283472a8b9490070a946e286c08dd7038c37545f98922200a076c0ed15ed11be04c838f06c50f361e685d70bf211ba2f9c37303ea17ca58cc0e902a12a76074819f02a126de06589b1808e023211bc759081d08d633286ab0ede1972115c56b153908a611b822b0469087611b82350452087460149ab8af606c425643a993560ea44db8b190b1e26c258cccc9045a30021d4c3a904720884607858f181926ae4d58cb719b2163c66b49ab93562c6410f8cbd0b1e33f258ccbf30b1e30d24d5c9ab19f522360f587c28f7f0dcc3df45358a6a22e444c8529114514d629a8b19111d14d629a888c939f19944e74a7b87c629ea3d6c3750f59235e30780fe8eb7369c03d86428ad30dc434286630eb5120e15788d68707120c2b48383070a2142399c0410e652eae151863905a51cbe062872e974f17542404a1b85c2286a2b7c2a30add2e96021806291bf064446f4b9b81b62e6a3d3c44d0f4d0d4607980f5171505261a881489743148c5c6436b934a117c1b5495b8322256a5cfc48f053638c25cec4610bb52e6e1518d94972b02f402d4253852a094a5c9c8eb04c52e460d58448971b129c209409181ae0242092c7590819015e02b8de702491b0e31a86c292b712344ad4b8b8b9a19725c4c18f051a18225c3c06d052638c25bfc7591aa11f9e1df87e694c706bc0984a13818e18dc25e487d885e36b2325c5710ecd14e643e864b172614e44474a03809a0442498c8b90d6a21b2295c6ad0a5524a65018a1289a7134c498484f94c624a2423c5150cb915a6241856910dd120e423884e847b08f4241489b812a0d3a1b4c36f06d12116422889a96f31a04195412d825a149226dc4db0aa92b962538ae496ef198433281d304012b964fb85cf004e104a1c5c0b5071517be2318a1f0bde1d844dd820c943f118c50f480580e220141414a5d8182109425e860100b526fe74a84b8848311843724237846e334c679821f183508de11b822d04422fea11bccc50472302211ac235199609045fa4235846a08dc608431186660c4418a436986d206a41b145e58bca26fc5e88227179d26fe116823f189d179662a8a5d17a5088e11183c70bc9211e4238848933326644df8bf2908b2b944224b718eee08c2537c0cf08f619ea4e2c3a9136f32d41168bec875308e41108bee849b26dc1268bdf044a31f2126c3a9044e2f6a118c23114de09344e24b6b84260cc24ebc0d513ad289e2d78a268e430e0c3904a6f846208cc11c8221180d21360698dac9003042c1ba855f10991ffe40087fe91f323e4537471380e201d43894805802a007c1004555889620142aa43a9845a08fc63c42cd868a0ea4053809d059a0dcc36747cd8f9a1ad43e84b69886218ea48dc91b18c12d966238c9f02be31a25adc0a9014a15142be424d845a08fc11c8cc2827b1afc09e824c96a70b9c464475186ee1d425a8c07500e60b9c1b44b4b82be312259fc07100ea2ce259ec0a5074d2ce61b78280938b27145fa4b3782ba06f2598c0a9014a160a593c50307ed0d4e5fe8be306a62fda3e0c07500e6))) (q (q (ReplayFast.packedGroup 6 0xe4c4b040c7818e20924f6cb790695193e3278bb68033007c00c41bf818a06fa3dbc9db0f6d191632289e190022952223c801088d1eae0d487aa8c9b1a1c32649db8b46276a308c35b0c2118ce26f863286bf0d7c4f645ef891617ba394c68515c1156e147855a868700e43944177805e05da14fc29f0685006600c89e08e5f030c5c4453183221cba0dfc191037d041e5be8530820304040834645900219124cdc65d077e13f44cd4a5582161c745c28a9485af09ec16b49818d062b52483c3e707651aae0d781ad08910da63d9827106d119a621685248ccf29a45408b4b194112561cc8ab0861b199c334410786ea0c1c18681070d550e5e0638396833b12540ce48f585421902469c2e311e919ae200857c8cd319a433589808dff03ec48346e98dfe2bfa223c55f0216234c3748b83088d28ce522863a84ff09fc3214a058cc216e45194973971a1cc422646af81d60442356c5a107722d5a2efc9730f9a2c042db86af0d5a177c502439b89ca25da09fc39b027d13261f084c894930fac1e042d18156027c16844c98b420fbc26445f38b6617ca13fc3fb04fe0eca51ec17f002119de1098677168128de5c6863a904320840dc88b2946713e432e46f383521bca500c3ef0f691f5632c87d493ef1f344fb49fd974a3a241d949f780521ed44edc3df07811f563ea845a93ab131c32146c38b461b0a263c4c7098202c22aac59f0aa9095e24d863a82ff095c0bf44c98cc635242fa44c38986132405849c7873602c21c8c391072602c24d6c96b15fd16ce08685b293570ee45aa499d84fa26ac14049759506111a4b3c499175d16ce082802885ef135c07d82f709e1138e27185b28e4303a4088438586ee02242b0818286f70dec4b3837b070a26721bdc9ad06f61c844ba49c5850236044d5c0490401258617381af03560dac198495795d60cc2490c9ab12411e366c5896b16b616da311c6231b2116fe3c685bf13dd246e52087e68aef15dc058419f833e246c232846318ad246e68b846918b1067e62d8d1b08ce34620c2c19f0309243613e828311f3033416a48f5975a0c2a472c7b30c85232e2b186ce91331e6c2e4486185c20db41cc88af0891216624684b6908316dc30a88750c7920a642c86b510f104ee596813a854f098c15482a71b211ea63d4881193ba1ad451947a98d621ea23e1c24905011ea635989da8e6f008c3d441c39a6a34a42a98cac833f1cdc0c34167833e059c0e143dd87ba0e323d5c35f1bdd1c7608587ad0cb62a52374c10b0f5a196c2234675938a32dc5f9821f197917964cc81610bc9194e1bb827c8c973794072430982160dd454a865b0611191e32e836114ad18461538bb88bc3157c1d745578cc21a145b38ae083a716940e9845a8a9b0e7455844e182da364431d863d089a0e6438e43218642246a1fec07315ad0c865b2816102b630fa0cac09d00c1046e0218a01143a0fd2021ca1d07ed002e5d28195085e074c021805d014236c400583050dd1002e190811b00150e5e412864b091e0a3c31a861086cb19fc2a6419583a6010c0ca881086a30dbc1b141958f86074c21786e906020bf45a4804316ee06543428b7d06a20d920caca3d00860c8408d87c31692074c21786e900ba028c04f809d028a0d1403d83970aae38ac02a841516ee27dc20184350b9a0ff4323876f005217d40ca813910821384227853511f217842b5890c8c8f100403987aa872f1abc2ab87c303a610bc374830105fa2d247158043158e28f403d805d028a027404f80a31052061c41d839707fa1dba1cbc1d316ee12ac5638b8b0cea194c32b83870a6e15341cb864711f227dc32088f4907735241c44829885e2a844ae8baa8aaf010c03d805d01aa100c2ab85cf0c81155e021805d01aa028c04e87c303a610bc3748a3d068a051403d8b491c562ddc21a89f70b9a0ff43d582350272352429a8d3b1982155c1bf45378a6e25822f0cd23196235046878d3118be01ac14d85e08f8710bc0e980430dd220ec16f8211014e0ff435545918e8a19dc6c843d789da00ec1eb432582b22b02190c591147a0c94190804300ba02846d8842f1076100c3e14591947a010c02e80a11b6210bc0e98591146a1ba602186e88b23010c02e80a11b6210bc0e985910dd308042d086e88b23002c5a4804300ba02846d880a3013a2ddc0e985910f570ff43b7835187fa0d440144591808601740508db10b9e010c02e809d014236c40058305028a38ac09c8b4901aa028c04f807b03a610d432085cd07fa100c11a8d490afa113c2c883970f5614b41628c928b23322464e8c9b192e1a5c414400b808601740508db10b9e28f4021805d014236c404e807b085e2ddc0e985cd07fa1a04195800b0b2220ee4ae883a908336442c2483b83a6094410083730611209624786350979204651b82128f87039c73f813086430c8451e44d995d202bc26c447d88fa1e423d5ca5511951e0e2818112832b06540c9818d033232920cac7830316065464347839492320a323c8f90c8e23923bec07515691dae28880e48d73198c35c46c38e9235ca2f0c4690ab516460208ad08ae7209407d88408ab7123c36145579a7a18c468544f38f5604e226cc0db09a1128e4e383fb12ad0d5e32c85d085e717645a141b783d6178c1794165894626520b1c5d90f8504ee19e89fc8107) (ReplayFast.packedGroup 6 0xb960708a3e859b19e4166823f045a338a166cc17044e302a0c3c3bf1239060e0c3818301d228ba14ec68b05060a1414e8a86857f1ad443542298d6a2174432884910b6217c434822909ae20ba128c9d71ac6190a126c99f0ea618ea0ffc4dd07c20fbc2ab41ef8916118c34941338e6e3602088c111026620b20d1c1a3034a1122080c0ab020104ce16282bb106d044615f82bb10d504363ac8972821729cc35489f28213206444f4101813e0b52046c6a910c5006600c86850d060e84161801080330d34190808d021204042d0810d0032362a084c10b011a11ac190895b0222286c084411188d60bf4099805103de07fc12881d9022104ce54a8657021904261ba87ad0e3a256417183b90052012c084408d86420234180810d0b42169c4ad813300a212d2099c10b06420234086895b038e169c32b82fd174a19945338459175e259c5aa85cd015e028c252863b05aa2c442268133049a14b440a8b8f10362d8c4114133838e204a086c2fd0cca04446d980af175d0236535895b069a255c08583210cca0e2432d865905f602341dc879316ae02bc4c4408d85ca04cc171865b1436299c0468317059a0b3c11885cf02190b36181861105990c5e26583a10af61a1a046caaf0cb6299c16186590f1a248c04683170932133405080db042208c218bc1c7164a190c1088eb3062d0236046889700361b944b443898cca0c2c1b9838909f22ebc5c58dc304610e26185868b143619941c48657078604441618baf12ce2d5405780ad094a11fc31d810d074a1a1a00cc3b30d5a006410880af0f250c0e3108d9108920aa443d42cd94aa09f40668886821b36445d1844c82170434085895a8223199432e83c316ad04364b28305069a043400f8015003a029c08882111b1614041668230821b0c0c18282ff0642255c2a58959021a16a24b4cb550c75242e057890a88830e84008844106f9246e31c8aa4864308ec19041ef85fa19940f78d4d12351a9674780ab1abd0c863ef86a4862f0e84190831690270934409495b8a96255e6c5834c91df0a846c842ab8556288c6c847ff85d631722c2c3eb076500f605480a50d06161403b8073052200f43ff4745946a219a385cddb11560a02313c62708990d8e477874506c514de34080290a6e2af438547b787f600a40fb87b68e170bac385492b92ba28743568051041d08de11b834b0781040e5008102922f0f0422d80510a6d2426109873714b10f7e1ef83ed0d0123de589886691d72c4c0fc48cd83d62502183c2df060d230e3588572916f0bac4b442ad855a21ac35a88b68e171394385462b815602b431548a5804e2be2400c5d917691ee60f088008dd30cdc374439b804a0e6a093c2eb024d0f7626f83dc86bf175400886831b410d661ac835e8c8f3914323419d853606722f7c0c512b5157e1db85ee86bb0a3c1ae43a3825613941d145058b7e1df20c2c4d70a09040e32b8103152904262af80170212061231fc583114a12a431f410f89ba1ee44ba8b3b12ee043a236c46d14c60cba04cc49d013122a6345828491330c7c008489588de1ecc320488992ae2692443c2a105a921ee2df82d504f921c6341875c83bf1cdc0ef46738bbe19cc461462381560e7431144478c2a111a335c39d138d049e1ce8127066119160a2807b050116fe04f8b7485af16fc48b404980920b5a223c44d080636440d8866a82031914080844713c20bf450247d38a561f4a437c68311d60a9a2f9c1f50be51e3e0d8839f054218f22cec5d90b3a1e3c44c46738bb2209a338c671130619bc4c946718ce219cc53a486d81b61332433c52b126120be339859d125516a62d489fa8c4f277c31342ad8d661ac44314219843223dc156482792e2285a292c82f02f60a120d4c1a9172103b601480ed01ce1492259c4af096516ce1f085b290432b8c22643a786c60e9c1b181a91b0d1ea63d48826847708ec53e863a8a6b359429a480f815e2982406c28302f6273a405c86f0f7f1ad445d47a9917206e44364687870614b43d484af1a4115ae4108866845715ac1158a890ace29da243c68700220eec243466d8cda220a3cbc18b031a05f446681808ccf1efc0fa879686430c844e945e58aa630aa1e6c3cd0cce10a420e8423184109362f2824c89c72b7c2718028879b199c1e6841f082e30c21e6cc27084a34ba03ec07d0799199e40586670832106c6194667985a108469d44b58d720fd2259c87b10e212cc43c43218642087c33344af895e22dc2588882895f12bc25a8888901734cc695842718450fde02783f6862f208c406880f10162054484881a862b02dc702426b998a31441358cda86230c4418a8c95062e33c21dec895117e22a41de8886890f121c4de4ab1804a006c0884aa1809e1c82541c0bd03812a061f584ca8fbf1f7c11d844c94d301340e5432d8e8a0cb2046c897011a09ba156c2ad1b210c261bb830894af01d40388282900b01d440247138e261ecc57380b090030aa43088d908dd307ac59443098ac21ba2080c30910020f840804a5585062bec14249f195362172081c10902061ed244bc0a105962ee413e45738ae6225a4e0c6831381258650d8bb9061520be34189ce8aef15e42bb437188b619644f883708be724ec4a683fb07660fbc2f9481f903e2c0c4324343816a0d0a412c853105d1b0e2d086c28727)) (q (ReplayFast.packedGroup 6 0x2cc01b8cdb005209dc0cb403780a606442c7848d00da0a243bf85ef0a160b140e04029800231440648c0900a60334670800319e2034465d819101b633b42c7848d0052196432d80b301422d740f0825b0c8e0d6c6548ce700d60eb45294001800633c40688cbb01b633b42c7848d0a2a02cc03480d7096e1d843af87651c82142c08b81bf0102000401b802d0a623314604807b19c20ad40424117822e31ec0688cbb013e16a206bc0db19da11a406b8ce8822f036c676800319e2034465d858f091a1454059803502c2045c67480d707e2020206bc0db19da028c2308465132a33aa068c0d101ae088a08bc46907e21bba069c51b19dd000e00185be8197050c65440038052036c676850f000633a40658c0913ca1b2c368822f0a16145c2918cef191a08fc0728ce719522bf40cc80f318f6034c54e8cba81a716541928ac28197000c674850f0052145406d8ced0166027c06980c901a233846288cbb00d211a428b852319de32342ca8055031a19342ad8c7b19ea010406586d90db62e5c30b850b01ca14ec4e88ca909d205643bd81168197036c6768b5d0dde1de40ac815d04ca09a46548cdb06b20462001c50f0006025c559852319e633bc64680cb065e048c67383b90052145406d8ced013a034c0688045085e338465d8b730e920eb431b837b095a2772091c0a3014202740918cbb11aa088a091cc0901b633b42ca81230d961b44117850b08a6039456180df064a32a2091cc090a2a290c11240cb81b633b42918c8d156633bc679850f0a2a0c546048123047e32ec37e85950b76177c29f40038006145c67740038006032c18ac0290a2a036c676809d01a603440228ce1197616541dc842f16e61a043a48db50b861a3c34c839719e9032e001802918120c540658c8c862b036c676812319761654059818d047e1bf45cb858d0e2a097c4dc423f8a1e00a407289af1951048e28780290a2a028c04f80a10f3e314452186cb045e048c64680e50fde32a2091c02901970c8c078812e8007028c050809d000632ec06888d50c21000e67380cb1812000c21d8cee8007032c60480d319c20eb4146818f0006314406d8ced0b2a01a43e583148197063c0018c5100d2143c014851501b633b40598053005a145c6778595017e2e5436586d1045e182428582930702237456181231952056464683610f09000e28a80db19da02cc06480cd019630246708cbb075a063c28b8cef017e000c04840bf8b2a37dc5ca409180a6063c39780be8053024401482258aae3142014c09d014600a40508225197623546708091047d12fe2458cea844b0244604802d0052145406d8ced172a1b34720822519d212fc2308465094112fe059809f1472193c0404225812230240168515172a1b3472080db19da027c23486ef1472193a048c09f019203446288cbb012205640b0815d0b4e31ea048c0c918a2036c676851d19d211a41128cef01a232ec2ca80d319c2145405986ef0dba163404884be8a3b034c67080290a2a036c67680a316ba2d7c1dc842f0e92102c28e8cf30eba18dc3208810894312846754687812233b22abc0cd04450896014851704490e9624783a4844b16fc014c0db19da33c4014858f1976034406b8610812318dc679402999e2024401485d519d502e60ae8ca88053036c676848d0a2a1a1c3b187611c1226ec720802919c203340698c5114863022014c0db19da2d745af828d051e0a246738cf519b61a4c6288465017233140ea871b19d201441128c0901a200a42ab8cba8e3729fc377855302b21eac6544029814602741dc842f005210342e580ea8d270acc06482228d0f145406d8ced016612dc2328c51019a1a4c670409181b633b4678848d0a2a024462880c9019a032c6708693181232ec06d8ced0a2a02cc33cc0530ec61d7c70485310006016a048c0db19da33c42468515016601a40488c8d00aa066c33c40918146028404e86871976034404886108d27284c679468799e2064403480db19da123428a80b30f9e19e6304875f0cf212da28ac0db19da14546778423884633ca327c5a918f5145620a80db19da028c5ae8b5f19e6109c20c8c0919d2034c06480d107721e4c5598ce118a232ec206851b0a2a33c431b858f0322323402a8687051a0a3c1448ce719ea336c3ae835b0c9d1a1e06d8ced091a01a405986c90cf3118423285db19d5193e144864f19b519360b0872513cd18867448ce88c2308fc67045cf884233ca2e6c42919e516a60ac815d0b4f2c6465440db81b6338406a823f981208fc6794557947231ea25ac1d30ff506e644781b9102d121e226871b1b2102fe3af8711017e16540e082c51371090e12188fe8393068c0e4430998ee2f7c10f8c7c82ff00440bf8b4911ee093a0c4c79703110226330808906123534328864d07810c26044856106ee0c243678e7113b600444cb89b2879b15fc1e6447f91c203ec4bf4441816e2ada1f6c683108e04321e1c06d0e3d0e9631784b887131c545cb8e2501c90d361a6894f03d6243a1a6c94f12690c9e00d86850d061104341868512fa018405180d51b6a121a190c5a116ae0c9c6d94317868a0062181c67f10cd083e4ec86b5145504f615d813c83cf198434284c905ce1d52021c5a113b62ecc1e083ed16ae083c021413d83ce04f20cac015032907c60fb81f10051) (ReplayFast.packedGroup 6 0x10e433d844119e1059e15182af19c2339c0aec0c30d21054e2a98990822b190c158845a81cf118423283f30096314206dc7cd000212f4509862f19c215bc67a40d3800631ec0d781a50356323465d8ca902b62742068c4350e0902fe4f2860103dd02e620e8cf2806700cc5ca40919b5a3022020c47519d6122c20a842f181233cc06080310ebe1824143825b078d00e66d38c088063118423a84bf096d001e6768c09084a034a002cda719d1000e0b9841500060014674800700620564020846108e6314401c819700ef290c05a87268083176c0034031800e000c000803108e626c2018c001036631440188173004a01640018007092e088c02084c508ad01060748ca902e6105452186cd1c8202d40028ce90072000c00384970002133c230838b010209940ae82d1038a32ea018c05901b6280c10e4007800e00c467740078082314406d800700ee000c0208c510dc22d745af86e280ef011c0e5404199e6000406d80071c2200140b98c0919d233ac1db8415068602d4233815907aa16bc5348cc4800f00c467780070082013410e4031800610c40b94007800e143c29380db0a69001e0018173086632346758173082a036c6048007005a1b2c11780e50e4232a2016cc091486088c10e8e3d18a1001e0028ce9006605cc20a8159068631440b8816b197632a43258b94800b000c215817280070004676817919de001467880030b2a0b0465d4003800a33c40018ce919da05cc06d8b5d16be001c0188c8d005a122c675842f00ee01b41114031809e039c0e5815313d604543e882df060e147c0c3402d800a33c4003800319d200b428783b9094a1cc45668aa8805b001c0028cf1034a000c6748ced02e6000421784a518121f3406080b1050e238c0b38ca8800f000c6748173085e33b465d800519e2000c674804f02f233bc0b98415181200b400380b918a1001e062800100e22d144d8846108ea33ac037848b096e1d8c3b08e0913762e540188007198a083471e827712a63384386809119cd00b66048ced19760014678800319d205e46778173082a05640168c5102d632a40c582a50e2a2e5c05f8c8d01ca0e242878acd07721cc2016c0c5005a290c3668e41010220ac23084a0817f00146c28cf0800b05e46778ced02e610540008587091a02fc0ac8e11181203040028cbb141a1c5438c8e090b1a290c01884b718a2331423080490445001600080d1017e0564676817919de05cc20a819b0a220ad46048209045e08fc08f8cbb000a2bda15ac00319d210bc0b940bf99da05e4677800319d2013c0b980db017e32ec0e58c8d047e08242178c088413144420a820919e508fe117876b153a32a2104c0c1091a161c3af8775097a17ac29f40b981b61c8405c881c817f064467680c5091a05e46778587000633a40b98415000238446048053047e082425b862d08c21e446288069005a290c05f86cb0a620a1c15c82d519c108fe0c880c50ec61d9433c8e090a16290c0188a8318a20adc6628e3d19c108963c580e48007000c0bc83c902e6016421f417999da000411f81b3056a33a465d80c502e610544f286d30b1a05e4162822519e2163c42c42c58002118423489b118a1089606d851706c905e615a8ce902b21cac628817902f6089215ac42d02e5096e748821c847f33b40b9823f085a33a211fc23f1d2e302211fc1c702b205c411f41738cfe05ca11fc72b18a108965ae8b5f0d19078670481bf9e1a33ca0b9c17301b615420b9ccef01b6359429c41238a1e144420584a519e1045e2ca8587197633c42528d6e81b733cc08b8cef01b633b40008d65024616542c38cbb058233c2091c5df1171045e06d8ced09d2000428184fb19d205cc2a1811708c2048c0d9ce111811048e0918b5d16be030401989e50d9a1b4c284858d07a60f641da83b719d633cc03b83a50b5e33d46628769123905ce06d8ced0a0633a441481238002106c3998c08822f045c2a1854902332c3c451411781b633b428781170a9219b42818ce9000211a462889b7008e26c465d815902d632a408c805d181104660c580c513ca1b4428585970379045e2818ce901b633b427480010e660b0c6048ceb083600cc4f28463076e273436640db8002036c3728117023233ac0d9817319de33a406d8d65037e048c6288467110614bc445412381b6046467581170366048c0008047136226043e241bf914222720d9c41519d20edc2748a8d0dc2314401c846707a615d43698a43032f10cc60441738232036c2a48cf319d6177c44588c7089622b2091c57b0a5a33c208cc0db0bb5045e06d800114b5036e0008b5d16be036c08b83e3009e13f41f58a450d72020c36b80610439045e24c83dd16ba2d7c674838d0cae196c26e896716fe104c60485d10f9a359426e8119022e32ea08cc0011ae2120c67884490a5608aa06dc46109d22d7c28180db02e61ae206dcce913ae302465d85cf01b5045e20a846109d200cc5ca86cd0a120f4c1db8b0719d5036e05e84310066016c36586cd045e14241e983b5001e1264205850f0a36114c64640d789321342068c1b319190336000887c8193109c67940b3817626fc0404085957e3232036c48f091a33d44c78cf080d711a42944037886a00a60008064800730247088001800231440648c09019a33840018cf101a232ec06d8ced0a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x1754675806f000631ec0008ebf1cea182472086c70e2200d46288071007e00cc0ac815b011632a413281ab01620a8c67083ad03820b1c2ca862d08ba33b2019c18f0baa33ac0378ebf1c821824388803518a238c43a6815d054a33846768771087233cc0198ce8806b063c0018c7b02c2001c3c4815d04ca1f64670400d801e339c0c785d519d601bc0018c7b0536003467480fd18a200d405b800702e200e4097c053025d05c60018c7b01fa31440b080b7001a33a40078ce70536063c0408cef19e21754675806f082a05c460480531c6205dc37b8c8c82e31054006862081fb0034674808119de03f40b880cb181105c6000842519da11e452d40fd801e339c14d818f0baa33ac037800318f603f46048053005e02f4097cdc7172903f600680df99d20326217897c801b003c673829b031e020467785d519d601bc0018c7b079213b40188c09001a01540048c8d00fe3144065806708c2118c3c38ced0bc210cc3fc40678baa33ac1db800318f600ec1e9874f00ce03fc0ac815b15d632a203fc4670df500362ea8ceb00de0204677800f19ce063c14d80311812000c63d800d0196314405b846700932c3475f400d8baa33ac037808119de003c673818f053600c4604800318f613b41e48cf1001a031405b80c319da31446708cf308660ac45378cc507660ebc51340338baa33ac1db800318f613b401d83d707a616bc2308049198900362ea8ceb00de063c14d803118120edc0018c7b09da00ec7188ebf0f4a183c3a68e3b0e220f4c230846718a200fc3c3895502b209940ae86c119c2003446d825319b500c6029841f017a371c019400f810233bc67885d519d6000c63d8001036200c424d87f319b6003c674803b09da0edc03f8c0900a6107c05e80330d9a382428483d308ce3144038870d19ea0f0c0c5818d1952323458280ef072204ba03fc00318f60204677800f19d213b467885d519d6000403f8cf504da1c34628807308ce1bec063c0e3195101fe0018c7b001e33a401d8cf103620004018849b0fe6336c04081b50baa33ac14a807f0e1e01cc0388ca90272213c62887c708ce1a5203fcce10bee33bc6748cf3083a18c4219863d1021003e0188039010233bc2e680bd000631ec0178cf103620004018849b0fe62e543668e41018e31440b0807f001e09aa063c6cd11a21b2c15e8e09017a000c63d802f00a606c4000849b0fe6336c1bc85d519d601c434d86b70e1a1be4387826502b233d44a9828719c2094c1e1825504ce00340c580fc806302046778cf10baa33ac0018c7b000233b400380c50b2a3144038870d19ea031c604802f017e10945ca8a5d19d21b2c369863500960af42c68ce10062023c46d804904ca336c66281cf04a5031e0408cef19da33c40038c51019603142ca800100e21c3467a81b10baa33ac25280c901621fcc14382a119b6338406386350ece157c2b88ce90c1a0ee42178706819710544be40c98baa000413681b10fe6254a040c08119e1001e0018c7b02c2001a05dc97d181102ce4be8c5081231f3400086370c5e33846bb8cf4810317546758001156633a41db807919da03142318081082a10d46048cf313ca02161ea86d30b1a178c50f40818cfe145c2a740798a2e1294218817109a101b60558ced18120304029800100ee339c0cc822300da2b745c38cda80ef2364111406b800631ec06f80e1010900a62198028808b000c63d81a1034e032c65d400f800e00e4003800318f600d403b867d08c2003c6708051008a1d5c2dc85d11ab1011624e863911cd003e1328051000609a466d8ec103aa1eec1304007800631ec01a800f008a001c03580c9181101ae066800e808b0114007800318f600d46768cef19d6119403580cd181101ae2128076808b33b40018c7b006a024421d800f810233b403c8ce90e5630240078415082e33bc02282c3090212ba007cced19d21cac604800318f602cc677800f09d210d4022854a801f1bbc36c860f017600d4035800f01fd02ce37786d90c1e02ec27686c1001e01aa040cced0176000c63d8035010233bc0598ce9082e13b4377806b0db2003c46b40b3810233bc3168ced000631ec01a817319d611942458423016505ce003800102e621f46044173800631ec01a80c9973a01da040cced019205cc022c0bb000631ec01a84350a2e146c6788c8d02be038437a8e4111a21bbc04080ff19d2118427480450dbd05ce064862d19da02ec0018c7b006a01e421a82c319d6119424580810daa1b74303858d097605cc14c8ab31976163c6784173886a0b0c6758ced19d2120453f817119e2159c440417192421f8a064cced000631ec01a809198121cac67480c900ee11946758091085a0b0a064cced019230220afc00318f6143c28d8b1519190246216850f000631ec0038ad30a3633c4646819b0f2a360c3688a4308763022003c4150002001c0b88090800f10540008cf1000e36b40af40078bb61054161850f093e0004230847108ea33b462880bb091a01a46468dad000d01a6034800318f60004070819b0fd61e5414386f507fa390451c8cba82bf302420a82c30a1e000c63d802f1952176c230847108ea33b40038c51017632340af8225010105c620a800115a633bc2128ced08e219ea0b5c18d000631ec0b0800113ce1bd45cb8e410e2a28e4230846719d2) (ReplayFast.packedGroup 6 0x2e5c38a825e8063000c63d800f19d200340184035850e00240038c5100020a5466d827505a500ce0018c7b01c2003c674800d0012001c628800519da163c06285d519d612440c884bb0ec61d9c3b28b970ae2142c4f3811d143206f40e0850f061e33bc0ac83810f260d2c53c8ce7094e203c2e18cf512a61a3c305402b800631ec0078ce9001a00140048ced0b1e03142ea8ceb09220644037835d19ea00ac25d8763172e00c64f3850f135500ae0048686801f0034004800718a20014676858f0baa33ac05f80ba801b00140048ced0b1e03142ea8ceb0922000c63d8415001a33a401d83b708c602fc25b8c090ec610d43a68a0b19dd003620a8009000e31440028ced0b1e06442ea8ceb00de000c63d8001085e3024029800f008205643c84009801a10c40068033001233a400281910baa33ac0018c7b005600d40188c51016e119c51c80450db21b542b38b9711be279c0298c8d181212640af81a701a100c6015800d00661754675800509220644037800116ba2d7c018851b02be32346c180550092051a01ac02b001a1754675800919d20edc0018c7b000a124401a8c510baa33ac248800116ba2d7c018815f00b21bd201ac3b708ce28e42c9845080631bb400d80250dca11ec346816f02aa1ec4045402b80621754675800919d20edc002800318f632a42a98a0f0e1200ac2fc8467079631440a180ba8063000c63d800919d200ec00285d519d600c465480e302b6154c01a80fe808b119c38040318002035c0048ce90baa33ac0018c7b006202b40d38873191a038403f8c510092000c63d80e100aa118401985d519d6002467483b7000a12440c8856500de1fac75f850f1376114437684110ace15b4319896b14bd00c6019800919d217546758005092206440378031008a314402480671812014c0f08e3080cf01140594049817a02ea022c033001233a42ea8ceb000a12440c8806f000631ec05b816108ce1f24024403180e60024001804500622a542b48926808b00246748c090b9e019a018c00919d217546758031098225f4628846710fd00c600485d5000213342b0897d0909003601985d519d60024674800509220644037800318f633bc276803118120114654807b001a2bac2f080b9000a33bc2c58a2480f71754675806f001233a40028491032200cc018819680b326ec1208450808b038c0ad85530d8200d63818a0e8067000401a850f006630242198a7080670a1c002803300b210540018c7b000210c424c8cef14321f346468045016101660048059012e00d428780030002126437684cd0c66152a022c5d519d6069c4a18044806b024c0048ce9006a323403d8c090102025c28d85cf041d025e6048ce9000a33bc2c5841f10f102060018c7b001233a401d8005082a016c368850d086233bc2c587f080f710cc01a8c8d00f633840408cdb052a1dc467a4081806a323403d8ce1050e01d43b88cf50536339c0d687e080f700041468289051e339c66d8cf500ea055a01ac5d519d6000c63d89e7006630240b58c51086625f2019cd830da2024c00481bf19d10026002800318f6002401a841500f63234070803313ce1bd4468808101261b146778da7181200bc07f84e90cfe1542040c00500f63234019800318f6038401a84150baa33ac248819100de1fac52680bd19c22134604407b806a369c6048cf3007f10a467780398a36291201ac03f195201cc01a81a70072019e2ea8ceb000a000c63d800100a600bc05e805b0d96237c14389c8806b000c63d8c8d1b4e302401780bd00b61b2c1178034807f00142ea8ceb000631ec2a98143007100d64f380338a1e2912007c02f172a39545614009800631ec0ac81610d6e3142002c5d519d6000c63d8cf1010233bc002848b19da00240078c09005e2e54365822f006633a421586f70772323409189e6806733c404085d519d600142458ced092633d40048cef000631ec0078c09005e2e54368850b0d9a142436582bd012e122400084ed076e0f4c2308467088a110c628814300e232a40d5877d01622e6c66d816719c205641338b111989003e67880810baa33ac002848b19da0024677800318f610cc6d38ce909da003429186ed1aca0eac67985df145100360018c7b19de13b42ea8ceb191a03844be807f18a1002667785cd1812369c05c8ce8800b020467780090b9a3024002800701963142002c08119de00242e68c09000a020467780b90013003467a800f19ce063c0408cef19e21754675806f000631ec0008009181200bc05e8b95025e1b34368828d052639042858ce10efa00d406981ab18a21654654827519da056c375869b19d100260068cf5001e339c0408cef19e21754675800318f6000401f800900660a341498ce10efa01ec0d58cc51952038c0ad80671b4e33cc67485af076e1b041eb85750de1019e0018c7b19e2003467a8001001e339c01f800900660a4c3be81ab1952056c071818f010233bc67680071006037c6284009810233bc67885d519d6000c63d8055001232340618ced000e31440648ce909da118c03340c380aa32342918cef000631ec50884330dda33a41d584ed0ff100fe67884a9010233bc0018c7b018a02dc0618ced18a2338431c8cf30e8e369c66283b312fa33a447385af14f613b4448403399e2003467a84a9001e339c0c7808119de)) (q (ReplayFast.packedGroup 6 0x2140388d8b04a203e41188eb90fea1a8428b8ac8810b0dd40388683139e295c042817b0166026c48d82cb06060bfc0388a5710ce16dc3328d8b0c761ebc430826f03c60fb2042c86700e20dd452b83710d060c0c1a2800d0b6e27040648ad514360c2c16c82e30f72225c52a827d028a246c0428095045201a2042c867060607241a28071003215dc1d4806880e30c0c17e8071019501a603488b280e30c0c182807108d60302038c1c7010a01c40664085810a01cc066c0c10199034e48086b511e50306433809506060bf433286830b6e0432042c0d301ae2184433816d0f82131c181830105fa361c52380c10d06021412e8563139d035e181830105fa2a8c430886702da0d143e08d87148e030400c8a91119e2e9454280dc8183130c0608ab881a70c0c17e8867068a199434180cd1b16025408684310c2a12b447a848681a306e442e40cd86060bf4065c86706060d1400c8a910cca1a0c3ac840d1b16145c4b540c98592187431e40c793b62292062c01f002a07ea058ca910a9a04fc05840c390a202fe35a885480d3218c425833b041622d43e888b10d5222ec061883116da082c2e182ab00020d1c1b985d90b3e02442fb80690b9216743cd879d056618e43d085ff048a33ec05f85f08123364422684e10121030e2ec82bb03d2090a060c4c31656239205ec6a9108902ee70689e880ef2574216807681732b543fe86bb076102de19e813c816b0c3433840b386ea203204dc3770a4902661bb8712812f168433083fb00b6101c3944085868a244c00c4077810a257403b83e10055024e42b863c81231a743c7408f84e218f404c864280cf0e84407836f08de2324033408b87a22632042ca1d13b60c82018c0950061020609f84a3024e00a203fc91510120d5203dc9db0f6d01e66ce8913046d01de1908a1c80630f9457684c5006101be359857280db0d3c196406b8a56152449840699002053c2d8406786d218f202dc7a308b50166173888880ab2a4c31d405380a236ac3a940518ea6356402540398d0a00e2025c5a3076101263d78af4808b2c6c1a7404198ea08b45ec403f869a334a01dc34f065100e633289c2806f02b405180af015235e416a4035872a0b9c518403395e6088a018c3c1078a28da017cda7022900b6013801b040500ae4ae8a1d00a21b7a014c4c311c900362db82aa801306ac6bc4005812a219a001c3a31ace02ac5b54001800a32ec0148461000233a4006842b19da1754675846518a22cdc5af83b9009600246048415000631ec01780c100b61b344688159141232a407180ff09d2272c1fc4029801230240068415000631ec017800119d210ac67680c100b61b4c2c685d519d6122c679802b19de001465d84b70972161c67881a5012100060068415001230240028cbb16ba2d7c00086cd005100060018c7b005633bc27680091812175467583b7001a00bc20a8cf3047233140028cbb0002142446883d308c2119c6288b1102b205a406386c08057003420a8009181217546758431085a33b46798ce90182279423183b701090036414800d19d200242e78c088053290c62881750059003e20d8828801b0ee4006850f081612946788a4519da2d541a580091812001465d85d519d601ac00788071952154c679842710ed003e2528cf10012143c5228ced0912170c6468029001e088a014c19b001230240608cf500a61754675806f000631ec66d895307860a5470489851d7e0ce42b889bb0c2618342b684b108a9003e2528cf1191a066c0048c09018233d405680af00a61754675806f000631ec00786cb1c1208bc04d8b9f05ca339c18787a7073e0524654400f894a33c4646819b0012302406085c3000631ec0178053000a32ec2ea8ceb00de0ce40078ce70536067431684b1067e2e04132813518a1003e05680af0e7a357c139827512d61c2c58f880e801b0024604800519761754675800318f60004679800d19da1264522800f191a1b9c62880b5005210a4677807901b233c423084910336057c03486f5195237740a94029800631ec07087cd0012302452186cb045e047c57e819b19ce33c43878222801f33cc3e680091812001465d81a10dee00e401f8d65001e00a45cd82228053339c6788cf5089e1a5c2958a3a801f12643e68009000a01dc65d400d99e6000c63d8009181200bc0028cbb0baa33ac24580c1084e016c10786d30b1a003464681a10dee146c06d8cf10b0e33ba006c009181233cc213800318f600bc060805b0d9608bc70484ab0f9a001465d80010f2a03940cd8ca919e2129403683fc8013033401b8cef005233b42ea8ceb000631ec674803b076e105c23184ed07a61d3c2868cf30bbe150429e850f022d001e2548699071d00160048ced000e31440078ce90002001423087910096023c1bb800d0baa33ac5af83b901ce2dbc1fa40058012001c628800d000a014c05d4005800a0024676858f018a17546758491032201bc01585310d921c4412f402b8012001c628800f19d2012c0068071000a33b42c780c50baa33ac24881910aca000c0008b5d16be0a1c0158c8d006233d4147829519c2336c01a8a790c5a056425d85b5037900c61dc857f094e2d542e580b10e5a146c29082350cba04b4094811b16e6075c178402b80120014676858f018a06440158ce1006618b401a8cf50062) (ReplayFast.packedGroup 6 0xa41b783fb0cc20e9c00e82ef00b3031c2518092806707dc1b783fb0cc20b2413883a70cb20f041dc801d874e19643948b3d020d005e00b83c1006600743568033046d00761b783fb003a08541738362803b016c1e0836f07f600744af81db0772041a00ec45b00b60f0434283fb0cc223dc5a882e70a562e6426481e70fce03d4044836b16920072019c01707820164019805d88021e4c6c54059802e0f041ed805b08b600a41b780590e2e128c5b9814d011e361a02cc01706262c9c097803380522bfa00bc0290cb2168400b8351011e005c01986850cc2168432b865906a2096402e8a590a5626941b788c90946016407480ef0052241c5d8812f03f208ac1a48951062211fc640405d8b46168420740338cb2005c4d2836f119200a40a684a302062c7200bc36f0cb22324014805d0ad200cc00b84a3163900ce014803300ba15a434288e90b4202b4057836f0cb223242d187b5029a361c0478781098628da02ec0290066203c05186610f6202bc2d086590cae0dbc34283fb14b203041a7806d0eda2bac00b8d8700ba023c10e40c180c6022e6ce80310ac5018e2d080498b460932019c6590b421a1433085d280530dbc06480330cb2168c2d088c901762bd40248449073200a4126404986de232433087b101920fec4578a9700521ecc2be864313aa018c5378563050a07dc1a04033826a14ac064836f0782022c1a38495152201240608615152e2df401487b3005e00ca060c7cd09c1012609a83470cfe2a4424a80c907f6084402d83c106de1a14330844912d6209c07380490f661ca432183bf019e0d6c140400981fe0022045c3c101161854519408b826a03241fd8211023a14ac0fc8349104e0004045815301821562094c82703f22a9c1a4812882a7082c49e414f8d6e1a8c3c8404b9302012a0a4c83d022624420a3c7771331050e01b8986827b08ec126840513b621b44c3413581be026a097c36f0d0a232a096cbc110b904ae4b786b5131504a6000808b04161562093c0df001a1f54330884101ad048e1ce85890891015659784d2809b015431e401d8cfe0072025c1230a56244c47d804d024e04a41f0804a8253048c2db804d15221032093c5b702462a440068dab0819013609184dd0cc21ef4026890681c714ac0714123929a048c4fc8972824b18e44108d90824702ec4a6840a8177186c12b8742809b01340068683169d015e0fa83b28027170c187868513660df405d876f002628f40dd831f040e0604145812302fa064c02b824b039a074415786290c320812091c6851c861bcc0c4824a81b72a9c06d4121801a20e2023c6830cbe011c3ef411f97261cdc131411d801a2d6208dc1eb02c5045e223800d010204565ac8866821f0fec57782a9059218f2040c3fb165619dc040410d8b7a0be2082c00d068d03fe24d893281fb1764585401d8226071c3d4801c817302e46d540ed938a09f2073c7e901821f72071c1f90692209c0cf8947018225ea031c91310cd00764218c6e8007000c0128017003a008c33085b90a6d000e03180030256008c20182eb01c6025403640e382560bac44d832a8007018c09580e300460ffc27284030cd20bac006800281c7018c070c54710cd018e01280e107ee290452581050cc61574087801700c6038c489834e81cb207c2f1837e81c7139417588f7116e093c5c540e1802e018c272812b05d6009447b866101c226d445b824f17322962070c661002e04ac1758025003a008c07081130f060fac07686c306be266a070c01709ca0bac012801d00460384076839b06be2e62070c3451dc5037e3e685b7152200144f6840d0b460f0206ec2211459036e0ed8aad04f9036632f80d78d060432066c0a11d95032e55588928183082c19b8000813b0c9c3b7409b86de2d341ca8b47161206ac2828d90812300340fe4085854623ba038c1a31c9d01a66c5886680cb068c090400d801a0ab2023c8530249003600688410606011c17d86650d06219c03280950219011e33286830d1a021443383031b16011c006834500ca025403485630d3e3ae43fa8ac880d3219c04a86650d060b84086406580ca0b84065406590ce0c0c1a28d8b00ca1f8c350406590ce0c0c1a282ab001a01c404f8eb900ca08c2023c3451b3a151400c400d90ce362c042807106060d14332868306e6273c52b80910c36187404e87b310c200341418a5510de13dc469400d90ce0dcc0388a570b6e1a0c4e78d8b01360214332800d0a02011c4698ab10b561aba006c08510ce1a0c4e7807106060dcc52b8345013616dc048861d013a05146c5861b0f66068c48d85f7001a0c2c16c867501820c242b58069075215e418b8109103e19bc293859b00d6034428384eb0b8d03062b585d9103d02761b98643050a09f4370896081370214038809b06e6295c57a827f01360dcc0388a5715ea186c34189cf08b616941d9808505961ecc23e886114a9026e43383031b1601c41d9834508b6169432c80851352026c43a8eb9013a2acc35040b39232088410f8c12813b0db450d8d870b662a8204dc0710766190c50e8d58810b0214038886706060d1404d8015013a029405380a910ea017449b82308137026c4338303068a00340388d8b01662dc432140b386ea01c41858a1b010a246c75c8b250fda3a3c75981388137219c1818345001a))) (q (q (ReplayFast.packedGroup 6 0xce4478acf107100c632f8866805f04b44818031001a250433f8d8b0666149c01980d302560b6c37f83cf0b5e20a417b8095005e29b2019c0310cfe362c0e38603001a20fc0898949027e149c199865f0f9a25042d6868303d60be4634873b114a2aac2fd85b709e236c426a85d913c60522018c00d1282034c07d86030226071c639402f801a250407d86b512de0bd43eb873b13ea17ec04a8829079e14cc27a402b83d624fa00cc13f06ee02c4548854d0596021c3e180988027166c2cf8a9e8003000409340118d06077c10c400583fa00fa001c003024e00446e1802b0cfe28d46c587d50032151c4fe8005049a143c33085a10026211a00cc02b146a00440018019053e074c495895d07d2287200cc02b146a000c00c892b00ba257200cc02b000628d43ea80111d72049c00c879902620cc415087410436013200ccd8b0022000c6e181270032261c58d858510d900ae0088003024e370c015895d130e362c218802b0022000c093895d027900ae00880031d72049c19a8dc3077600ac6ac801100063ae409383351b860eec01587230c7500ae330802f1b1628742d0867f068e0bf44234019876610dc4c340119b16000c09386430c7a127400c87d50022025421b83b312ba0f043cc81d9071e18ac098867f0cee0cc41a340118006006432187770056004402980030faa1984021895d143a168434d847102fe211a008c003002224ac4ae8a1d0a8a1fda015cb590033190c3bb863d146a12d40158031006610dc00c822280670ecc1e08651158a0c0433f4031805600e431e8a350c86000c093849d0a8e19fc1d0809d158a0c0450e80508057190c00181270062151c2a28033005611dc4ae4033806611dc049403380920f02018c68b0c7a28d425a86430eee000c093849d005e08c411182fd071e11bc1c182cc805f01dc6c540118006049c0494005803636ac4a689db0f01000e00185a11b16168c0198011008a152a001c00508b6000c13c83c101061a240fa802f16b2016c3308b1b0cba2534524894b0d0100be5b08b1a800b116c00182790c86179c1e0400388b607d45ac802f000a016c1e0845b1b161d6c0018b1b006210dc045863b0c861b3c0b28b1702fd000e002802f08b60f0402d83fb000627dc01d402f800a116c0fa83c1129a244c6ce8a4916c200bc01b86cf1b1619fc32a803d157a1164281834703e2226407b4037878213fc6c54005800a15a401b400588b60f043ad80051226012c56a857b0a5a0a42002c45b03ea2dec5ac80890076116c1e0875b03ea23ac0f280050cc22c6c6c583db09460ba421b85270c861164165827b02fe197407580f5027207244d0804f09de2882027c7730c0a398c4a2403b8782016c04a86de800b0044447803710aa001422d83c103ca07d41e4883911d6398c39d8d8b0bf6149c52888a6800b004401b85a1021e00ec002800d12760dcc0fa837100ae053c49c40058cfe0ccc6c58527002200dc42a8839009e020c1bb801d0009013e008803b0ca22b140278b7b0ac5013e33f8011006e2d6441c83331b16149c2d0859910aa223c019854b1166013c1e483b303ca398c39a80630102042a031c66f0309013e42a883905ba223c590889e808b2e345b440338b42168c019403b8b42168c018824c806f19841b787b1006e19642d088c9002e00340fa8a3506e2199c02b804f0e422a8c407812f08ee261a01bc45b03ea005a008cd9d122625342f9866116b219fc6c580790b4225743568bb309f20c6c18e84590022197200ec88f09ae2b3c47e8e6a800b217c35a889e80032bfc003896b008a005c1a480050a5607e41fd8a1d08b608542d189730002209c1d0823d1a262e34036400587f6005c00381f9003a00ec1d08a910d0600dc3308759000a103201dc349042a0004295882701ce112411e8d1300f6171468a84a70f66089c681403787f6196c32c8b2305e20f040788669049900764d68007802e0fec330801d00c6001c05280ab015a06bc0d8803715e2004403381f9007614ac11e834904220004689807b0b42016c271407b8c56209c036c5c51a2900ee33089170076168410940679b1619fc289834717322daa01bc0630af5001e0318007006e160a003c063000e10242c0400780c6005c00e83fb00ce362c33f86770a320d1c19888ab000e18f2033caff00c7037c03186151532219a031c01d0cc2035a02cc0a515e900de24d80370c7d01162958128803b007406f801d00b216dc57a800707f61964064821300b6045c031868108da25340224063823a219a02cc01d0176029406f857c803b007405280a90b01007632c805b003a0c0c1a3834f05d21a044a68b1a803b2bfc32c805b0782025433f83470d020f7c2038093059619ec0a1401787f619841b78029002e007402c80630cb20bbc1e0805b00f6128c0ff86de80c7005c1b788af00b219841fd8029003a025c031849b0f6611bc31e406387f60dbc3308029002e007402c8097115e018c254863a80c70dbc44a4059802e00a42bd401d80ea005401080a716a600745984033812a093200bc017006600145a8866107f60b9c3428063122d01262d181f28067005c0198a1d000a012422d4033802e00a40198b3f012e01b412c8067004a0162033cb3f03ee00a41b78b7300ce041a036c017005200cc59f8097011e005c59f809703ee) (ReplayFast.packedGroup 6 0xc061402b817201ea014c31b009d008e06c886680332d6c433401786ee00fa00ac6a70119004e18480dd0081004600880171181003e0078023002a0064009802917d1006669385531955005600c80150061008e0118019002a3092011cc2f002634b2007c0230386003c015402f89660444686402d86321122015ccaf1a7e154c69c40299852154c6174023986a17945f5401f87ce2a0200cc4271051005e2f48828802b10644144013884220a2008c5ed1051002618280ca800f000431340058002188a001c8f7036d0006049800511ee219c001800700120004008802f117d002600689411516005c35a8925142a268c07e891f0d7d00060028001027e1a0c009898100ea006403b4007800a00044338d8b0006001c09f8093001a002400a824903fa36c40098643038e207c0a34015803e001400088670cfe362c003813f01261a0c00a401f90ce362c00387770c850056118804903ba195c0334009800e190c002800110ce0054001800d03fa19fc6c58007027e024c3418b71063a0124004851308910026002800110ce362c3bb8015000600340fe8007027e024c004868300b608c200ac0050002001c09f800d0d06190c03880150ea2260400c807700250056002800110ce362c003864300e21ddc09f8093001a00546d888f7133215ac41c85d9052e030a00ac0070c8600544338d8b0176024c13e80830e95005600288671b16024c3dc82a703c6019a009c0050002219c003864300e2000c006868306ee1d444c080190ca6018c4ce4007800a000400680130006049c00380bb059611243e9866a8027001447b80930026048400a88bf018620cc05b8864802b003400a88cd002e023c73187390b8220d447f88c4802f21545038a8f027624ba00ac01510aa00ac4184015818600ac35a882c8027001400088f7012600341658017002a004a00bc00d010620140584015800a00046c582cb0176024c3e6866b0892005c0028001059602ec3e6866b08921594008813f0d06024c02d87b302460b6457a85f703521aac48d8077039223dc187800d003e00540ac83851b16152c20a8527177a003433a80c31072008c014812d14ca22fc45e8555110900a60f5888d0779008e00688390d1e008c2fe812c8047008c11c822d00be322a011c353044202cc605814117c9007e049800d114a28da00ac8f70cea20e4301856b0236207a009c08b1252240c2ec8087052e24fa008c8670126362c004cd9d0a8a1f7a002c005003e004431d861b0c861ecc24a809300260054004806b047500260088005003e18ec30d86430f66125404d8399059617dc592800d00520dbc04980088027001400f80110c76186c32187b3092a026c1cc82cb0bee2c94006802906de024c01a8009805a008c08282d9001219fc1b38903048e004a01ac0050022190c1b78093003e18ec30d87b3092a026c06d800d0d0615a45ac86b90baa1e1c01b80e2802b024c30d8014802f10d43f140058126005c093800d11d6041433f8673000900b601188af0f5d008e226844907321eba00bcb090726005c011802d08be00d2016c3951612009c6c882e701262e841984017872a0044584839301f2049c0498683157200f459940158d7a0f34414401181261a0c00a8011002e049c1ca82e716120dac07c83930079005e00a809302da085a008c0110192007c1b7801501262bd402e86391a8e189413e40118192005404985690176004424a8db10131004604d8010802b024c0068015092a0e64016836f002e00ec176856902960b6417383671b22091c2fb811d1206004e0458929002602d40448ad913dd00ee016836f002a1254056868300761ae44398125177a1a0c1b786b90732003400b84950c7a11242fb80930aca36740458903002619b426d8118807700541cc802d007602b424a80931b2218e42b1869f082100b60938093002a125402a8047001a08c4016897280ab005431c8058808f00541cc809f015603e46db88671b1611240d4843d13fe23b40308da70d162b2a00ac16d0126003400a84c3098e20a402a80290076246c324863d019e17dc59c88a9048e0794023807d0116240c49485d705ad01f60498d8b0fc61122023c649019e2ce4049886706b6011a02ac07f002a015448d82310006024201ec151070e03cc01e405581f200542618829098e12ac049808b1206049c494805511e201f4336407f802a131c26180d50f5e19ec2264015803e00543e98d8b087a065200fc00d00520dbc40240159526005400f800d0462080c00187d2800300345ac800080af015c036403d949e00f2021c04300f500ae0f68e630e721cd42ee873f05ba01fa000c00d00020034494802b1252024c04582f3001a24fc49488f70dd2398c04040938f9a16da047c6b51345021e05f8086802714ac00940058a560012045c52b104d02262958136810f14ac4d340818a56258a02ec39508920e4c25682e7001a1a0c4d28029157601740a8407b966a080203cc039140900c65f38553183d0046018801080ef00c408f406d806203b2033c03107d9018e018813280bb00c43ff405b8062242202bc03110dd014e018887080a300c45d7404f80622e2a026c031108d012e01885f4809300c452c404580621f92021c0311b0100fe018868c807b00c432e403b80621ec201cc3e107de1a0201bc42f0695)) (q (ReplayFast.packedGroup 4 0x4c008806b0012008400086830016021447c8279007e2e9c2b1400b8e8a00440358113038e008c6398bbb18da002c1138c6a8027004403587450012044c0e383b30026008c012802b18da31a41198c72805700043a2883901ca2b6c40f40258002021454340238e8a000401840138e8a044c0e38001005219d400980d106fe20e43598a9a801300440358025001200a411880010d4a02141bb890d00461d1449682a680530c0c18e8ae51b21008e18180011216040404288f9159215f409c831909e6113407a805300450026181801100d61d141bb8b7b000200a43528101010a23e40138009155600ca014c01100d61d141bb8b7b0d06009c4528aab09ce015a013c2e912ba008a012c37700021d140a2806503060a743ed864501420922010c4310021006e41c803513e10046000854b0022132c00d86330dd9006e00080cd09b2132c2a5874509f6006c5b880c70dd9006e181868300520122008c30314d6152c00086830e8a1f7c01b840b00a2009c01284df078a0c6418d80110a022cec015823102022b22008c3030fbe00dc20580270d06014418d835709be011418c82a9003600840008745107618cc564868b020225340368011005d00de30f84a5089900d60378001017900ce6d18138801f0b0c3c9800f177900c646180328007) (q (ReplayFast.packedGroup 3 0xc3c08a400380d20c0c00180e10d06145c412802d0099000e004800b001213fc035801108760f24002800312f23b7a001c30300021a0c3a28395063a08c416786a5002e19d41bf88390006207a002c00909f2004421d80010d060fbc1f0800f0072012c5cc85a50b220014118890b0afa001a007c0090002007c035843b00e602a400c800e80230c0c00486830e8a004427c84ff008601e450280a506322b22008c009001710b42a54009802200240058745018a009c0fe400b8022002400082cf086a00a41184009813623dc008806b0a4e1d14004801303ca002c06881091072006c086801d10a9006e3a2801a8017) (ReplayFast.packedGroup 1 0x4001800d1209000615680010d521efa001c003002a202a001c0050006212c00082bf00061acc358896c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30482 : (runProg 6 (evenMask 217) (s30482,get4 s30482 0) p30482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h96 h99 h109 h112 h116 h117 h118 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s30482 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4624 u109 109) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z914 u84 84),(R (R Z5631 u96 96) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u99 Z1797 99),Z6803,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2833⟩,⟨⟨Z269,(R (R Z4850 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1126 u118 118),(R Z5831 u109 109),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),Z7134,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z472,(R (R Z5038 u112 112) u117 117),Z472,Z472⟩,⟨Z1325,Z6188,Z1325,Z1325⟩,⟨Z2175,(R Z7683 u116 116),Z2175,Z2175⟩,Z3443⟩,⟨⟨Z701,Z5476,Z701,Z701⟩,⟨Z1558,Z6496,Z1558,Z1558⟩,(R (R Z2451 u109 109) u112 112),Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4746 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R Z5651 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,Z6858,Z1834,Z1834⟩,Z2869⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5871 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z7294,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z517 u12 12),(R (R Z5239 u96 96) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1375,Z6272,Z1375,Z1375⟩,⟨(R u99 Z2230 99),Z7788,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3509⟩,⟨⟨(R u71 Z736 71),(R (R Z5514 u96 96) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u96 96),Z6584,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u121 Z2535 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4796 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z990 20),(R Z5736 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1871,Z6919,Z1871,Z1871⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z4891 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z6024 u116 116),Z1198,Z1198⟩,⟨Z2059,Z7479,Z2059,Z2059⟩,Z3323⟩,⟨⟨Z620,(R (R Z5348 u96 96) u117 117),Z620,Z620⟩,⟨(R u20 Z1409 20),Z6348,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2268 u12 12),Z7850,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3609⟩,⟨⟨(R Z783 u12 12),(R (R Z5562 u109 109) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6700,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2612 u116 116) u118 118),Z3868⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z4830 u12 12) u76 76) u96 96) u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1074 u117 117),Z5788,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,Z7054,Z1924,Z1924⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),Z4964,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z6104,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z7578,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨Z663,Z5428,Z663,Z663⟩,⟨Z1490,Z6416,Z1490,Z1490⟩,(R u126 Z2394 126),Z3690⟩,⟨⟨(R u65 Z854 65),(R Z5597 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6764,Z1746,Z1746⟩,Z2677,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4672 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z919 20),(R (R Z5635 u96 96) u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u99 Z1808 99),Z6808,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2842⟩,⟨⟨Z293,(R (R Z4856 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5837 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z7198,Z1977,Z1977⟩,(R u126 Z3199 126)⟩,⟨⟨Z484,(R Z5053 u117 117),Z484,Z484⟩,⟨Z1337,Z6212,Z1337,Z1337⟩,⟨Z2186,Z7708,Z2186,Z2186⟩,Z3449⟩,⟨⟨Z705,(R Z5487 u109 109),Z705,Z705⟩,⟨Z1574,Z6516,Z1574,Z1574⟩,(R u64 Z2460 64),Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4750 u12 12) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z978 20),Z5670,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1838,Z6869,Z1838,Z1838⟩,(R Z2875 u117 117)⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z7322,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z532,(R Z5246 u96 96),Z532,Z532⟩,⟨(R Z1389 u123 123),Z6292,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2243,(R Z7806 u116 116),Z2243,Z2243⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R Z5520 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1605,Z6600,Z1605,Z1605⟩,(R u121 Z2548 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z5741,Z1025,Z1025⟩,⟨Z1877,Z6933,Z1877,Z1877⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z6040,Z1212,Z1212⟩,⟨Z2075,Z7498,Z2075,Z2075⟩,Z3328⟩,⟨⟨Z625,(R (R Z5399 u112 112) u117 117),Z625,Z625⟩,⟨(R (R Z1442 u84 84) u96 96),Z6364,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z2282,Z3620⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5577 u117 117),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,Z2635,(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5794 u109 109),Z1079,Z1079⟩,⟨Z1937,Z7068,Z1937,Z1937⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),(R Z4971 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6120,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z7589,Z2136,Z2136⟩,Z3390⟩,⟨⟨Z680,(R Z5432 u96 96),Z680,Z680⟩,⟨Z1498,(R Z6444 u116 116),Z1498,Z1498⟩,Z2404,Z3696⟩,⟨⟨(R u20 Z877 20),(R Z5606 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1754,Z6774,Z1754,Z1754⟩,(R u20 Z2682 20),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5639 u96 96) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6816 u116 116),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2850⟩,⟨⟨Z297,(R (R Z4862 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z5845 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z7232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 Z3219 64)⟩,⟨⟨(R Z488 u76 76),(R Z5214 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1346,Z6232,Z1346,Z1346⟩,⟨Z2196,Z7738,Z2196,Z2196⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R Z5499 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z6532,Z1590,Z1590⟩,(R u64 Z2464 64),Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z982 20),(R Z5686 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 Z1849 99),(R Z6876 u116 116),(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2885⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1177,Z5984,Z1177,Z1177⟩,⟨Z2042,Z7392,Z2042,Z2042⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5296 u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1393 u123 123),Z6308,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2250,Z7812,Z2250,Z2250⟩,Z3531⟩,⟨⟨(R u71 Z751 71),Z5537,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1616 64),Z6660,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R (R Z2581 u54 54) u58 58),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5751,Z1044,Z1044⟩,⟨Z1893,Z6961,Z1893,Z1893⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z365 71),(R Z4929 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1231 u84 84),Z6056,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2081 u112 112),Z7525,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3355⟩,⟨⟨(R Z647 u109 109),Z5417,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1447,Z6388,Z1447,Z1447⟩,(R (R Z2294 u76 76) u112 112),Z3641⟩,⟨⟨(R u1 Z823 1),(R Z5583 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z6720,Z1729,Z1729⟩,(R (R Z2661 u116 116) u123 123),(R (R (R Z4024 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4838 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5800 u112 112),Z1103,Z1103⟩,⟨Z1951,Z7078,Z1951,Z1951⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4984 u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z6148,Z1282,Z1282⟩,⟨(R (R Z2159 u46 46) u58 58),Z7594,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3420⟩,⟨⟨Z689,(R Z5441 u96 96),Z689,Z689⟩,⟨(R u126 Z1536 126),Z6460,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2425,Z3713⟩,⟨⟨Z897,(R (R Z5617 u96 96) u109 109),Z897,Z897⟩,⟨Z1759,Z6782,Z1759,Z1759⟩,(R (R Z2740 u54 54) u61 61),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4742 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u67 67),(R (R Z5647 u96 96) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1830,(R Z6837 u116 116),Z1830,Z1830⟩,Z2858⟩,⟨⟨(R u7 Z316 7),(R (R Z4866 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5850 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7262,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3257⟩,⟨⟨(R Z492 u76 76),Z5224,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1368,Z6248,Z1368,Z1368⟩,⟨Z2222,Z7743,Z2222,Z2222⟩,Z3475⟩,⟨⟨(R u7 Z722 7),Z5507,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1595,(R Z6564 u116 116),Z1595,Z1595⟩,Z2507,Z3784⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z986 20),Z5706,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1857,Z6888,Z1857,Z1857⟩,Z2914⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,Z6008,Z1191,Z1191⟩,⟨Z2053,Z7412,Z2053,Z2053⟩,Z3319⟩,⟨⟨Z606,(R Z5307 u117 117),Z606,Z606⟩,⟨Z1398,Z6328,Z1398,Z1398⟩,⟨Z2259,(R Z7835 u116 116),Z2259,Z2259⟩,Z3568⟩,⟨⟨Z774,(R Z5543 u109 109),Z774,Z774⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6680,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2596,Z3854⟩⟩,⟨⟨⟨Z141,(R (R (R Z4826 u12 12) u76 76) u96 96),Z141,Z141⟩,⟨Z1051,(R Z5766 u109 109),Z1051,Z1051⟩,⟨(R Z1919 u109 109),Z6995,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),(R Z4953 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z6084,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z7564 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨Z652,(R Z5423 u109 109),Z652,Z652⟩,⟨Z1481,Z6404,Z1481,Z1481⟩,(R (R Z2319 u46 46) u61 61),Z3670⟩,⟨⟨(R u65 Z847 65),(R Z5589 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1738,Z6734,Z1738,Z1738⟩,(R u20 Z2670 20),(R Z4221 u109 109)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4842 u12 12) u76 76) u112 112),Z247,Z247⟩,⟨Z1113,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1113,Z1113⟩,⟨Z1963,Z7096,Z1963,Z1963⟩,(R u64 Z3090 64)⟩,⟨⟨Z440,(R Z4990 u96 96),Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),Z6172,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2164,(R Z7603 u116 116),Z2164,Z2164⟩,Z3427⟩,⟨⟨Z695,Z5459,Z695,Z695⟩,⟨Z1553,Z6480,Z1553,Z1553⟩,Z2446,Z3729⟩,⟨⟨Z910,(R (R (R Z5625 u96 96) u109 109) u112 112),Z910,Z910⟩,⟨Z1763,Z6795,Z1763,Z1763⟩,Z2826,Z4473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4636 u109 109) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,(R (R Z5632 u96 96) u112 112),Z915,Z915⟩,⟨(R u99 Z1799 99),(R Z6804 u116 116),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2836⟩,⟨⟨Z270,(R (R (R Z4852 u12 12) u76 76) u112 112),Z270,Z270⟩,⟨(R Z1127 u118 118),(R (R Z5832 u109 109) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),Z7173,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z473,(R Z5040 u112 112),Z473,Z473⟩,⟨Z1326,Z6192,Z1326,Z1326⟩,⟨Z2177,Z7688,Z2177,Z2177⟩,Z3445⟩,⟨⟨Z702,Z5479,Z702,Z702⟩,⟨Z1560,Z6500,Z1560,Z1560⟩,(R Z2452 u112 112),Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z975 20),(R Z5652 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1835,Z6859,Z1835,Z1835⟩,(R Z2872 u117 117)⟩,⟨⟨(R u71 Z322 71),(R (R Z4874 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5956,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z7297,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R Z518 u12 12),(R (R Z5240 u96 96) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,Z6276,Z1379,Z1379⟩,⟨(R u99 Z2233 99),Z7791,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3515⟩,⟨⟨(R u71 Z739 71),(R (R Z5517 u96 96) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u96 96),Z6588,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u121 Z2541 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4797 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),(R Z5737 u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1873,Z6922,Z1873,Z1873⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z4892 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1199 20),Z6028,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2062,Z7490,Z2062,Z2062⟩,Z3324⟩,⟨⟨Z621,(R Z5350 u96 96),Z621,Z621⟩,⟨(R u20 Z1412 20),Z6352,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2270,Z3610⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5563 u109 109),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6704 u116 116),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2613,Z3875⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R (R Z4831 u12 12) u76 76) u96 96) u112 112),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R (R Z5789 u109 109) u112 112),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1925,Z7055,Z1925,Z1925⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),Z4965,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z6108,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z7579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5429,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1495,Z6428,Z1495,Z1495⟩,(R (R Z2396 u109 109) u112 112),Z3691⟩,⟨⟨(R u65 Z856 65),(R (R Z5600 u96 96) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1749,Z6765,Z1749,Z1749⟩,(R u20 Z2679 20),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4734 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z926 20),(R (R Z5636 u96 96) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6809,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2846⟩,⟨⟨Z294,(R (R Z4857 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5839 u112 112) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z7202,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3209 126)⟩,⟨⟨Z485,Z5055,Z485,Z485⟩,⟨Z1339,Z6216,Z1339,Z1339⟩,⟨Z2187,Z7723,Z2187,Z2187⟩,Z3454⟩,⟨⟨(R u7 Z707 7),(R (R Z5490 u112 112) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1577,Z6520,Z1577,Z1577⟩,Z2461,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4770 u12 12) u76 76),Z35,Z35⟩,⟨(R u20 Z979 20),(R Z5673 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 Z1845 99),(R Z6872 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2877 u117 117)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5972,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z7372,Z2030,Z2030⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z535,(R Z5260 u109 109),Z535,Z535⟩,⟨(R Z1390 u123 123),Z6296,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2244,Z7808,Z2244,Z2244⟩,Z3522⟩,⟨⟨(R u71 Z746 71),(R Z5524 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1611,Z6608,Z1611,Z1611⟩,(R Z2556 u117 117),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5744,Z1027,Z1027⟩,⟨Z1879,Z6936,Z1879,Z1879⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4901 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z6044,Z1224,Z1224⟩,⟨(R Z2077 u112 112),(R Z7499 u116 116),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3351⟩,⟨⟨Z628,(R Z5401 u112 112),Z628,Z628⟩,⟨(R (R Z1443 u76 76) u96 96),Z6368,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R (R Z2290 u76 76) u112 112),Z3633⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5578,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1723,Z6715,Z1723,Z1723⟩,(R u99 Z2651 99),(R (R (R Z3997 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4835 u12 12) u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5795 u109 109),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z7069,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z421 65),(R Z4972 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6124,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z7591,Z2145,Z2145⟩,Z3413⟩,⟨⟨Z683,(R (R Z5435 u96 96) u109 109),Z683,Z683⟩,⟨Z1499,Z6448,Z1499,Z1499⟩,Z2407,Z3707⟩,⟨⟨(R u20 Z879 20),(R (R Z5610 u96 96) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1755,(R Z6777 u116 116),Z1755,Z1755⟩,(R u20 Z2684 20),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4739 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5641 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6827 u116 116),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2851⟩,⟨⟨(R u7 Z305 7),(R (R Z4863 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5847 u112 112) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z7245,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z489 u76 76),Z5221,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1347,Z6236,Z1347,Z1347⟩,⟨Z2216,(R Z7739 u116 116),Z2216,Z2216⟩,Z3470⟩,⟨⟨(R u7 Z716 7),Z5501,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z6536,Z1591,Z1591⟩,(R u64 Z2471 64),Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4778 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z983 20),(R Z5690 u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 Z1851 99),(R Z6879 u116 116),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u64 Z2887 64)⟩,⟨⟨Z334,(R (R (R Z4884 u12 12) u76 76) u112 112),Z334,Z334⟩,⟨Z1182,Z5988,Z1182,Z1182⟩,⟨Z2044,(R Z7393 u116 116),Z2044,Z2044⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5297 u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1394,Z6312,Z1394,Z1394⟩,⟨Z2253,(R Z7813 u116 116),Z2253,Z2253⟩,Z3550⟩,⟨⟨Z754,(R Z5538 u117 117),Z754,Z754⟩,⟨Z1623,Z6664,Z1623,Z1623⟩,(R (R Z2582 u54 54) u58 58),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5754 u112 112),Z1046,Z1046⟩,⟨Z1894,(R Z6969 u116 116),Z1894,Z1894⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z366 71),(R Z4933 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u96 96),Z6060,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2082 u112 112),(R Z7529 u116 116),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3359⟩,⟨⟨(R Z649 u109 109),(R Z5418 u96 96),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1461,Z6392,Z1461,Z1461⟩,Z2310,Z3661⟩,⟨⟨(R u65 Z840 65),Z5585,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z6729 u116 116),Z1734,Z1734⟩,Z2667,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4839 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5801 u112 112),Z1104,Z1104⟩,⟨Z1954,(R Z7080 u116 116),Z1954,Z1954⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4987 u96 96) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6152,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7595 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z690,(R Z5442 u96 96),Z690,Z690⟩,⟨(R u126 Z1544 126),Z6464,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2426,Z3715⟩,⟨⟨Z899,(R (R Z5618 u96 96) u112 112),Z899,Z899⟩,⟨Z1760,(R Z6791 u116 116),Z1760,Z1760⟩,(R (R Z2741 u54 54) u61 61),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R Z5648 u96 96) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1831,(R Z6846 u116 116),Z1831,Z1831⟩,Z2859⟩,⟨⟨(R u7 Z317 7),(R (R Z4867 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5851 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z7287,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z493,(R Z5227 u109 109),Z493,Z493⟩,⟨Z1369,Z6252,Z1369,Z1369⟩,⟨(R u99 Z2224 99),Z7754,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3501⟩,⟨⟨(R u7 Z723 7),Z5508,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,Z6568,Z1597,Z1597⟩,(R u57 Z2509 57),Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z987 20),Z5707,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1859,Z6891,Z1859,Z1859⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4888 u12 12) u76 76) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1193 20),Z6012,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2054,Z7413,Z2054,Z2054⟩,Z3320⟩,⟨⟨Z609,Z5311,Z609,Z609⟩,⟨(R u20 Z1399 20),Z6332,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2264 u12 12),(R Z7844 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3569⟩,⟨⟨(R Z779 u12 12),(R Z5551 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),(R Z6684 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2607 u116 116) u118 118),Z3859⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4827 u12 12) u76 76) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R Z5771 u112 112),Z1070,Z1070⟩,⟨(R Z1920 u117 117),Z6996,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),Z4955,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z6092,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z7568,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨Z653,(R Z5424 u112 112),Z653,Z653⟩,⟨Z1484,Z6408,Z1484,Z1484⟩,(R (R Z2320 u46 46) u61 61),Z3675⟩,⟨⟨(R u65 Z849 65),(R (R Z5591 u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z6735,Z1741,Z1741⟩,Z2671,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z259,(R (R Z4846 u12 12) u76 76),Z259,Z259⟩,⟨Z1114,(R (R Z5821 u109 109) u112 112),Z1114,Z1114⟩,⟨Z1965,Z7097,Z1965,Z1965⟩,(R Z3095 u58 58)⟩,⟨⟨Z459,(R Z5008 u117 117),Z459,Z459⟩,⟨Z1315,Z6176,Z1315,Z1315⟩,⟨Z2166,(R Z7625 u116 116),Z2166,Z2166⟩,Z3428⟩,⟨⟨Z696,Z5462,Z696,Z696⟩,⟨Z1554,Z6484,Z1554,Z1554⟩,(R (R Z2448 u109 109) u112 112),Z3732⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5628 u96 96) u109 109) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1764,Z6796,Z1764,Z1764⟩,Z2827,(R Z4524 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4648 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u84 84),(R (R Z5633 u96 96) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u99 Z1802 99),Z6806,(R u99 Z1802 99),(R u99 Z1802 99)⟩,Z2837⟩,⟨⟨Z271,(R (R Z4853 u12 12) u76 76),Z271,Z271⟩,⟨(R Z1128 u118 118),(R (R Z5834 u109 109) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z7179,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z476,Z5048,Z476,Z476⟩,⟨Z1328,Z6196,Z1328,Z1328⟩,⟨Z2183,(R Z7695 u116 116),Z2183,Z2183⟩,Z3446⟩,⟨⟨Z703,(R (R Z5481 u109 109) u112 112),Z703,Z703⟩,⟨Z1566,Z6504,Z1566,Z1566⟩,(R Z2453 u109 109),Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4748 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R Z5665 u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1836,Z6860,Z1836,Z1836⟩,(R Z2873 u117 117)⟩,⟨⟨(R u71 Z324 71),(R (R Z4875 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7298,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z519,(R (R Z5243 u96 96) u117 117),Z519,Z519⟩,⟨Z1381,Z6284,Z1381,Z1381⟩,⟨(R Z2238 u123 123),(R Z7792 u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3517⟩,⟨⟨(R u71 Z740 71),(R Z5518 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u96 96),Z6592,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2542 121),Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4798 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z5738,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1874,Z6928,Z1874,Z1874⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1200 20),Z6032,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2068,Z7491,Z2068,Z2068⟩,Z3325⟩,⟨⟨Z623,(R Z5351 u96 96),Z623,Z623⟩,⟨Z1424,Z6356,Z1424,Z1424⟩,Z2271,Z3611⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5565 u109 109),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6708,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2620,Z3881⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z4832 u12 12) u76 76) u96 96),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1076,(R Z5790 u109 109),Z1076,Z1076⟩,⟨Z1928,Z7058,Z1928,Z1928⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z4966 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z6112,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z7586 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5430,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1496,Z6432,Z1496,Z1496⟩,Z2401,Z3692⟩,⟨⟨Z864,(R (R Z5601 u96 96) u112 112),Z864,Z864⟩,⟨Z1750,Z6766,Z1750,Z1750⟩,Z2680,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4736 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R (R Z5637 u96 96) u112 112),Z943,Z943⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6813,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2848⟩,⟨⟨Z295,(R (R Z4859 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5841 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z7217,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨⟨Z486,Z5056,Z486,Z486⟩,⟨Z1340,Z6224,Z1340,Z1340⟩,⟨Z2188,(R Z7725 u116 116),Z2188,Z2188⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R Z5492 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,Z6524,Z1578,Z1578⟩,(R u64 Z2462 64),Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),Z5678,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u99 Z1846 99),Z6874,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2878⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5976,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,(R Z7375 u116 116),Z2031,Z2031⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z538,(R (R Z5288 u109 109) u117 117),Z538,Z538⟩,⟨(R Z1391 u123 123),Z6300,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2245,Z7809,Z2245,Z2245⟩,Z3524⟩,⟨⟨(R u71 Z748 71),Z5531,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z6628,Z1614,Z1614⟩,Z2560,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4811 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5745,Z1032,Z1032⟩,⟨Z1885,Z6942,Z1885,Z1885⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z363 71),(R Z4924 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6048,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2078 u112 112),Z7512,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3352⟩,⟨⟨Z631,(R Z5402 u112 112),Z631,Z631⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6380,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R (R Z2291 u76 76) u112 112),Z3635⟩,⟨⟨Z811,Z5580,Z811,Z811⟩,⟨Z1724,Z6716,Z1724,Z1724⟩,(R u99 Z2655 99),(R (R (R Z4000 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5798 u112 112) u117 117),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z7071,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z422 65),(R Z4975 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6128,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z7592,Z2151,Z2151⟩,Z3415⟩,⟨⟨Z685,(R (R Z5436 u96 96) u112 112),Z685,Z685⟩,⟨(R u126 Z1533 126),Z6452,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2413,Z3710⟩,⟨⟨Z882,(R Z5615 u96 96),Z882,Z882⟩,⟨Z1757,Z6779,Z1757,Z1757⟩,(R u20 Z2685 20),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4740 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5643 u96 96) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1818,Z6829,Z1818,Z1818⟩,Z2856⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5848 u112 112) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z7254,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z490 u76 76),(R Z5222 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1349,Z6240,Z1349,Z1349⟩,⟨(R u99 Z2217 99),Z7740,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R Z5503 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1592,Z6548,Z1592,Z1592⟩,Z2472,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z984 20),(R Z5691 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u99 Z1853 99),(R Z6881 u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2888⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4885 u12 12) u76 76) u112 112) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5992,Z1184,Z1184⟩,⟨Z2047,Z7398,Z2047,Z2047⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5301,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1395,Z6316,Z1395,Z1395⟩,⟨Z2254,(R Z7815 u116 116),Z2254,Z2254⟩,Z3563⟩,⟨⟨Z758,Z5539,Z758,Z758⟩,⟨Z1659,(R Z6668 u116 116),Z1659,Z1659⟩,(R (R Z2585 u54 54) u58 58),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z5758,Z1047,Z1047⟩,⟨Z1895,(R Z6990 u116 116),Z1895,Z1895⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z367 71),Z4936,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6068,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2083,Z7540,Z2083,Z2083⟩,Z3372⟩,⟨⟨(R Z650 u109 109),Z5419,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6396 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2316 u46 46) u61 61),Z3663⟩,⟨⟨(R u65 Z843 65),Z5586,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6732,Z1735,Z1735⟩,Z2668,Z4197⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4840 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5809,Z1105,Z1105⟩,⟨Z1957,Z7082,Z1957,Z1957⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R Z4988 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6160,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7596,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨Z692,Z5453,Z692,Z692⟩,⟨(R u126 Z1545 126),Z6472,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2427,Z3725⟩,⟨⟨Z908,(R (R Z5621 u96 96) u117 117),Z908,Z908⟩,⟨Z1761,Z6793,Z1761,Z1761⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4453 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z972 20),(R (R Z5649 u96 96) u117 117),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1832,(R Z6854 u116 116),Z1832,Z1832⟩,Z2860⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5852 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z7289,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z514 u12 12),(R Z5231 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,Z6256,Z1372,Z1372⟩,⟨(R u99 Z2226 99),Z7755,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3503⟩,⟨⟨(R u7 Z725 7),(R Z5509 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,Z6572,Z1598,Z1598⟩,(R u57 Z2512 57),Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4794 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z988 20),(R (R Z5725 u109 109) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1862,Z6897,Z1862,Z1862⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4889 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1194 20),Z6016,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2055,(R Z7421 u116 116),Z2055,Z2055⟩,Z3321⟩,⟨⟨Z615,Z5325,Z615,Z615⟩,⟨(R u20 Z1405 20),Z6340,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2266 u12 12),Z7845,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3570⟩,⟨⟨(R Z780 u12 12),Z5558,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z6688,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2608 u116 116) u118 118),Z3861⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4828 u12 12) u76 76) u96 96),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R Z5772 u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),Z7012,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R (R u121 Z2964 121) u123 123)⟩,⟨⟨Z386,(R Z4958 u109 109),Z386,Z386⟩,⟨(R u57 Z1242 57),(R Z6096 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z7572,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3380⟩,⟨⟨Z654,Z5426,Z654,Z654⟩,⟨Z1485,Z6410,Z1485,Z1485⟩,(R u126 Z2391 126),Z3677⟩,⟨⟨(R u65 Z851 65),(R Z5595 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6737,Z1743,Z1743⟩,Z2672,Z4308⟩⟩,⟨⟨⟨Z267,(R (R Z4847 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1124 u118 118),(R (R Z5822 u109 109) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,(R Z7105 u116 116),Z1968,Z1968⟩,(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z461 u12 12),(R (R Z5032 u109 109) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1316,Z6180,Z1316,Z1316⟩,⟨Z2171,(R Z7630 u116 116),Z2171,Z2171⟩,Z3430⟩,⟨⟨Z699,Z5463,Z699,Z699⟩,⟨Z1555,(R Z6488 u116 116),Z1555,Z1555⟩,(R (R Z2449 u109 109) u112 112),Z3733⟩,⟨⟨(R Z912 u84 84),(R (R Z5629 u96 96) u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u99 Z1794 99),Z6797,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2828,(R Z4528 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4668 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R (R Z5634 u96 96) u112 112) u117 117),Z917,Z917⟩,⟨(R u99 Z1805 99),Z6807,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2839⟩,⟨⟨Z287,(R (R (R Z4855 u12 12) u76 76) u117 117),Z287,Z287⟩,⟨Z1129,(R Z5836 u109 109),Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z7193,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3198 126)⟩,⟨⟨Z483,Z5050,Z483,Z483⟩,⟨Z1336,Z6200,Z1336,Z1336⟩,⟨Z2185,(R Z7703 u116 116),Z2185,Z2185⟩,Z3447⟩,⟨⟨Z704,(R Z5483 u109 109),Z704,Z704⟩,⟨Z1569,Z6512,Z1569,Z1569⟩,Z2459,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4749 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z977 20),Z5666,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1837,(R Z6861 u116 116),Z1837,Z1837⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4876 u12 12) u76 76) u109 109) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5964,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7303,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z531,(R Z5245 u96 96),Z531,Z531⟩,⟨Z1384,(R Z6288 u116 116),Z1384,Z1384⟩,⟨Z2242,Z7803,Z2242,Z2242⟩,Z3519⟩,⟨⟨(R u71 Z742 71),(R Z5519 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u96 96),(R Z6596 u116 116),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2547 121),Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4799 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5740,Z1023,Z1023⟩,⟨Z1876,Z6932,Z1876,Z1876⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1206,Z6036,Z1206,Z1206⟩,⟨Z2072,Z7496,Z2072,Z2072⟩,Z3326⟩,⟨⟨Z624,Z5371,Z624,Z624⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6360,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2276,Z3613⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5571 u112 112),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u65 Z1704 65),(R Z6712 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2634 u35 35),Z3898⟩⟩,⟨⟨⟨Z194,(R (R (R Z4833 u12 12) u76 76) u96 96),Z194,Z194⟩,⟨Z1077,(R (R Z5792 u109 109) u117 117),Z1077,Z1077⟩,⟨Z1931,Z7064,Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z415 65),Z4968,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z6116,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2131 u109 109),Z7588,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3388⟩,⟨⟨Z679,(R Z5431 u96 96),Z679,Z679⟩,⟨Z1497,Z6440,Z1497,Z1497⟩,Z2402,Z3694⟩,⟨⟨(R u20 Z875 20),(R (R Z5604 u96 96) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1752,Z6771,Z1752,Z1752⟩,(R u20 Z2681 20),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4737 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z5638 u96 96),Z958,Z958⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6815,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2849⟩,⟨⟨Z296,(R (R (R Z4861 u12 12) u76 76) u112 112),Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R Z5843 u112 112) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z7224,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3211⟩,⟨⟨(R Z487 u76 76),Z5206,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1341,(R Z6228 u116 116),Z1341,Z1341⟩,⟨Z2189,Z7727,Z2189,Z2189⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R Z5493 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,(R Z6528 u116 116),Z1579,Z1579⟩,Z2463,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z981 20),(R (R Z5683 u109 109) u117 117),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u99 Z1848 99),Z6875,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2884⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5980,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R Z7390 u116 116),Z2041,Z2041⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5294 u112 112) u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1392 u123 123),Z6304,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2248,(R Z7810 u116 116),Z2248,Z2248⟩,Z3525⟩,⟨⟨(R u71 Z749 71),(R Z5534 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u64 Z1615 64),Z6656,(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2576,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4812 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5750,Z1038,Z1038⟩,⟨Z1888,Z6960,Z1888,Z1888⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z364 71),Z4926,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6052,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2080 u112 112),(R Z7520 u116 116),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3353⟩,⟨⟨Z646,Z5406,Z646,Z646⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6384,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R (R Z2293 u76 76) u112 112),Z3637⟩,⟨⟨(R u1 Z817 1),(R Z5581 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z6718,Z1726,Z1726⟩,(R u99 Z2658 99),(R (R (R Z4021 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5799 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7072,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4983 u96 96) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7593,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3417⟩,⟨⟨Z686,(R (R Z5439 u96 96) u117 117),Z686,Z686⟩,⟨(R u126 Z1535 126),Z6456,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2415,Z3712⟩,⟨⟨Z895,(R Z5616 u96 96),Z895,Z895⟩,⟨Z1758,Z6780,Z1758,Z1758⟩,Z2735,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4741 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5645 u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1829,Z6830,Z1829,Z1829⟩,Z2857⟩,⟨⟨(R u7 Z315 7),(R (R Z4865 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5849 u112 112) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z7261,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231⟩,⟨⟨Z491,Z5223,Z491,Z491⟩,⟨Z1358,Z6244,Z1358,Z1358⟩,⟨(R u99 Z2220 99),Z7742,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),(R Z5505 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,Z6560,Z1594,Z1594⟩,(R u64 Z2474 64),Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4781 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z985 20),(R Z5692 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1855,Z6887,Z1855,Z1855⟩,Z2897⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1187 20),Z5996,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2052,(R Z7409 u116 116),Z2052,Z2052⟩,Z3318⟩,⟨⟨Z599,Z5304,Z599,Z599⟩,⟨(R u20 Z1396 20),Z6320,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2256,Z7834,Z2256,Z2256⟩,Z3566⟩,⟨⟨Z761,Z5541,Z761,Z761⟩,⟨(R u1 Z1666 1),Z6672,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2586 u54 54) u58 58),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4825 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5759,Z1049,Z1049⟩,⟨Z1897,Z6993,Z1897,Z1897⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),Z4952,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6080,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u57 Z2086 57),(R Z7559 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R Z651 u109 109),Z5420,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6400,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2318 u46 46) u61 61),Z3666⟩,⟨⟨(R u65 Z845 65),(R Z5587 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z6733,Z1736,Z1736⟩,Z2669,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5816,Z1108,Z1108⟩,⟨Z1961,(R Z7093 u116 116),Z1961,Z1961⟩,(R u64 Z3088 64)⟩,⟨⟨Z436,(R Z4989 u96 96),Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),Z6168,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2163,Z7602,Z2163,Z2163⟩,Z3425⟩,⟨⟨Z693,(R Z5456 u109 109),Z693,Z693⟩,⟨(R u126 Z1546 126),Z6476,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2444,Z3727⟩,⟨⟨Z909,(R Z5623 u96 96),Z909,Z909⟩,⟨Z1762,Z6794,Z1762,Z1762⟩,Z2825,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4745 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),(R Z5650 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1833,Z6857,Z1833,Z1833⟩,Z2868⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5858 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7293,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z515 u12 12),Z5234,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,Z6260,Z1373,Z1373⟩,⟨Z2228,(R Z7757 u116 116),Z2228,Z2228⟩,Z3505⟩,⟨⟨(R u71 Z733 71),(R (R Z5513 u96 96) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u96 96),Z6580,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u57 Z2518 57),Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),(R Z5731 u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1870 u116 116),Z6918,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1195 20),Z6020,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2056,(R Z7442 u116 116),Z2056,Z2056⟩,Z3322⟩,⟨⟨Z618,(R (R Z5345 u96 96) u112 112),Z618,Z618⟩,⟨Z1407,(R Z6344 u116 116),Z1407,Z1407⟩,⟨(R Z2267 u12 12),(R Z7846 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3589⟩,⟨⟨Z782,(R (R Z5559 u109 109) u112 112),Z782,Z782⟩,⟨(R u65 Z1695 65),Z6692,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2611 u118 118),Z3866⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4829 u12 12) u76 76) u96 96),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1073 u117 117),(R Z5773 u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7031,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z387,(R Z4962 u117 117),Z387,Z387⟩,⟨(R u121 Z1265 121),Z6100,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z7576 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨Z657,(R Z5427 u117 117),Z657,Z657⟩,⟨Z1487,Z6412,Z1487,Z1487⟩,(R u126 Z2393 126),Z3689⟩,⟨⟨(R u65 Z853 65),(R Z5596 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z6746 u116 116),Z1744,Z1744⟩,(R u20 Z2675 20),Z4313⟩⟩,⟨⟨⟨Z268,(R (R Z4849 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1125 u118 118),(R Z5829 u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),(R Z7126 u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z462 u12 12),(R Z5035 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1317,Z6184,Z1317,Z1317⟩,⟨Z2173,Z7654,Z2173,Z2173⟩,Z3441⟩,⟨⟨Z700,Z5471,Z700,Z700⟩,⟨Z1557,Z6492,Z1557,Z1557⟩,(R (R Z2450 u109 109) u112 112),Z3737⟩,⟨⟨(R Z913 u84 84),(R (R Z5630 u96 96) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1796 99),Z6801,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2830,(R Z4592 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30482 ok30482)
