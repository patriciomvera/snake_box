import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s37998 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026922976333217799) (lf 7231952432688632627242) (lf 155653)) (node (lf 10847144907794593103878) (lf 981883683269722164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 1130494775867523092) (lf 127008023109831) (lf 127008023109831)) (node (lf 679987) (lf 666609716033650700) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 7896125303430559924288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 1103483074781839396) (lf 7449731147) (lf 7449731147)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 12013756563) (lf 8855247889082935050268) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 9150666034429723279432) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619183690) (lf 138001997496390) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211591) (lf 828744798566613014) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 8486367059599694495788) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 1117018060370149476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7047274597) (lf 74772159660040) (lf 7047274597) (lf 7047274597)) (node (lf 810733704162213916) (lf 93463857414176) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1597575) (lf 1035933474257109003) (lf 7453367412465659838520) (lf 1597575)) (node (lf 7046897701) (lf 8412580091001303466042) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 134700240994326) (lf 57729796874249) (lf 57729796874249)) (node (lf 1728691) (lf 765688905285763084) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 119855223881739) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 8412679173491640680512) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1130512369261789222) (lf 5839167571) (lf 5839167571)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389))) (node (node (lf 954848892909928580) (lf 8486403079600620503068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259543) (lf 9150666036628746534988) (lf 12819259543) (lf 12819259543)) (node (lf 14698602655) (lf 6272523563778688778248) (lf 14698602655) (lf 14698602655)) (node (lf 3244369) (lf 7305703369191469744150) (lf 3244369) (lf 3244369))) (node (node (lf 4228128799) (lf 954857687458938924) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1130485978969063432) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 7010510420318724866056) (lf 8121032777) (lf 8121032777)) (node (lf 1116978478823964700) (lf 107757508788256) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630683653) (lf 1026930675263766600) (lf 909834882237677636) (lf 4630683653)) (node (lf 102816082665643) (lf 8855392020763685584954) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 137999044313114) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023655) (lf 7305658327697637818380) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 1035933474525855808) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531270608053633044) (lf 1130534359763107882) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195179) (lf 7231889370199221420052) (lf 3195179) (lf 3195179))) (node (node (lf 3825475607) (lf 9150548916650155622428) (lf 3825475607) (lf 3825475607)) (node (lf 8120639541) (lf 9150666041026793046100) (lf 8120639541) (lf 8120639541)) (node (lf 13134550210374361710628) (lf 7453151213295266594824) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539291) (lf 738675003700281370) (lf 3539291) (lf 3539291))) (node (node (lf 2886000675) (lf 9150666019036560490540) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 1130512367248523272) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856929871) (lf 7231952413996934955016) (lf 62129856929871) (lf 62129856929871)) (node (lf 1080958477897957420) (lf 6494019616045590200356) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1237127) (lf 112157300195339) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 1080966172667363386) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 138000118136864) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1040449) (lf 7453340366678639755276) (lf 1040449) (lf 1040449))) (node (node (lf 5436088337) (lf 131949851967499) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 9150548940839411433544) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 134702523088952) (lf 16577650887) (lf 16577650887)) (node (lf 3473717) (lf 882786896194338836) (lf 3473717) (lf 3473717))) (node (node (lf 85232590957989897410068490) (lf 1116978477951549468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 8855473103149164445786) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143526599) (lf 8781325793804024987656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3482023) (lf 7305676349792728727578) (lf 3482023) (lf 3482023))) (node (node (lf 6778429477) (lf 9150485879449511854132) (lf 6778429477) (lf 6778429477)) (node (lf 7822338331541218279556) (lf 1130500272888872972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584211025) (lf 909801896888844296) (lf 7584211025) (lf 7584211025)) (node (lf 98963160465419) (lf 765703203097755686) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 286739) (lf 1080966174479351866) (lf 8781478934883053535274) (lf 286739)) (node (lf 3288653861) (lf 1026919679543509044) (lf 3288653861) (lf 3288653861)) (node (lf 8486466157489772093574) (lf 1130504671472320532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007267) (lf 7453160222693544607756) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1117010364661170262) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 8855355995265201438784) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130512369127571492) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 738671705165398036) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 7527109337371195686940) (lf 3557007381) (lf 3557007381)) (node (lf 1098977826827436180) (lf 9150539935839179931724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 138002265931850) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408201) (lf 82468741054486) (lf 3408201) (lf 3408201))) (node (node (lf 1279039888305635348) (lf 7527172396562072010796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592305) (lf 9150666050922397696102) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755017) (lf 6493992579054663139336) (lf 66527500755017) (lf 66527500755017)) (node (lf 864776899690758172) (lf 96762392346656) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1335443) (lf 1080969471201902603) (lf 7453376419664914595896) (lf 1335443)) (node (lf 7046832137) (lf 9150449853951027707962) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 1130494776001740822) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007253) (lf 891789696731185164) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 1080989263955099748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 963875881829974080) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 137999850209318) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 7010501419716539875348) (lf 3178785) (lf 3178785))) (node (node (lf 954862087519248516) (lf 8486421093999130017820) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855785096216887446) (lf 963886876946251860) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 7181475939) (lf 630578719991365640) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7231952421693516349462) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 8855419034664868462636) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1103472077786349576) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 8781397851398063046664) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 837764092583575559) (lf 108858631045152) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 13221568645) (lf 1035937874786959432) (lf 1071965570348154950) (lf 13221568645)) (node (lf 783720904639398026) (lf 9150548933142830039098) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410282221763) (lf 1130500273828397082) (lf 120410282221763) (lf 120410282221763)) (node (lf 1693419988264484920) (lf 765688907835981836) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1695903) (lf 126453166358630) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880044) (lf 1080969471202246720) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 117112149942421) (lf 1130514568956166192) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375405) (lf 7453277320681902964756) (lf 3375405) (lf 3375405))) (node (node (lf 3825377289) (lf 981870489130188828) (lf 3825377289) (lf 3825377289)) (node (lf 12953526453) (lf 981902374967394390) (lf 12953526453) (lf 12953526453)) (node (lf 125909316706469) (lf 5682272789415183171592) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 891797393312579610) (lf 3391845) (lf 3391845))) (node (node (lf 11476967587) (lf 837768493851426868) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 134699302060040) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 828737105206640648) (lf 69826438324327) (lf 69826438324327)) (node (lf 94566456066059) (lf 7010555471708161441828) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 598025) (lf 1117004865827602439) (lf 598025) (lf 598025)) (node (lf 130304007577771) (lf 1080966173606936634) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 138001460477984) (lf 130305886871693) (lf 130305886871693)) (node (lf 3187075) (lf 675621310113693716) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 136347898544139) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 981894678385999944) (lf 12550824099) (lf 12550824099)) (node (lf 16577650887) (lf 1130534360702631992) (lf 16577650887) (lf 16577650887)) (node (lf 3391803) (lf 909808493958610964) (lf 3391803) (lf 3391803))) (node (node (lf 102814874558611) (lf 7896017206044386557996) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 1117012562409242714) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805726941351) (lf 6272586614173472079880) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408249) (lf 828747000811290650) (lf 3408249) (lf 3408249))) (node (node (lf 125906229436579) (lf 918833288486420532) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 1130512367516958732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7583965233) (lf 5534689831825006821388) (lf 7583965233) (lf 7583965233)) (node (lf 1116991671687872523) (lf 7010591501604692099110) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 1106053) (lf 102263910547514) (lf 828759093828583472) (lf 1106053)) (node (lf 3825606695) (lf 98964503085108) (lf 3825606695) (lf 3825606695)) (node (lf 57729259987013) (lf 1130512368053829652) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 1035947770391609434) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 8043735284817523802176) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1130534359360454692) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227927) (lf 828743699054985236) (lf 3227927) (lf 3227927))) (node (node (lf 99516339626131) (lf 8855274910680699322396) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416606359) (lf 9150566957436944203852) (lf 12416606359) (lf 12416606359)) (node (lf 120410684874907) (lf 16845176912) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363))) (node (node (lf 86321998758028) (lf 900814491930394668) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 131949851967594) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129454227529) (lf 7305649318299359805448) (lf 62129454227529) (lf 62129454227529)) (node (lf 963856091493089308) (lf 909828284765110304) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1089541) (lf 1116998270033264704) (lf 909828285167910968) (lf 1089541)) (node (lf 10920940896786848186376) (lf 900822188511789114) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1663051) (lf 1130504671606538262) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 6493992581253686394892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1117018059967332363) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 8855419045659984740416) (lf 4362477613) (lf 4362477613)) (node (lf 14430134467) (lf 1130504672948715562) (lf 14430134467) (lf 14430134467)) (node (lf 3326241) (lf 8781388850795878055956) (lf 3326241) (lf 3326241))) (node (node (lf 10671546515) (lf 8043735265026314502172) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287171734) (lf 1026937271729553492) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15369789603) (lf 6051198663690790535176) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 882787995705966614) (lf 3539285) (lf 3539285))) (node (node (lf 1302679) (lf 1026915281496997932) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 1130496974085505032) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 7453250292487068925960) (lf 16175177901) (lf 16175177901)) (node (lf 981879286095626284) (lf 6979977248) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 11074183301) (lf 1080973869248479243) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 1130512368456482842) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056379) (lf 7453277316283856453644) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 136348770959466) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1080969472141819968) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 138000521297968) (lf 65426780905495) (lf 65426780905495)) (node (lf 3506477) (lf 7305739396888977145876) (lf 3506477) (lf 3506477))) (node (node (lf 32437673631771) (lf 1035913683316555804) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1035945570495938646) (lf 1531963) (lf 1531963)) (node (lf 1099004218327990436) (lf 6493929528659879837704) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539301) (lf 6493992588950267789338) (lf 3539301) (lf 3539301))) (node (node (lf 12013854883) (lf 7822284277342989189172) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 1130484879725854732) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957436235982) (lf 7305793433487435923464) (lf 131957436235982) (lf 131957436235982)) (node (lf 900818890849321012) (lf 7231952429390097743908) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 109960357789828) (lf 112159246762060) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390243469) (lf 7896107289032050409536) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131049612) (lf 16844980256) (lf 129756131049612) (lf 129756131049612)) (node (lf 3318163) (lf 6789077440436839301140) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869924) (lf 1026930674659786824) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 2040023) (lf 134702925938750) (lf 2040023) (lf 2040023)) (node (lf 3277119) (lf 693636808134836246) (lf 3277119) (lf 3277119))) (node (node (lf 120409073901723) (lf 7084387488397454164012) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719620923834398) (lf 1117012562812010586) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1108016365720846502) (lf 693629114774667272) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539321) (lf 828752495148040224) (lf 3539321) (lf 3539321))) (node (node (lf 125906229436549) (lf 954862084163272756) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1130534357749841932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507124990128) (lf 6124985642184786214924) (lf 132507124990128) (lf 132507124990128)) (node (lf 98965375664180) (lf 828753596270444582) (lf 98965375664180) (lf 98965375664180))))) (node (node (node (node (lf 1597573) (lf 954868679756480523) (lf 891809490222497840) (lf 1597573)) (node (lf 7046897703) (lf 7379562422871689527354) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 134700107366420) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056403) (lf 7453178237092054122508) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 1117012562409111559) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8855392024062220468288) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 1103483074916057126) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162395) (lf 909808493555613716) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670533) (lf 864776897476165660) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416508055) (lf 9150621000632472748108) (lf 12416508055) (lf 12416508055)) (node (lf 1794207) (lf 5460866824533992112136) (lf 1794207) (lf 1794207)) (node (lf 3490125) (lf 6789149499130388987926) (lf 3490125) (lf 3490125))) (node (node (lf 10537304204) (lf 9150503889449974857772) (lf 10537304204) (lf 10537304204)) (node (lf 12953518256) (lf 1130480481410842632) (lf 12953518256) (lf 12953518256)) (node (lf 7047258185) (lf 8781388844198808289288) (lf 7047258185) (lf 7047258185)) (node (lf 85771235967004) (lf 104458973855776) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 4630585349) (lf 918844280247222283) (lf 1071957873766760504) (lf 4630585349)) (node (lf 58827831861283) (lf 918836585679126586) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979639883) (lf 137998776270870) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 6272640659568023879692) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 125353654730852) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 1026926275271098432) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1130514568553513002) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3375401) (lf 7305658332095684329492) (lf 3375401) (lf 3375401))) (node (node (lf 2214780949) (lf 8855392004271011168284) (lf 2214780949) (lf 2214780949)) (node (lf 4362543157) (lf 1035944470984310868) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 6789068426640514777096) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 909809593470238742) (lf 3391835) (lf 3391835))) (node (node (lf 10625612834976808796176) (lf 1035922480751755308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 1130504670667014152) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 7010555456314998652936) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1035922481624170540) (lf 6494001601647080685604) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 188423) (lf 981896878281670732) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1035930175990972474) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1130534358689366042) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735103) (lf 828739302619283468) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214731785) (lf 1117024658043895920) (lf 2214731785) (lf 2214731785)) (node (lf 3959840787) (lf 918844283602698312) (lf 3959840787) (lf 3959840787)) (node (lf 14430134423) (lf 1103490772705525816) (lf 14430134423) (lf 14430134423)) (node (lf 3326257) (lf 7231979442191768993812) (lf 3326257) (lf 3326257))) (node (node (lf 50031738740763) (lf 1116978477548781596) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 1117010363788755030) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029942616135) (lf 7305586267904576503816) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457387) (lf 7453232287984164061210) (lf 3457387) (lf 3457387))) (node (node (lf 8338730055520019054755) (lf 864790091615698996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 1130493675819008012) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407076245678) (lf 7453376393276635529224) (lf 131407076245678) (lf 131407076245678)) (node (lf 981883684142137396) (lf 882795693897973796) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 106507) (lf 116555346771979) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 8855337980866691924032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1130494776941264932) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 6051225691885624573972) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 8043591149838238384156) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112755220) (lf 1035937873914544200) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16711852233) (lf 138001863278660) (lf 16711852233) (lf 16711852233)) (node (lf 3178821) (lf 693636811356061718) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539944263818) (lf 837764097147093036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 1117018059967381604) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 792708304429383688) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 828753594659684384) (lf 3359103) (lf 3359103))) (node (node (lf 1026919682161262724) (lf 8043744285419708792884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007083520195) (lf 134700106776596) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931)) (node (lf 954865384912748602) (lf 1071947978162110502) (lf 954865384912748602) (lf 954865384912748602)))))) (node (node (node (node (node (lf 286725) (lf 1026922978950807610) (lf 7453313361573549899818) (lf 286725)) (node (lf 15503515811) (lf 1026919678201331764) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1130496974890811412) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1666396739890462770) (lf 666609717644263436) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269899) (lf 116557293273172) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8043699256020504772672) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1130504672546062372) (lf 7449731143) (lf 7449731143)) (node (lf 3326221) (lf 7453178241490100633620) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 9150395794262824747036) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 1080973870188331080) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 190221619183642) (lf 134703462809670) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227975) (lf 855766396733489174) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 8855301941074556616748) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1080990361923174502) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 74773770272776) (lf 66528037642343) (lf 66528037642343)) (node (lf 837755301926486044) (lf 1071950177184858144) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1204363) (lf 1035933476740448320) (lf 882806687403638840) (lf 1204363)) (node (lf 7046733833) (lf 8486367067296275890234) (lf 7046733833) (lf 7046733833)) (node (lf 12101532526851584983048) (lf 137998775877654) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9224480056518695862450) (lf 792710503452639244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552966797) (lf 119856096591962) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 963875880487796800) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1130514568285077542) (lf 6107603027) (lf 6107603027)) (node (lf 3440925) (lf 6272631656766815633428) (lf 3440925) (lf 3440925))) (node (node (lf 954862087519248530) (lf 9150485866255372320796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12013854871) (lf 1080976069211586636) (lf 12013854871) (lf 12013854871)) (node (lf 119861130412190) (lf 6493884492663606050824) (lf 119861130412190) (lf 119861130412190)) (node (lf 3293521) (lf 792716003158392854) (lf 3293521) (lf 3293521))) (node (node (lf 2080595991) (lf 8855401020266358947884) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1130488177992351752) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967695388) (lf 107759119400992) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 9463472261) (lf 1026930672914726923) (lf 107759119499332) (lf 9463472261)) (node (lf 102815948431523) (lf 9150539925943575281722) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 1130493676758532122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023639) (lf 7453232280287582666764) (lf 2023639) (lf 2023639))) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 8855473088855513284672) (lf 132503030833297) (lf 132503030833297)) (node (lf 186922681532436) (lf 1130507971886301232) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260715) (lf 7453250299084138692628) (lf 3260715) (lf 3260715))) (node (node (lf 3825393673) (lf 8486484144393913319452) (lf 3825393673) (lf 3825393673)) (node (lf 532537) (lf 1080980467258097748) (lf 532537) (lf 532537)) (node (lf 1603336999258325028) (lf 666607517010395144) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 747682203089240090) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 1080958477025542188) (lf 3422871587) (lf 3422871587)) (node (lf 97926681079912863791333380) (lf 1130514566271811592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574823) (lf 7305739390291907379208) (lf 69826572574823) (lf 69826572574823)) (node (lf 1116987273641295883) (lf 7453250307880231714852) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1368199) (lf 112159515033676) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 1116994970223198266) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 138000520839200) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991345) (lf 855760901994168332) (lf 991345) (lf 991345))) (node (node (lf 5436219409) (lf 131950724497520) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 963880279876485192) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 138001057972280) (lf 14430036119) (lf 14430036119)) (node (lf 3506485) (lf 882786897804951572) (lf 3506485) (lf 3506485))) (node (node (lf 87421711769747) (lf 7084360466799689891884) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078634) (lf 9150621008329054142554) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407143526567) (lf 693629111553441800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 7453250302382673575962) (lf 3359091) (lf 3359091))) (node (node (lf 55528894341157) (lf 900818889976905780) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1103483073171226636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584210993) (lf 909801898499457032) (lf 7584210993) (lf 7584210993)) (node (lf 98965375500340) (lf 6789194543922755797030) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 548883) (lf 1116994970222805003) (lf 909820590197129258) (lf 548883)) (node (lf 3825524773) (lf 9150620987438333214772) (lf 3825524773) (lf 3825524773)) (node (lf 8486466157489704943750) (lf 1130507970007253012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007251) (lf 675616915288408076) (lf 2007251) (lf 2007251))) (node (node (lf 24740957888517) (lf 117656804900950) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449485359) (lf 9150503900445091135552) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 1130514568150859812) (lf 1695943) (lf 1695943)) (node (lf 3260687) (lf 747678904554356756) (lf 3260687) (lf 3260687))) (node (node (lf 5704491029) (lf 7822257242551085383708) (lf 5704491029) (lf 5704491029)) (node (lf 1098979476296204436) (lf 954875279644983372) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698569931) (lf 138002266128458) (lf 14698569931) (lf 14698569931)) (node (lf 3457353) (lf 82470351667222) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305635340) (lf 900814490588217388) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35737953509409) (lf 1080990362862747750) (lf 35737953509409) (lf 35737953509409)) (node (lf 8121032807) (lf 6789140484234552836104) (lf 8121032807) (lf 8121032807)) (node (lf 900805696709787676) (lf 96764002959392) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1597587) (lf 1080969473014235200) (lf 891813886658396216) (lf 1597587)) (node (lf 7046897673) (lf 864793391492759610) (lf 7046897673) (lf 7046897673)) (node (lf 13490512009) (lf 1130496975025029142) (lf 13490512009) (lf 13490512009)) (node (lf 2007221) (lf 909804095509102604) (lf 2007221) (lf 2007221))) (node (node (lf 7527046286980976582794) (lf 1080989262411497483) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 8412697187890150195264) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130534359494672422) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 7231862348601457147924) (lf 3211553) (lf 3211553))) (node (node (lf 1237015) (lf 918820093004709916) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 9150566961834990714964) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 828744801788035094) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 9150566939844758159404) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1130493675550572552) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 6494019600652427411464) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 837764098019508268) (lf 1071965570347876384) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 10000375941) (lf 109958276907019) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 8486484160886587736122) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300482) (lf 1130504671874973722) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712130745) (lf 765688909446594572) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695919) (lf 131948912394251) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 1116998268758081600) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295802005) (lf 134701986218032) (lf 14295802005) (lf 14295802005)) (node (lf 3391789) (lf 792714903646765076) (lf 3391789) (lf 3391789))) (node (node (lf 3825475593) (lf 1026906484061798428) (lf 3825475593) (lf 3825475593)) (node (lf 16711622837) (lf 9150611998930776129622) (lf 16711622837) (lf 16711622837)) (node (lf 130307497435301) (lf 675614713043927048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424613) (lf 909811792090497050) (lf 3424613) (lf 3424613))) (node (node (lf 12013838499) (lf 8855274923874838855732) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 137997836943368) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324303) (lf 7453340364479616499720) (lf 69826438324303) (lf 69826438324303)) (node (lf 94567329153068) (lf 7305703376888051138596) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 79174032212100) (lf 1117004866834595916) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 1116994970625966138) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 138001863180320) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 6051207677487115059220) (lf 3195139) (lf 3195139))) (node (node (lf 96766755176584) (lf 136348771008632) (lf 96766755176584) (lf 96766755176584)) (node (lf 12550824083) (lf 8486529204579442917448) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 1130512370872401982) (lf 14430036119) (lf 14430036119)) (node (lf 3440955) (lf 8781559987581718446100) (lf 3440955) (lf 3440955))) (node (node (lf 120407060603027) (lf 8855247897879028072492) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 119855224012890) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 6789095448238279049224) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 747687700647411744) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 8043735278220454035508) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1130514566540247052) (lf 1630279) (lf 1630279)) (node (lf 132507192107185) (lf 5682263784414951669772) (lf 132507192107185) (lf 132507192107185)) (node (lf 1116991672963498036) (lf 7231952430489609371686) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1138821) (lf 900825487650652224) (lf 828759095439196208) (lf 1138821)) (node (lf 3288653833) (lf 9150666023434607001652) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 1130514567077117972) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 119853881704459) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8412670166292385923136) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220488) (lf 1130496976098770982) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 3277079) (lf 855765297221861396) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670547) (lf 9150422815860589019164) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819308711) (lf 981896877409255500) (lf 12819308711) (lf 12819308711)) (node (lf 1126020317460381850) (lf 138004682096720) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342667) (lf 6789140491931134230550) (lf 3342667) (lf 3342667))) (node (node (lf 10537353364) (lf 8412634126500250615852) (lf 10537353364) (lf 10537353364)) (node (lf 12953567416) (lf 136347898544234) (lf 12953567416) (lf 12953567416)) (node (lf 7584161893) (lf 7453223270889304653832) (lf 7584161893) (lf 7584161893)) (node (lf 981870490002604060) (lf 101160438923296) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 872488965) (lf 105562176995392) (lf 909828286778523704) (lf 872488965)) (node (lf 1400875) (lf 7822338323837052616762) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 1130507970141470742) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 7231862344203410636812) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 1117018061242564708) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 9150566950839874437184) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1130507971483648042) (lf 14430134419) (lf 14430134419)) (node (lf 3227943) (lf 6272640663966070390804) (lf 3227943) (lf 3227943))) (node (node (lf 14429642899) (lf 8412670146501176623132) (lf 14429642899) (lf 14429642899)) (node (lf 1107989973884518550) (lf 1035944469642133588) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15504007363) (lf 6124985639985762959368) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 882787997316579350) (lf 3359063) (lf 3359063))) (node (node (lf 1564831) (lf 1035922479409578028) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 765686710423339016) (lf 15906676941) (lf 15906676941)) (node (lf 1026915279751708683) (lf 130849266335776) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 13221666949) (lf 1117002667811340360) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 981886981804605498) (lf 26941055131685) (lf 26941055131685)) (node (lf 981896882577490058) (lf 1130514567479771162) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056429) (lf 792710507210866700) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 9060728938) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1116998269160849472) (lf 3959857203) (lf 3959857203)) (node (lf 1540295949585891398) (lf 1130534360165761072) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3522861) (lf 828743700665794580) (lf 3522861) (lf 3522861))) (node (node (lf 32437539397651) (lf 8855473069064303984668) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576050203) (lf 1117010363385987158) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074083391570215076) (lf 6789077433839769534472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359083) (lf 6272640667264605274138) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 7896071253637961613364) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 1130485979237498892) (lf 125908377215173) (lf 125908377215173)) (node (lf 131957436235950) (lf 7453367386077380771848) (lf 131957436235950) (lf 131957436235950)) (node (lf 918833285130780683) (lf 828752496758816804) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 109960827576454) (lf 112158642372619) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577765) (lf 8412616123096857378880) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 16442523680) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326211) (lf 7305586274501646270484) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 774704906270769180) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869908) (lf 1035937872572366920) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711868617) (lf 138001460822078) (lf 16711868617) (lf 16711868617)) (node (lf 3309887) (lf 6125012669280108625942) (lf 3309887) (lf 3309887))) (node (node (lf 120409073868947) (lf 7822257251347178405932) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575611) (lf 8855473108646722584676) (lf 12953575611) (lf 12953575611)) (node (lf 1071983720075411622) (lf 693629116385280008) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3187075) (lf 882795691481792544) (lf 3187075) (lf 3187075))) (node (node (lf 810742502000967812) (lf 8855392017465150701620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768226848774) (lf 1103464382010146836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175186096) (lf 6272559594774731063308) (lf 16175186096) (lf 16175186096)) (node (lf 864793392365174842) (lf 828753597881057318) (lf 864793392365174842) (lf 864793392365174842))))) (node (node (node (node (lf 1138823) (lf 963875879145439243) (lf 909823888732012592) (lf 1138823)) (node (lf 7046750217) (lf 7527136375461634375738) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874309) (lf 137998642249748) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056371) (lf 8781343810401557757964) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 1117012562409111563) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 9150539929242110165056) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540187664) (lf 1130504672680280102) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195163) (lf 81369229426708) (lf 3195163) (lf 3195163))) (node (node (lf 117110136348821) (lf 8855301932278463594524) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577405095) (lf 1080976068272013388) (lf 16577405095) (lf 16577405095)) (node (lf 1761487) (lf 5682227753418909384712) (lf 1761487) (lf 1761487)) (node (lf 3539277) (lf 747680008495218710) (lf 3539277) (lf 3539277))) (node (node (lf 1302559) (lf 918828890439909420) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1103463281693196296) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 6272640657369000624136) (lf 66528037642313) (lf 66528037642313)) (node (lf 1080949681804935196) (lf 104460584468512) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1409392645) (lf 918844284475113544) (lf 7453376426261984362564) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8855355991966666555450) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 134700241584150) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 6494001588452941152268) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 126450951569419) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 8855464081656258527296) (lf 132503030849709) (lf 132503030849709)) (node (lf 186922681647172) (lf 138000118448170) (lf 186922681647172) (lf 186922681647172)) (node (lf 3408169) (lf 7453232284685629177876) (lf 3408169) (lf 3408169))) (node (node (lf 1543675913) (lf 9150539909450900865052) (lf 1543675913) (lf 1543675913)) (node (lf 66524816023605) (lf 1080980466318524500) (lf 66524816023605) (lf 66524816023605)) (node (lf 57731139018789) (lf 7010429355525432049672) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440987) (lf 82470352060438) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 1080958476085968940) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1130507969201946632) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999)) (node (lf 94565113888779) (lf 7305658340891777351716) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 8855473085556978401338) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 134701180551200) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640382) (lf 828739304229896204) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473609) (lf 1117024657037197323) (lf 3288473609) (lf 3288473609)) (node (lf 1482931) (lf 954873079279550536) (lf 1482931) (lf 1482931)) (node (lf 1761479) (lf 1130512370469748792) (lf 1761479) (lf 1761479)) (node (lf 3375413) (lf 855765298430066708) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 85770363551772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 9150612001129799385178) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616103) (lf 7453160220494521352200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506539) (lf 747682205907861530) (lf 3506539) (lf 3506539))) (node (node (lf 1351717) (lf 8855301945472603127860) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1130494775330652172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 891787498379329544) (lf 1974385) (lf 1974385)) (node (lf 1026919677798285323) (lf 891802893152731172) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 221195) (lf 1080980466318344203) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 9150485886046581620800) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 1130496975964553252) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 8412526031313100505116) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 1080973869248757832) (lf 101716973740197) (lf 101716973740197)) (node (lf 2040009) (lf 134703328591940) (lf 2040009) (lf 2040009)) (node (lf 3195205) (lf 693636812966674454) (lf 3195205) (lf 3195205))) (node (node (lf 8043618171440365453450) (lf 7822284272944942678060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 125352782151780) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 828737101985218568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3383707) (lf 909818389160312864) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 9150548929844295155764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 137998641659924) (lf 127007486189767) (lf 127007486189767)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899)) (node (lf 963872584167505978) (lf 6789194546121779052586) (lf 963872584167505978) (lf 963872584167505978)))))) (node (node (node (node (node (lf 548869) (lf 1035930178205564986) (lf 828755795293700138) (lf 548869)) (node (lf 15503581351) (lf 8855464075059188760628) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 1130500273425743892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 116556688949259) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8412634137495366893632) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1103489671851704356) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 693635711844433940) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 810733703289798684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 1117002667207360584) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 190221619118106) (lf 138001997692998) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293511) (lf 882787994900365334) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356228129) (lf 1117019159479009382) (lf 35738356228129) (lf 35738356228129)) (node (lf 62129454243913) (lf 6125057697579801018376) (lf 62129454243913) (lf 62129454243913)) (node (lf 864776894657298439) (lf 882802288551657504) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 1335435) (lf 105560230330379) (lf 882806689014251576) (lf 1335435)) (node (lf 3825606665) (lf 864793390150582330) (lf 3825606665) (lf 3825606665)) (node (lf 12101532530700077006856) (lf 1103472078725873686) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2040053) (lf 828739301008474124) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 1035953265466703883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 8855401031261475225664) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 137999850012710) (lf 6107619411) (lf 6107619411)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077))) (node (node (lf 954862087049461892) (lf 900805695837372444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819161239) (lf 1117004866230616140) (lf 12819161239) (lf 12819161239)) (node (lf 1859683) (lf 7231754255613330292744) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 792716004769005590) (lf 3342673) (lf 3342673))) (node (node (lf 4228112411) (lf 9150548925446248644652) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 134699301470216) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 7453232278088559411208) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85770362912779) (lf 909835981346619424) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 10000343173) (lf 1026930675532202056) (lf 8781560015069509140550) (lf 10000343173)) (node (lf 102816082649251) (lf 954865384040333370) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 1130494776270176282) (lf 113813212455107) (lf 113813212455107)) (node (lf 2039929) (lf 7231889365801174908940) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 9150620994035402981440) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 1103489672657010736) (lf 14295916741) (lf 14295916741)) (node (lf 3309867) (lf 7010555462912068419604) (lf 3309867) (lf 3309867))) (node (node (lf 2214764553) (lf 981870487788011548) (lf 2214764553) (lf 2214764553)) (node (lf 8120705081) (lf 1117009264277127252) (lf 8120705081) (lf 8120705081)) (node (lf 1603338648727093284) (lf 666607518621007880) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3514795) (lf 765696601867157530) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 1116987274044571692) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342723) (lf 134699301863432) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826572574799) (lf 7453313342881852227592) (lf 69826572574799) (lf 69826572574799)) (node (lf 1116987274916986924) (lf 765702103586127908) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1630343) (lf 1080976068271767563) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 102263037968442) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 134702522892320) (lf 130305886871749) (lf 130305886871749)) (node (lf 991297) (lf 909804097522712588) (lf 991297) (lf 991297))) (node (node (lf 9731940489) (lf 136347898544135) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 981894677043822664) (lf 1466531) (lf 1466531)) (node (lf 16577650839) (lf 134702523285560) (lf 16577650839) (lf 16577650839)) (node (lf 3522869) (lf 891794095449096212) (lf 3522869) (lf 3522869))) (node (node (lf 102815008792731) (lf 7379508371979579588652) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 1035947769519194202) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 127008828350631) (lf 6051225685288554807304) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539315) (lf 765696604417376282) (lf 3539315) (lf 3539315))) (node (node (lf 99517413499043) (lf 7896125296833490157620) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 1130507969470382092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856716849) (lf 74773770665992) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080962874132037643) (lf 7305703377987562766374) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 548899) (lf 1116994971498381370) (lf 7231952435987167510576) (lf 548899)) (node (lf 2617548809) (lf 1035926878798266420) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 1103489670777962516) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 675616916899020812) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 117656200593419) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 918839885556187200) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 137999715794980) (lf 16040714439) (lf 16040714439)) (node (lf 3293455) (lf 765693303332274196) (lf 3293455) (lf 3293455))) (node (node (lf 5704687637) (lf 8043618171436002656284) (lf 5704687637) (lf 5704687637)) (node (lf 12819308723) (lf 9150548943038434689100) (lf 12819308723) (lf 12819308723)) (node (lf 14698569883) (lf 1130534361910591562) (lf 14698569883) (lf 14698569883)) (node (lf 3490121) (lf 6125057705276382412822) (lf 3490121) (lf 3490121))) (node (node (lf 1279038238836817932) (lf 8855337969871575646252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362477601) (lf 1117019159881777254) (lf 4362477601) (lf 4362477601)) (node (lf 7047274569) (lf 7010501413119470108680) (lf 7047274569) (lf 7047274569)) (node (lf 918820095219302428) (lf 1071953475719790624) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1597603) (lf 1116998269764829248) (lf 891813888269008952) (lf 1597603)) (node (lf 10920724719606016802824) (lf 900822187169611834) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 13490495625) (lf 1130500273559961622) (lf 13490495625) (lf 13490495625)) (node (lf 2023543) (lf 76971182915596) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 1080989264223535204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 8486484164185122619456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1130500274902138922) (lf 14295916691) (lf 14295916691)) (node (lf 3277089) (lf 738671708118220820) (lf 3277089) (lf 3277089))) (node (node (lf 2080563219) (lf 8855355975473992138780) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974287270038) (lf 981901275455766612) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 7305793441184017317910) (lf 3473749) (lf 3473749))) (node (node (lf 1302683) (lf 981879285223211052) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 1103473177297993736) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 6789167505832317108232) (lf 16175177957) (lf 16175177957)) (node (lf 864785695783780396) (lf 111056043720736) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 11074117765) (lf 109960491778120) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 981886980462428218) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8043708269824413548682) (lf 1130507970409906202) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905708437688) (lf 6789194529629104635916) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7600842271574581133446) (lf 131950724382826) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 105561572851776) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1098995421161226388) (lf 138000521101360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3440941) (lf 792714905257377812) (lf 3440941) (lf 3440941))) (node (node (lf 1261038684136964104) (lf 9150611967044938924060) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 16711688377) (lf 1026938371241181270) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260036) (lf 6051207670890045292552) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457381) (lf 84667764310042) (lf 3457381) (lf 3457381))) (node (node (lf 15235063971) (lf 9150422829054728552500) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1130534357481406472) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058063) (lf 855758701360300040) (lf 132507192058063) (lf 132507192058063)) (node (lf 837768496066019380) (lf 7453277329477995986980) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 900799099506311300) (lf 1117004865827602443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 7527172407557188288576) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756131049668) (lf 138001997414432) (lf 129756131049668) (lf 129756131049668)) (node (lf 3227907) (lf 6124994653782087483412) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 6641602571436743295004) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 8855464086054305038408) (lf 1482805) (lf 1482805)) (node (lf 1761493) (lf 1130514569895690302) (lf 1761493) (lf 1761493)) (node (lf 3473723) (lf 81370840432660) (lf 3473723) (lf 3473723))) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 9150666044325327929434) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805189808295) (lf 7010456377123196321800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473785) (lf 765702099425329184) (lf 3473785) (lf 3473785))) (node (node (lf 125906229502117) (lf 8412670159695316156468) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 137998105182220) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175186156) (lf 666609712812425228) (lf 16175186156) (lf 16175186156)) (node (lf 98965107228724) (lf 7305739406784581795878) (lf 98965107228724) (lf 98965107228724))))) (node (node (node (node (lf 1204357) (lf 900825483422728203) (lf 8781478938181588418608) (lf 1204357)) (node (lf 7046832167) (lf 1080962875072053300) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 134700107169812) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 86321394720901) (lf 119856096428122) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 8486457142587358347328) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 1103478676869480486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3408153) (lf 882786895388737556) (lf 3408153) (lf 3408153))) (node (node (lf 117110136283283) (lf 7822284264148849655836) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308695) (lf 9150611993433217990732) (lf 12819308695) (lf 12819308695)) (node (lf 1794263) (lf 134706147213416) (lf 1794263) (lf 1794263)) (node (lf 3375437) (lf 7231862349700968775702) (lf 3375437) (lf 3375437))) (node (node (lf 10537353356) (lf 8486421102795223040044) (lf 10537353356) (lf 10537353356)) (node (lf 12953567408) (lf 1117024657439916144) (lf 12953567408) (lf 12953567408)) (node (lf 66527500738633) (lf 738665111048454152) (lf 66527500738633) (lf 66527500738633)) (node (lf 1026906486276390940) (lf 101162049536032) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1409359877) (lf 105561572507659) (lf 8781560007372927746104) (lf 1409359877)) (node (lf 58827831877675) (lf 7896125300132025040954) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 1130512368188047382) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800679) (lf 7453223273088327909388) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 125353386295396) (lf 1302673) (lf 1302673)) (node (lf 7583834161) (lf 981890280339488832) (lf 7583834161) (lf 7583834161)) (node (lf 14698569923) (lf 1130511270018580522) (lf 14698569923) (lf 14698569923)) (node (lf 3260711) (lf 6494001592850987663380) (lf 3260711) (lf 3260711))) (node (node (lf 14429708439) (lf 8486457122796149047324) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 8855473099850629562452) (lf 1515577) (lf 1515577)) (node (lf 15504007331) (lf 6272559592575707807752) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 891795194960723990) (lf 3408215) (lf 3408215))) (node (node (lf 2214846493) (lf 8855473077860397006892) (lf 2214846493) (lf 2214846493)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 8781415865796572561416) (lf 15906676909) (lf 15906676909)) (node (lf 1026915282369413164) (lf 130849266532384) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 137999044706330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007277) (lf 7231952416195958210572) (lf 2007277) (lf 2007277))) (node (node (lf 3288473613) (lf 8456585227) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 918844282260521032) (lf 3557187619) (lf 3557187619)) (node (lf 1761491) (lf 1130507972423172152) (lf 1761491) (lf 1761491)) (node (lf 3211569) (lf 828743702276407316) (lf 3211569) (lf 3211569))) (node (node (lf 50029725442067) (lf 9150620974244193681436) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629418) (lf 9150666042126304673878) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820014244) (lf 7010438362724686807048) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391851) (lf 6789149501329412243482) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 8043645206227906461748) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436039342) (lf 882780299124572168) (lf 131957436039342) (lf 131957436039342)) (node (lf 918833289358835764) (lf 828752498369429540) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 109960827576452) (lf 1035944469373550603) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 8486403099391829803072) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131000460) (lf 16845176864) (lf 129756131000460) (lf 129756131000460)) (node (lf 3350935) (lf 675621313334919188) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 7084360458003596869660) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 8855473093253559795784) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1745097) (lf 1130534361105285182) (lf 1745097) (lf 1745097)) (node (lf 3350935) (lf 6789095455934860443670) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 7896044227642150830124) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 9150621013826612281444) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108012517094375590) (lf 738665108095631368) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3219847) (lf 90166933094432) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631049378) (lf 9150539922645040398388) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768159698950) (lf 1130485979774369812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175169712) (lf 6493920523659648335884) (lf 16175169712) (lf 16175169712)) (node (lf 900822189384204346) (lf 8781478932684030279718) (lf 900822189384204346) (lf 900822189384204346))))) (node (node (node (node (lf 1204359) (lf 981890281211904064) (lf 1071953475720249392) (lf 1204359)) (node (lf 3288637449) (lf 7822284280641524072506) (lf 3288637449) (lf 3288637449)) (node (lf 44535120437257) (lf 1130534358286712852) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 738667307118886924) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 1117012563684425818) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 954868682575216704) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226405969936) (lf 1130507971215212582) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3277083) (lf 81370840039444) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283269) (lf 9150449837458353291292) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577405079) (lf 1117004865827848268) (lf 16577405079) (lf 16577405079)) (node (lf 1761439) (lf 630578716770140168) (lf 1761439) (lf 1761439)) (node (lf 3178833) (lf 8781415873493153955862) (lf 3178833) (lf 3178833))) (node (node (lf 2214846491) (lf 8855392013067104190508) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1130484879457419272) (lf 4765294659) (lf 4765294659)) (node (lf 8121098345) (lf 6494001586253917896712) (lf 8121098345) (lf 8121098345)) (node (lf 1116978477548142599) (lf 891820483057057824) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 2483134469) (lf 954873077803057163) (lf 891820483728162884) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 9150503897146556252218) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 137998776467478) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040055) (lf 6789149493632830849036) (lf 2040055) (lf 2040055))) (node (node (lf 1433739) (lf 1080990361923141643) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 9150611986836148224064) (lf 132504104607919) (lf 132504104607919)) (node (lf 186922681647124) (lf 134701583761450) (lf 186922681647124) (lf 186922681647124)) (node (lf 3457321) (lf 747678908983590932) (lf 3457321) (lf 3457321))) (node (node (lf 3825393685) (lf 954848891365916700) (lf 3825393685) (lf 3825393685)) (node (lf 466997) (lf 1117009263874359380) (lf 466997) (lf 466997)) (node (lf 1603338648727339076) (lf 7231790284410349322248) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473755) (lf 1071939182068891670) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 1116987273641803820) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1103489669972656136) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 7453277314084833198088) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567328989228) (lf 7453232293481722200100) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 581639) (lf 1026932874555457612) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 9150620990736868098106) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 137999715434528) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040505) (lf 8781478918390379118604) (lf 1040505) (lf 1040505))) (node (node (lf 5435957257) (lf 1117024658312331376) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 9150539933640156676168) (lf 12550840499) (lf 12550840499)) (node (lf 2023639) (lf 1103492971728814136) (lf 2023639) (lf 2023639)) (node (lf 3391797) (lf 855765300040679444) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 9150666010240467468316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 1026940570264436826) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273252903) (lf 675614716265152520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539307) (lf 6494019610548032061466) (lf 3539307) (lf 3539307))) (node (node (lf 3557138469) (lf 9150449850652492824628) (lf 3557138469) (lf 3557138469)) (node (lf 125908377182341) (lf 1130496974353940492) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913489) (lf 891787499989942280) (lf 62129856913489) (lf 62129856913489)) (node (lf 1026919680415924276) (lf 1071946878650482724) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 352267) (lf 1117009264881107028) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 900825487046672448) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (node (lf 3244301) (lf 6272586620770541846548) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 8486313007608072929308) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1117002666804592712) (lf 101716973740181) (lf 101716973740181)) (node (lf 136353804878024) (lf 1130534361507938372) (lf 136353804878024) (lf 136353804878024)) (node (lf 3227973) (lf 747680004065984534) (lf 3227973) (lf 3227973))) (node (node (lf 8043618172539877081226) (lf 8043645201829859950636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 9150666049822886068324) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 882780298318970888) (lf 66527500755045) (lf 66527500755045)) (node (lf 102263909990407) (lf 91266444738592) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 1026919682631049348) (lf 963869284760207412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023060679) (lf 1103472078591655956) (lf 127008023060679) (lf 127008023060679)) (node (lf 811091) (lf 7305577262904345001996) (lf 811091) (lf 811091)) (node (lf 981886982408585274) (lf 7453277332776530870314) (lf 981886982408585274) (lf 981886982408585274)))))) (node (node (node (node (node (lf 548875) (lf 102263910383674) (lf 828755796904312874) (lf 548875)) (node (lf 1035923583015338118) (lf 9150611980239078457396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 1103483073708097556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056437) (lf 7231799293808627335180) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 1117010364392734806) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 918839884214009920) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 1130511269615927332) (lf 1695947) (lf 1695947)) (node (lf 3211535) (lf 8781343814799604269076) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 7084387479601361141788) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8855392030659290234956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558295504352788506) (lf 1130534361642156102) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 891795194289324054) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 864785694911365164) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 126452293779558) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584161895) (lf 6272631650169745866760) (lf 7584161895) (lf 7584161895)) (node (lf 864776894657298443) (lf 909823886718533664) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1597579) (lf 105562445267008) (lf 8781532985775163473976) (lf 1597579)) (node (lf 7046897713) (lf 8855301948771138011194) (lf 7046897713) (lf 7046897713)) (node (lf 13490512069) (lf 1130493676490096662) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 855760899175350284) (lf 2007269) (lf 2007269))) (node (node (lf 7526974222789667537028) (lf 125351439925259) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 9150548936441364922432) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 134701315325990) (lf 14430150867) (lf 14430150867)) (node (lf 3522845) (lf 6789140490831622602772) (lf 3522845) (lf 3522845))) (node (node (lf 7822230220957683957892) (lf 7822338307344378200092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577257623) (lf 9150548947436481200212) (lf 16577257623) (lf 16577257623)) (node (lf 6913040483) (lf 7453115184498247565320) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 8781442895090918227990) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 963864886713696300) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 137997836353544) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 747672311913824264) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810742494416699403) (lf 108857020432416) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 11074084997) (lf 1035937872303685643) (lf 108858631127110) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 8855401027962940342330) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 1130496975293464602) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032761) (lf 7453250294686092181516) (lf 8121032761) (lf 8121032761))) (node (node (lf 1433759) (lf 126452293746699) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 1035933475868033088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916693) (lf 1130512369932877872) (lf 14295916693) (lf 14295916693)) (node (lf 3326251) (lf 7231916391796985692180) (lf 3326251) (lf 3326251))) (node (node (lf 3825475605) (lf 9150566931048665137180) (lf 3825475605) (lf 3825475605)) (node (lf 991289) (lf 9150566962934502342742) (lf 991289) (lf 991289)) (node (lf 130307497681093) (lf 8781316786604770230280) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375461) (lf 855768595756744730) (lf 3375461) (lf 3375461))) (node (node (lf 11208532131) (lf 7822257255745224917044) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 137997836746760) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826572574767) (lf 828737103596027912) (lf 69826572574767) (lf 69826572574767)) (node (lf 94567060717612) (lf 6789194542823244169252) (lf 94567060717612) (lf 94567060717612)))) (node (node (node (lf 1122313) (lf 1080976070084001868) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9150666026733141884986) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 138001057775648) (lf 112713566560397) (lf 112713566560397)) (node (lf 925761) (lf 8781559983183671934988) (lf 925761) (lf 925761))) (node (node (lf 11879456909) (lf 136348502573176) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 9150566955237920948296) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 138001058168888) (lf 118211661586583) (lf 118211661586583)) (node (lf 3359035) (lf 891794097059708948) (lf 3359035) (lf 3359035))) (node (node (lf 120407194837147) (lf 7822230229749414133804) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998013082) (lf 1080983764853407834) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805726941383) (lf 6125012661583527231496) (lf 135805726941383) (lf 135805726941383)) (node (lf 3252619) (lf 7453313352777456877594) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565667) (lf 9150503893848021368884) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1130511268005314572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454063665) (lf 1071931485487693832) (lf 62129454063665) (lf 62129454063665)) (node (lf 1080962875944468532) (lf 792724800862027814) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263642112058) (lf 7453313364872084783152) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 1116991671688314932) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 1130511268542185492) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 6051225687487578062860) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 1035947767908483083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 7896161332227578953792) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 134701181108260) (lf 1958095) (lf 1958095)) (node (lf 3326223) (lf 792714901499150356) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 837755299711893532) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606375) (lf 963882478899740748) (lf 12416606375) (lf 12416606375)) (node (lf 14698504347) (lf 16442523728) (lf 14698504347) (lf 14698504347)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 9150485875051465343020) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1117024657037197418) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 7231862342004387381256) (lf 66528037642341) (lf 66528037642341)) (node (lf 954848892238331932) (lf 882806686598234144) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 7158066364012550996100) (lf 1116998268757737483) (lf 8781541992974418231352) (lf 7158066364012550996100)) (node (lf 10920940896786177097736) (lf 9150485882748046737466) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 110514207752328) (lf 1103483073842315286) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523817079) (lf 76972793528332) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 981890278997311552) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1103483075184492586) (lf 14698602707) (lf 14698602707)) (node (lf 3293473) (lf 738671709728833556) (lf 3293473) (lf 3293473))) (node (node (lf 10256777031044682629126) (lf 9150503880653881835548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986675349635222) (lf 9150611997831264501844) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15369789635) (lf 666607513789169672) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 7453367393773962166294) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1130494775062216712) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 7305676339897124077576) (lf 16175177933) (lf 16175177933)) (node (lf 918828887084204043) (lf 1071967769371164704) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 13221601413) (lf 1080973870792310856) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 8855419042361449857082) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 1130511268944838682) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056411) (lf 7010555458514021908492) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 136347495776267) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 9150666030031676768320) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761367) (lf 134701986414640) (lf 1761367) (lf 1761367)) (node (lf 3457325) (lf 7231952420594004721684) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 1026906485403975708) (lf 1269787) (lf 1269787)) (node (lf 136352328261812) (lf 9150621006130030886998) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099008066820260004) (lf 6124994647185017716744) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506533) (lf 6272631660065350516762) (lf 3506533) (lf 3506533))) (node (node (lf 11476983971) (lf 7379562419573154644020) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1103463281961631756) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507192058031) (lf 855758702970912776) (lf 132507192058031) (lf 132507192058031)) (node (lf 864790093830291508) (lf 792723701350400036) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 900799099506311300) (lf 1117004867103031372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 7822320312737077985344) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713499443340) (lf 138002265882656) (lf 112713499443340) (lf 112713499443340)) (node (lf 3252619) (lf 6493929535256949604372) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 9150611991234194735176) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761481) (lf 138001460625470) (lf 1761481) (lf 1761481)) (node (lf 3522875) (lf 1071938082557263892) (lf 3522875) (lf 3522875))) (node (node (lf 102815008776339) (lf 810742499382820908) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 1080983765792981082) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1108016365720846534) (lf 7305604282303086018568) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506553) (lf 792723697592205344) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565637) (lf 8486457135990288580660) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 134699570495500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507124990128) (lf 6051198665889813790732) (lf 132507124990128) (lf 132507124990128)) (node (lf 98964502642699) (lf 7453313359374526644262) (lf 98964502642699) (lf 98964502642699))))) (node (node (node (node (lf 1335429) (lf 918839886428602432) (lf 7453367408067613327408) (lf 1335429)) (node (lf 3825524745) (lf 1116991672091082804) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453641) (lf 137998642053140) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 1080983766665396314) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 954868681233039424) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 1130500274633703462) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3522841) (lf 891794094777696276) (lf 3522841) (lf 3522841))) (node (node (lf 99516339626117) (lf 8043645193033766928412) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577454265) (lf 1026932873683042380) (lf 16577454265) (lf 16577454265)) (node (lf 1794255) (lf 138004682096744) (lf 1794255) (lf 1794255)) (node (lf 3391821) (lf 738672809240461334) (lf 3391821) (lf 3391821))) (node (node (lf 86321998758028) (lf 8855355984270085161004) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 1103458883646619656) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032805) (lf 738665112659066888) (lf 8121032805) (lf 8121032805)) (node (lf 1035913685531148316) (lf 909831583300042784) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 2483101701) (lf 105562445430848) (lf 101162049732664) (lf 2483101701)) (node (lf 58827831894059) (lf 8486421110491804434490) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 1130514567211335702) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800663) (lf 738667311682322444) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 125352782102539) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 8486529200181396406336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 1130512369530224682) (lf 14698569875) (lf 14698569875)) (node (lf 3309863) (lf 6789149498030877360148) (lf 3309863) (lf 3309863))) (node (node (lf 963857191810515078) (lf 954848890023739420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 9150621005030519259220) (lf 4362543157) (lf 4362543157)) (node (lf 1035953273856082082) (lf 6493920521460625080328) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359067) (lf 891795196571336726) (lf 3359067) (lf 3359067))) (node (node (lf 4362346525) (lf 9150620983040286703660) (lf 4362346525) (lf 4362346525)) (node (lf 55531042021443) (lf 1103483072902791176) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 6789194527430081380360) (lf 15906480301) (lf 15906480301)) (node (lf 1035922479140667403) (lf 6272640672762163413028) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 73735) (lf 109960223506504) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1026922978078392378) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 137999044902938) (lf 1679437) (lf 1679437)) (node (lf 16779215084) (lf 7453313345080875483148) (lf 16779215084) (lf 16779215084))) (node (node (lf 5435957261) (lf 9329164394) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 9150503904843137646664) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 1103489673193881656) (lf 14430134471) (lf 14430134471)) (node (lf 3309873) (lf 8781478922788425629716) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 1080949679992946716) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1080981566769725526) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 7305658335394219212826) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 8412580087702768582708) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 137998104789004) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080995317645164718) (lf 882780300735184904) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 954862086377865268) (lf 7453367401470543560740) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1138699) (lf 1035944471856726100) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 900825485704495168) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 138004682096672) (lf 1695823) (lf 1695823)) (node (lf 3514795) (lf 675621314945531924) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 7527082315773431414812) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 9150620998433449492552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040021) (lf 1130512371275055172) (lf 2040021) (lf 2040021)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1035953267077333092) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720617126) (lf 747672307484590088) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3416479) (lf 792724797103849504) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284114751620) (lf 954862085505450036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497987) (lf 1130488178797658132) (lf 118210990497987) (lf 118210990497987)) (node (lf 974947) (lf 6789068428839538032652) (lf 974947) (lf 974947)) (node (lf 918836587893719098) (lf 909818391173873702) (lf 918836587893719098) (lf 918836587893719098))))) (node (node (node (node (lf 1335431) (lf 1026926277485690944) (lf 855785091249979448) (lf 1335431)) (node (lf 7046832165) (lf 8043645209526441345082) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 1130488178931875862) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859763) (lf 747674506507845644) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 119855828156506) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 8043744292016778559552) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1130511269750145062) (lf 1728595) (lf 1728595)) (node (lf 3293467) (lf 1071938082556870676) (lf 3293467) (lf 3293467))) (node (node (lf 810733704834072708) (lf 864776898818342940) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819259559) (lf 112158642618444) (lf 12819259559) (lf 12819259559)) (node (lf 14698602703) (lf 6051162634893771505672) (lf 14698602703) (lf 14698602703)) (node (lf 3211601) (lf 7231916392896497319958) (lf 3211601) (lf 3211601))) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1103464381204840456) (lf 5033730115) (lf 5033730115)) (node (lf 7584161865) (lf 6789149491433807593480) (lf 7584161865) (lf 7584161865)) (node (lf 1116978477548142603) (lf 909834881834975264) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630618117) (lf 981894679258415176) (lf 891820485338775620) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 918836587021303866) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1130534358420930582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781975) (lf 7010510422517748121612) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695883) (lf 1080990363735162982) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1026926276613275712) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 138000118644778) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522857) (lf 6494019607249497178132) (lf 3522857) (lf 3522857))) (node (node (lf 2214780937) (lf 8043744272225569259548) (lf 2214780937) (lf 2214780937)) (node (lf 8120639541) (lf 116556689129556) (lf 8120639541) (lf 8120639541)) (node (lf 1603338648727339044) (lf 7305577260705321746440) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490139) (lf 1071939182069088278) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 94566456573996) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1130511267736879112) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 792708308187611144) (lf 69826572574827) (lf 69826572574827)) (node (lf 1080958476085461003) (lf 747687705076613156) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1122439) (lf 1035940071326973963) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 1035930177333149754) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388872717) (lf 137999849668640) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040497) (lf 7231979437793722482700) (lf 1040497) (lf 1040497))) (node (node (lf 3288604689) (lf 131950456062064) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 954873080621727816) (lf 12148170915) (lf 12148170915)) (node (lf 1761431) (lf 1130514569493037112) (lf 1761431) (lf 1761431)) (node (lf 3424565) (lf 7453367392674450538516) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897477251082) (lf 1080949680932519964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 1035947768177016922) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 675614717875765256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 7231889373497756303386) (lf 3285391) (lf 3285391))) (node (node (lf 6778363941) (lf 864790092957876276) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172896167502018) (lf 1103478675124649996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856913457) (lf 8781541966586139164680) (lf 62129856913457) (lf 62129856913457)) (node (lf 1035926879670681652) (lf 6789167522324991524902) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 614411) (lf 1117009263874179083) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 7822338327135587500096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1130500274499485732) (lf 5302214727) (lf 5302214727)) (node (lf 3260685) (lf 7010456383720266088468) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 810733701947621404) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 109959619362888) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1130514570432561222) (lf 1794139) (lf 1794139)) (node (lf 3162439) (lf 792716001010778134) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 8412580083304722071596) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1080989263351119972) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498697) (lf 891787497707929608) (lf 57731273498697) (lf 57731273498697)) (node (lf 774704907143184412) (lf 909820588183601184) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1130493676355878932) (lf 127008023044291) (lf 127008023044291)) (node (lf 811059) (lf 7453151215494289850380) (lf 811059) (lf 811059)) (node (lf 981886982677020730) (lf 792726999885283370) (lf 981886982677020730) (lf 981886982677020730)))))))
set_option maxRecDepth 524288 in
private def p37998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x327c05a80b919520e748b7855907e945ce32784810906328c8418ca08d2301640578691025d45c606d80d5175e438c5ed516f8c9e45b62678522a2d7038c057516985e242bc1ab46e78ef61b9a8b3c5e50bbe34428b2c55b0abe34125c1cb831365458e128825321ce32e28b0c64f210634028afcacb0cba2b328aec19f034631028adc25317b14566651855f19fd455e3ba867aa2ab193c6228c530abe420c6285153a25234028a8d12917d1453e02680a4a2571dd4360511ba2361aca894c48b22512e0e328912b170526e62df8b64936726cc4dc85bf136945360ce8183229702bc04891498d0a1dcc33c51478102010c05251458ca2297c2df8a5892a719443278b6114b6055c4a9514380c201b48a0c043008a065a89fc481090633fa89ec7070ceb02bc33a868ea2771a240575139815e0fc434491378ece1c0a89ac6b70e861c12899c05b00ba3282898c4870a4544be663912d8abe0e841fa512b846a296a894c64f2245449e86282a3224b00a4127512389d6148a890c64f0902120c86dccc92106331a4ddc08321b526d64da89bb0b92270a88bc0e308fa445a36bc6d7015d446688c847d178d447e022806aa23b2b4456485c915851a46348911b8ece1a2288cc28b22122f1c88bc0af0bca1b5e34682b70ce319c436b51158ade081a889c5a3186d443e03d807d188d442607180db178d440615386510366443a34ec75f0d39432632880b52191438635a831319d20c948708c3e8d6b1ad46489109220232ac1068bcd008641a235ac1b30d69443e1c08313073143c6153832e8d6b31dc87880c30d6a443c5e646b5a1e20a9c65591090d6a09c4888c21319a5443e884804d220201aa878d1090d6a09c402691010ca20e041cc90f120d22f32884c6b50ca6442404280bb222209fa884c6b5220e31dc329910904fe44440d78c3f027e04e488751118d6a441c63b829d0ca20e041c78ce9028e052c887cc1d179a0144842510d8eea1a6a884c6b5220e0a743288265049e073c6559109221706cc1c0510999221ad4883838f041633a2883c6530ca209f414080850546440a880c6b50ca6194405880b5016e0e0415f910104fa441614091038392093a880c6b50ca202d405b8381057e334c0728399179a0c4c87fc213195543f62f38d16a1f71dcc37f50f98eea1a1a35ac6b519d231dc87c81af028230fa87cc6b518ee26346748147029630745e6804500d6432e32890caa1ef19440408083032a1e6411a8782a1eb194432790f3810605e286cd0d9030602045f8498d8c36183c0308063065d1ad635a805f179a43c463b46b58ca21ad44c68cd3071e0e04876c0b5058d26368738cc1131a094c648825517e231dc8768bcd21e30c54877c13f187d43b602690eb81ca01aa874c1ab21891ad605b90e71982263414e8cd304a6324412a8bf1062a30fc0268c77027e01ac5e646938d261d7c35a498da1d243ac1a490e921d60e3c669898d03ea32441048313195543ae4c68ce921d607d464882211a2d43ae674898d0c36181c181830500a207dc0e38cab0422085c5e6908519a543a60d98651070202dc06182a7053a32ac669821304122f34648804700d5439e32881fd810a07f2872c6710d6d438e021806a8eab1ddc3aa50e1828231da86dc6510c9e436a0fec2a3049507d60fa801703f9437e21690d2a1bb020c86dc0fb02f943660bf8181030630745f890d78096029286acd0721063432869c05f00e1263632986170c0e26345e6805f135201c4216854c931b263432986170c1e181c2a7854d0c9a015418a834b187e07cc014813b183a132c09250d180c60a9c0e38206a19702dc07490c987320e024d4c6530c2e181c02380490aa5263632986170c0e153486590d1135217b44c649a98b3a345a4c6c64f131a1f044dd89a9079e0f1c8648996a1a3168468b50cb8c2e181c329854f0a9a0154865898f1a2e194c68985ed084227045e685e720c6334a865c7c50c9e26ac4de83cf078e432a867c019219b00b40f950c7a18e2712865c9992193114c21b8d0ca18f197c4e050c58ca2193c861c08302f9430632882ab0bb242fe0648380a15f42bc37350bd83a2074c31146778cee1dba85dc09908e942e60ab8188a16f1da436ec7770db942d631582db060942ce0e5802ea16301340fb50af8ef61b6a856c4a309791cde351872b8ed61caa350c7370ef61a82855c6250c9942a602881f6a14f1c9c852c77b0e6d428e1a68398a143134c39387338ef61cca84fc65106ca0d9c17482488dbf1dac36f509d872a426e16282bd019942662528502a12f00a40158536a12b075c1528248a12702640ca50918c2e182432b508f85420922846c5b307ae11b2845c4a10975422600a802b07c1421e1b28369010a07241518248a10b017c074806aa107021c24283ab08a90da63288368a1031d7c349507f85ba0c0a83ec0bf018a00ba0e5c1cb039a188a83dc065090a100a83cc08720ef121c22a50758602047a839c5ed0bea41c614f906f891e0332836c0f9097141ae23c8498a0d3017c035506781e60482832c65114d5418e02f80e900dd41863b9871ca0bf0a7c2eb505d83e207a4017505b8c32182c32b5059854a092a82bc1cf048d415621b85a8a0a71da43a4c7770e9141462db8656a09f10dc28347798ef61de2826c10302ed412e25584ad005d) (ReplayFast.packedGroup 6 0x47b6128823aa3d7084c10d8cd0a0eb014483a51e986a60dba8f3c5570bb1479666091b91921478e2ec8cd2a3c30a3c1428cc2a3bf15ac2ec51dd852e33028edc13f18dd476609f8c76a3af155c10351d598de420c63651d3870609441635103827e31a287cc00f015e43e433546c58e861b1263fc65118fe32b40429102a3a30a7c2ec51cda39a31628dcc1c92371473e03081b109be04da8e6c3531981472e22a8cc88dfb1d9c37e51c9839209f2383c6f50e0d471e040865104ce092a8e2c65d124945268a480aea387013413581c903e5470634380aea0c302bc24d90610d0946fe14f85eca37b32b41a98cc2a37702145fb51b98ca20214132824ca36f0c4c1ca51b58cba2dfa8d7c051038e07ca8d5c35302b546961a9823aa34719440d5829d0701466603e823aa30b46bc05751838b9a45d632985eca29f431407a8198987b0a641274bf78ca246e2501c1b5035a19a40da46e98eee1ba2334d0c501ea26ec8c28bf5028a308a177c22918ea04fc61e41b59406312462081b5174608941098c4b188a0c648c141b59882280c62482ef17ee194c02f804500d643ac05b819522ea315462c85f10bca255c0db81b515920e64334839494070bbc5fb864d1393017c8cc464d9746280c32683191391280e8d58c1e93e31c9437a86829393312c4d4c22b18ad1a0636287430d01252e0738271058d24de32f8acc91ff02040738271229d0bbe1778c4311fe041c32889f11746017c4a5804721d601ac5ea80b7016a24644ad890f07020db462646758cea1c92326cc450436315a177c8ff020e181c30d81db061219341778c4b069e24dc5d1820d188a0c6409d8c1e926f041c303861900be252c49b84cd09f20124038494b80be065c8a090ea8c9b181c083861b03b60c2447f8651139228444ec864d06da31341898c45041e315a47fc107236a46dc1a6894b141e23fc5018c56929727c45d18107021223fc62181e1234a017c074819300d626a44a548ff93e22e8c8db8107236a468c47f51b9839e0a8412748ff91fe42141ca49f1828a310247fc1070c0e186402a804d099a065c49b89f1021623fa49bc109021a24da8dbc107236a312c19e864d9896181c30783470c9a283a8dac6070c360d2418251b38dc21af63b086bca3630054021819902f546be3af868aa35b017c022806b01d20e528d5c13f188146a605a80c1223d19de33b872ea34f19bc64b51a59892087c62b47398eee1ce2501c6070c2e194c2cb854f1405468e5fb8c4102720c5460f468d8d1a02ba8d0cc4d137630ca8cfcc311376312a394c7770e51467616982f2a3370b4c1ab519981d2447a8cbc6671721465632985f0a327198c5c8519185a60bc28c7cced090233d28c5c0830ca2462a8c6c65d141d462e126824b0052031c86251878cca2e4a4ddc1a91375461609f8bfb82762fea8bdcc470b46314a0bcc2af220205e41088227195105e6157910102f2326c10a8ce6a19702d4865517781e21a428b9c13f176105e615781790cde0aac8b9831322ea2ebc1148ca8a2eb01148b35173862a0c4c6148c5f027230028a3c0e5228d45a607a90e8a1af02d405d90d697ab45a48b98bd103022f528b9c18703062fda8b4cbfb188206145eb4179a30a05e415582af22ce01140239173062a08245ff8139184d459e02f865300d602e48b2c5f50ba9458e09c8b9ca2bb45ec6304b83860207ca0bcc953230a45740cd90c501ea0054041864f0ca205e402f8b82a2bb0c544da515b85a645a25c1d0eb033126d68ae8c1f033a308a4d9c19b18c206740cf8c47137630aa4a9c2af0cd34384337805b051645d406f9187231a26cc03f80af0d0a19a433c89530062010c0238049220e439c4da820917b2321c22e8092936b45dc8ad8bdc92a74404307861722ea461c870866f231a26cc02d80df051601fc05786850cd21c744a9857900be194c03580e5220e17c4873821522ca459c5c18cbe92a7017c33790e12202194c32886170c1e181c4a9806b00e202d405b80e508520e0488385f10ae215348b3834921ce26d40fa917704122f624a9c66f2202438400a8043008a43a40cc91630ca6185c30785ef0ae2459c62a8d110ab6254a8b1c0df21c217948b1840d0935458e00c805f2202185c3078073017215c420249b3a30e017c870866f00b60a2c328864f1366420c8c5842b00e601c405a80b701ca011c1c08beb22c60e0c03c91169367017c337910121c2194c32786170c1e15e42f889b3231e021c22a845100320e948758474a31f085468549b380be194c32780b9017e01ac00c8043008e0124883847508a645948b189b2a31b11f424084831a02462e3279189a10634228c3c66f230b084c10a8bcaa30704fc60f5181827e30da8bfc13f186945f63278cb9210632da8bdc13f185545d633790e122ea084c5d351798382157c1005163a2c6322a8bbc25904aa31ea8bac05f00b60a2c328917300d602d405b80e50702441c5eb8c710706439c03c911704aa31828b9c047041231728b8c64f1786420c5e0466f862a19ba8b7c0af0d0a19a4893c6a9037119be880912722de30a4337819f18bd449e328807700f601f46228c930356449a8b7c0cf01b62ebc02f91708cdf4404614805921c245cc14580af0d1219bc3818c5f00b245cc09f8139175e300402f804500e210ac21690691942)) (q (ReplayFast.packedGroup 6 0x172c8ec51039a0e44fc608c47d22c10bbe9039113018e03248fa8be70366303c0d88bf505de06b48dd910f033602d402b864f015e1a1c3ba869b0d821c3c8778c11210645cc078816106a6440a8b9cc33186e10ec2214c1199d60d4c6085113818e03248fa91df18cd43be63b8cf521b20d4c1288161001208ea86bc68f015d17161a986510b892fd65f391f50192031c32781b30362303c5fa8c672106477c86a813f21ad435661f8481186d319e0d890d4981f303c147829119d6477c67a4c0fa37632cc65b91df23b92fd65fa81b103662f9c0d691f52376443c0cd80c9018e015c32780af0d0e1dd434d86c118ce420c8ef9207181e056c00480f1047e444c61f4c0fa40e06cc1a98c0e98cf30d465b8ceb01e246aa5fac1b117ea43bc63390d7a3aa31da633cbe718ce11f424091612301319e68284791a252fd60d881b323ea46ec8778bf5184f47746334bf5836243bc0ab817f17ce0bbc0d691f52376443c0cd80b50176015c32780af0d0e1dd434d86c10e1e45cc608908317ea31dc8f88c6f0876168c21f823d08ae023412880ab17ad2fd60ab817f03620bbc0d691f52376443c0c08183027e2fd45e988ff184d30460bf8c6d0302060c6088be911fe435c8f68c88a2e747d488ad1bb22b943565f390d4a1df47d45f380c9018e477c86ad17f18d9341632790d499d317548ef85db1a0a47ec6804c6799660a4467a4be797ce33a2607d20323e10e26633813f07112f9e8779173035a47d48dd910f0336015c8ee80af17ce43bc8b991f5035a032406380c10176193c902845523960e946274be7a3ea46ec6078be7035a47d48dd910f21de066c02b917323ba02bc34387750d821a6c1a9911502b5481e8fa91bb181f481c6304bfb88ae11425f3c1ad23ea46ec88790ef0336015c8b991dd015e1a1c3ba86c10d360bbc05a80c7018202ec0bf8be717f62f549078353241a058400480ef0476303c128804f0149483e630818118052fee5f381ad23ea46ec88790ef0336015c8b991dd015e1a1c3ba86c10d362fec1a98161222b002411d8251241d2fee0bf81ad23ea46ec88790ef0336015c8b991dd015e1a143b9871d016a02ec65d8c61082e060c5ee804b24252f9e0d88be7222a2fec6115115830204fc5fa4be7836247d48dd81ad221e45cc8ee90ef0336015c05786870eea1b040ab9115242205fc34287730e3a02d405d8be7184e04fc6388bd7082e484e05384570929309e6158bd3184e435c8f6c1bf23d948460c18c6118ba06fc12b823a97cf47d48dd917323ba43bc17781ad221e066c05a80c70182014c0258bdd241a2f9a88ad1f507d6031c06086170c1e071c88a520f835a47d48dd910f21de066c02b917323ba02bc345875f0de20bbc05a80c7058e0e0c1b7520d80ae02bc345875f0de21a243b387030d0e1dd43608413073a0fc42ab82070376474e11d91d306dd482e00b8206a40b47d48dd81ad2403280c8f1d17b18b1110e2d18442a3bb0a3c8ee51cb8d121d9c381839b005a015c20991d707e143be8b98483036243bc63b5173a2e611ec0d891cb18e145ce06480c70baa176c2ec855723ea06b48dd910f033602ec02b864f19d2478c65f8d11051e105c05791730d12125c3b384570e0611441f883a11a15478e8f18057017603240cd91f5237606b488780c70bb2155c674841922e617542ed849b18e1478e02b80bb0192066c8fa91bb035a443c06385d90aae33a420c91730baa176c24d81b1239704fc61c51738c9e1c8439287670dea1c0c34783f1015e0e6c1d0828f08aa32e2674cce922e631a2668ccd107e545ce8fa8313035e319e6338143184533a60d9920299ab0fc4668c6ff18d71dcc618c71d09350e260a58c3085df0bbc1c48cc3035e318c09f8c2c87130bbc06480c70ca60e24890916519a50e268fa91bb05de32b40d68c4906a60324063864f0ca20e2466390831992477c66985c58b461964532443b851e0d4c005800d02c210ec11f4389835a47d48dd910f05de32b4147819b00ae02bc34487670e06032405d864f19a210641c483f107360e848e543898192031c2ab855923c50bbe06480c705de48142ea42ef85de47d48808c69071247d48dd910123fa0bbc0d6910f0336015c3288c7723aa02bc3448c4118c20e543b383531456289438185a30b890e268fa82ef22020e2463445c5a3aa032405d80570c9e1724637908308aa31b41cd83a507e2104c63545c18cc22daa177d1f50192031c90285d5220245cc177838719ea177c67942efa40a47d406480c70baa44041ca9173237647f42e282ef23ea0894674831921dd0bbe0d691f52376443c0cd80570b8202bc345875f0de208941b8836f0b7e06d41a98cb106320bba2e2d1f5044a33522e0c5c10b8a2b328b9d1f5240a44041ca91bb0ca248041588a27159208d48b95201a3ea46ec06480c7240a175488091fd072a06b40cd80572402443c32886d715a2289c56485cb239a33d2900c38b070e47d466accd5240144fe89f8d0708fe3432904c685015d481e8fa91bb22e7019c0d891731855481632985f4a40706c4900c13f186547fe1c3835312e1335618c8cd4a3fb47841448cb2a3f7108424d51f9882e126a8fbd1f7052a0a5c64e51f799560a4c67a51f5836206cc8f9c61b0c1e0cca8eac64f0902120c8ea51f1836631a28f7c1c106a6) (q (ReplayFast.packedGroup 6 0x460491b913ea45f0dac0cd861b0c1e48dc1b58651198e31b41ca9221870e28928c0c6170c1e0a7c2ec92310ae9454e5fb819b0c9e46048a985c5245e33fa8a9d18117ee0a3c03d81a500ae02bc34287730e3a066c32791db0a46133c8f68ce922a648f467f9129186d33a61548ce8a3db193c0cd91db23da148a8a9c64f0336476c29184cf17ee0a3c03d81a500ae02bc34387750d820d4c91d81c1047e10dc91e923f244247aa61cd1531871488614f9220a47f341c8948c3ea47b069403d9176a443015c05786850ee61c74910821b1a214886327819b23b6148c83585db0baa47b626d8d06a3b7122c2478d06a3032fdc147807b034a015c05786890ece1c0c0cd864f23b617148c08523099e47e48f683f2a3f3105c684518197ee0a3c03d81a500ae02bc34387750d82476c2e291f900c616ec34487670e060d4c32986510196342420b9181047609449108cc90be2179432c8a68a443105c03d81a500ae02bc34287730e3a02e406582cb2417176c24d51f9a3b62fdc2e28ca30436342a8edc65323f2476c9058d0d091e486e1549164a4172fdc147807b034a015c05786890ece1c0c34387750d821a6c0cd864f0876482c06582a90a46133c91083eea3b747e49198bf7051e01ec0d28057015e1a243b387030d0e1dd4360869b0d0a1dcc38e83530876476c0aac155194947e65fb828f00f6069402b80af0d0a1dcc38e921b0536482c686848f0baa176c8fc8d08a417018c5fb828f00f6069402b80af0d121d9c38186870eea1b0434d86850ee61c741a9819b0c9e194421d9111082e475c64f83ef0aae115c21b845b099e482c403823d0a46094405c848f01522fc290dc3eb0c2e183c90d8d0d091e48d614f9112a4372fdc147807b034a015c05786890ece1c0c34387750d821a6c34287730e3a0d4c21d91db22220a7c68951db8336015c3278417193e0fbc21b84cf047e148c0e0848f195544460cd80570c9e435429184cf07ea155c2ec8d12a1ab123c6894c9f882e12525fbc1a500f643542188bf7193e45cc8888c1198223412888c48308f6344a64fc43122fa11ec65d4bf78c9e066c2438523099e021c22a83a5073600b4841836b00ae19448888bf722e6093c8fb8299015e1a243b3870323ea487c02b83ef07ea104c2af8c9ea223193c243808708aa0e941cd845108ae10c48be8cb5247a104c37f87730e3a125465d50d58336486c8889235227e120489491db21a948d68888297034a01ec0cd80570c9e02bc34286890d161dcc3b3875f0e3a1c0c3789235237632e491c922f196d48e68dd83a1247a48e465d8cad0bca47e291ec19b00ae193c29184cf07de105c65d5239853646ec14b80b91976105c8eb849b0bb6170c166838306e148d68888297034a48ac01b9235247248ee0cd864f245e328291cc36b0336186c307921d246f44a41995235852e069463ccc792467328c1098cc898f301ec02b80af0d121d9c381819b0c9e0e849198c9718f2032c29184cf07de105c6524c79810a194412781c9043a31e2919c057015e1a243b387030abe475c0aac213199900de042807b00ae02bc0cd8651053246e48e3824b049e09440dd8155246200dc67f52318c9e48be245843589b6148a01bc6870eea19ac34287730cf201ec02b8c8917d200dc21a415580f6015c05786870eea19ac34287730cf248bc01b820d19462f6c1d08154a45f1a1c3ba866b0d0a1dcc33c807b00ae322c5ec83a1006605560aa808ea4570a5c03d81a500ae02bc34487670e06066c3278cb9192648b465b9129091648ac615522d8abe475c65d5111a43633040428bf719564794888522b8a4603c42678690a443105c68951e5998202145fb8cab041a479290dc48f244246ec15491df0baa32dc91485db243632fc37f84190ee61c7424d8cbaa443193c0cd848f0a464864911922109b648a69128cff244f11e4680522588fe11ec684522385120a4c64b5221833648640d2807b00ae02bc34487670e06486c90f864f091e148c26781a500f644a491091771855488632982a522c9487e650921d8426331a90dc64f0336123c29184cf00ae440c1d083f507de155c20b85d9054a32ea90cc64f091e485e29186170c1e0a7c2ec84db0ae9485632986510bca17c453485c914c1484e2bc92118abe29628e3c299238d10d68f8808f086a05560aa800ea41f02bc34287730e3a105c2f0849aa41b02e41664ca98ab232a2903c19b0ca232741c0838f240b317c0a58c9aa4070e948ffc0e708e945768dd8cb3064a45728fdc5bf0b8645140ab895099eb438467a51f5a22232aa8f8c033012547b62ac8d0a94bf343430b860f0ca215e48ac8a5ea3af11e402b83a123ad476602b91d7882e0fc28e5c71d092d46ae12a91fea31f133c09b518180ae06ec00681c107e2475c651517f81ce17d28b9c651010a0a94127802d0c9e122422a51138aea1762881c651197202145fb82a5049e328c0e48c67841a322a5fad1df1a01066e0cd8be781b20374638419ba3ea06b406480c70c9e2f9c0cd8c512106477c90242ef86a605820cdcbf517ce06b48fa91bb221e066c06480c700ae193c32881b30362303c88982ef18ce420c90391030d361dd43439173015d440e0ae815f01e20d4c61942efa22606c40d98bf517ce193c328920705de440c8419173a1aa463c1a98a53149a) (ReplayFast.packedGroup 6 0x471c1258be904a2024a67bc293017202fc03d845708b2116c67b8be9238e013c65b91ef0151486e0d2807b087632dc10691b91911484e221845b1926471c5ed520b87d60fbc1f9839b074248948ac8d0c98d716fc63551038aae112e90585d282ab069401b807b00160e840b08353220500de5f381550896193c0cd80370a46136c680415582aa00dc327819b0a46112c90d8ca919ea11f48dd84cf00f6484c19289b522ef136c65b8c35052245da654c19b0ca6194415491df0baa33ac1c08ca90be9486e225864f033600dc29192132436136c90f521b8c9e148c30d860f0ca20a741c0838f09be0cba90bc653242b0aac8b252138896193c0cd80370a460554889c4db19d5171e327819b242d112e0aa85c70896444c8808ceea3ff194c90d51138896171c01b815500f6015c8898cf50906481c51b87030ece1a24057819d18c6084c62f468f87d61a3a889c44b07d600dc0aa86170c1e33bc1559112a28b0e6c1d092251a111a3e30b860f2225112e2e3864f033600dc29184cf02aa01ec02b847b082e112c8dd8c7919ea44046598cc30522179424d87210e4a1d9c37a87030d1e0fcc0578159242931e615492128897105c23d85c70c9e066c01b8523099e055403d805714c233d451b8c7902b202bc8ae844a98f3183c1f586170af231e48a24a61882e015c90982ab193a084c66145c782aa47fc2e38a60936b053c0ce89b5064a31a2916d1bb1975298667788d798e20c4c53045c7a3fe0a6c0cd864f006e33e48dd8523099e055403d805708f6105c9098cf50b8e33b465c829118de0c940ce9177186d171e0aa8057006e193c0cd8523099e47fc14d8417242633d423d807b0ca20e841f786ff0e061dcc3b3871d0d12126c24a845b086e171c057815909de28b22e3d1bb0522171c5ee88d701ce44fa909c47b0baa17642ed8cd18aae33428ffc3eb006e055403d8057182233d424191ff2426481c38187670d1202bc0ce8c70a40f120c1f5864f0336148c2678057240e0e6c1d0922522b247e41f952258c9e48760438454a4270a5465252078906193c0cd8523099e015c1fa855f194947fe0aa83eb006e304467a84830c9e066c29184cf00f6015c20b91ff0896481c2af9213052202bc0ce8c5ea40f015c01b864f0336148c267815507d6304467a841723fe112c241860f0c2e15e403d92072289484e1f5864f0ca245642af808708aa324c0168c3ca28b120c8a28cd08897120c1f5864f0d0a1a243b987670e3a1c0c24a83ef07e6115c1cd844b22b147fe20b815507d600dc6088cf50906183c30b85790c9e066c29184cf00f6015c1d083ef0dfe1c0c3b987670e3a1a2424d8495086e47fc903c159015e0a0c14a9206a3ff176c3288a650b86296a01bc155091600dc67591ff198e4404907c213194147fe0cd80cb0ca20554245803719d60e04654c38f18da052c66d403782aa00dc6778ca9199a4404671c213194932a60cd80cb0ca2055401b8cef07020e3c6388a618296338a01bc155091e33d4243847700f6015c3298651082e00dc1488ca90be247fc8808ced1986168c2f28a6102b241828ffc48f0ca632a42f8815519ea00dc1488487091611dc03d80570c2e183c32885792466168c8ae80af02b2296c53285c314c1457634487670e061a143b9871d082e475c2af8c9719bf179424d4ca982aa121c654915d19da0c4c1928cdf028630da8aed15d02aa123c67a80370916194c32885a314ca47fc52c85c30bda29828ffc6170c1e15ba8aec47700f605542478cf5006e0a4402b8159241d32a60aa8037090e032c0cd865122ba32a46518ced0702085c1c78cde9953123c307848b0c2e15e40aa8cf50ca2168c52c855f195145760aa848f19ea00dc1488477019601ec02b8159015e1a243b386b322f2481a01bc155006e45748dd9101196545762478653006e17c40aa8cf5090e122c23b86170c1e15e44d98a3902b2296c63cc55f242a325a52dc651228a296a51ccc79146f0a2c14a8c96936732b433dc213192500de0aa915d02aa123c67a8487091611dc06580bf00f6066c02b86170c1e15e433d8a39146e00dc8e38c93052a48b44d9913c806f00dc0ce8bd6946f194c044845b08e228da51cc65119724564676824b228a0e041608a5a946f194451c8a3f0b9228da33dc15508ee032c03d819b0ca205640ab91ff0cf600dc8e38cb307020e3c630814b196100de0aa848f19ea121c23b8bdd006e2f6a8ffc155091e33d424384771972328c01bc295006d19ee019845b012219ec3ba871f193d45862458d0082ab2f9c0aa513f80c60a6c0664bf79a12344c2d18bf69823185c307923497ef0fac30b860f0ca2484c6524155833644fc218848717ee05546088cf922c24606329847d24363412608c64f090e420c0cd8ca11822460490e4c11886230420aacbf7033644fc2438653090611ec6898155055233e48b24155890e066c8c0815499f3021c3278455074a00842288653053647fc0664bf7a27e021c327848708aa0e94841819b08a2115c1cd8523099e2fdc147807b034a015c05786850ee61c7434487670e0633e48a9d23d09be30d267cc057193e0fbc2098cf8a27f066c327915308ee148c912913f09b633fa8efc2a923bd44fe5fb9153244a11dc1a9848108f210e489f91ed05522fd289fc19b08ee0dac30d860f245e)))) (q (q (ReplayFast.packedGroup 6 0xdc03d80570c2e183c8fb857905de02bc0d28cf502aa330a177c19b0c9e1a243b3870322da11020aac5e50cdd002e1c480050ca64854002838923fe066c327800b034a148c2678a608017105c002807b00ae05548f080af0d0e1dd434d86c100160bbc1a9844b84263272177c0050ca617d44da400b80f6015c00291e1015e1a243b387030d0e1dd434d8233006e066c3278651237a1ff40b080ed001603c41f7918f1859055600282ef02aa488c1438c9c82ab0bbc1c4807b00ae02bc33d9173054a479c0aa42ef800a330c6569173054a0bba1c4c005006e193c32983892376123c88085f11366112c0d28cf51966121c2f28a3799da168c5b3444b806e00141c491bb091e440432985f11366309c20b807b00ae02bc34286870d121dcc3ba87670e3a1a6c3608703089626d41a98cdf19e926d601b807b0c9e19440b08a4f00120acc11d49b38c9e19448de8cd3149a294c46bc5bf149d112e32985f10c9e32b466085e516de2d9c2e491d7090e32e21c4c3eb000a00dc32786170c1e194c24785f10af20e240d28cf50cde179464b844b0abe121c5af85a3246519be3278b6f16ce17245b04389800a123c46b807b00ae02bc1c486890ece1acc4d986b522f2325c3378225193526ce002848f11ae0e24119807b00ae02bc1f5860f0c2e15e432985f1006e26cc1098c9d1956121c1a9915d22b2296a4d9c3eb0c1e185c2bc864f0ca2325c8de8cd30abe292a46bd1f7146e1ad21c4c005019602fc328848f1366093c016807b00ae02bc34287730e3a0e2446b8a3921fd235e20b864f08a6115c24b85e523e9112e0658389992e083463f42ef882e001403d80572446112c057400583360014177838911ae066c9188d0091af0e2423b847f19f234221c4c47708f611f423c8d0523be33e467f42ef800a26d41c4800511ae0bbc1c48005053645845fa911519dd0bbe1c4800511ae0e24002829b237600dc03d819b00ae2b946078c27015e1a1c34487750ece1c3c3818cef05de33e463591f90742110c8884c0f80ae176465d855719de4514688828f083244e2572c389000a46ec03d8057091e309c0578cef0d0e1dd43878389091e001401b807b1942121c86a84431a110e2600289b5071200148dd807b0336193c607836b064a2b9465490e10a46133c8bb4ae5981e00140cd8389006e01ec02b864f082e33dc21d90e10522148c057868509de1dcc5728c3115d1303e1c48005053601ec0cd805718f2303c05786850ee61c746749115246233aa88ad1bb006e066c32786510a4647b467c911306a629342d1923119fd444e26d8cb698f30e2400291bb006e01ec0cd8057082e31e461380af0d0e1dd438782ef196633d42218cf919d90bbe34487670e061a1c3ba869b000a00dc03d819b00ae193c29184cf19f20fbc635800b05dd31e6002843b882e066c02b864f0a46133c63c4389800a10ec18983250711110e1d0844299ef00141929114887733dc21d81a5222510ee67b843b2227122c675443b800a46ec2478c2700f6015c0578cf7006e193c3298651087633f41a98a4d14a616fc2f68a4e99fb122c65b4cf7800a33dc4dac1a5136933de00291bb091e309c01b807b00ae02bc34387750e1e33dc67a848719da0e8467e4cf7800a46ec2478c2700f6015c057868b0ebe1bc434387750d821a6c05c829b006e32841a981610012474a650c48718d71a2c3af86f10d121d9c38186850ee61c748dd91e5247232e2225c68502aa1dcc2ab871d0895055634487670e061a1c3ba869b23ae47640aa8cec8b8f44a46084005800a194414e819b07020e3c902819b000a0a743288381071e086c10b8ce6800b001467780050336186c30785c7243231ac91b8d0098d7120c68945c7800a171c0d2807b00ae066c90c91f7015e1a243b387031a26481c3278523099e48f461c45c7806e193c30b860f0ca202fc065848b091e121c86a9161194a34242bc855f16be292c5b285a306da16fc9158aad16c20b041254005800a11dc23d847d08f2171c6824005800a327401b819b0c9e328429185c7099e33d4889864f0c2e183c1f584170882157c2bc86ff16ca31ac5af4c318b7e30c2650c03700f6122c247848719d633d4676855f0742475c67e870118cf1dd438740058336001423d847d08f2486468240058336193c0028523243247dc26d8c66993f021414c80cc98cf193c0cd8523099e486403d81a500ae02bc34487670e0611048a94be9810e1142220c057082e482a002c1a5006e01ec02b848b091e121c8fb80af0d0a1a1c3b987750e3a1c3c0028ca1194632ac1d09213193d001603d81a500ae02bc34387750e1e1b0434287730cf2121c24580cb017e00dc3288c67082e476c67f8cf7088210f42d1800517d1319e03d81a500ae02bc34387750e1e1b0434d860f091e185c2458579090e031401b8c6719fe33dc90d843c98cf01ec0d28057015e1a243b387030d0e1dd434d80370336193c3288c6706a6058452580ed001603c42af83ef231e30fa633c07b034a015c05786890ece1c0c8f2922b0abe46e48eb8c66a43f1944042824b23df0b0c0664cfd888610f4659845b238e2f9221dc6870eea1b0434d81a500f634148f2843b0d0e1dd4387869b034a11dc05c80bf006e01ec68291e5087a0d4c22b845908b6057c67e8bf102fe013c0534be9996e) (q (ReplayFast.packedGroup 6 0xff409b419b808643aa0aac155051e0a3464e4155936a32ca06cc48f1821001621a80d902aa0c9418980051896050c60f417da3460e3c1974155886a19ec06c80050336186c3078651053a0e041c7832f025626ec4d4919e81b3001406c89b281b711dc23f91df19d503660aa800501b21a3c8dd843b0882036c0d0870f1376310206dc64f2106021c21880050336015c32886691a0a0bbc628917d01b605f403e802b08aa114c23b8457015e340434285e50ee61c7424c46698c9e021c0cd86510cd205f401590768d6b179424b4669800a066c02b864f1892443c62c80db090602bc34487670e06121c912839b074a313c209916d07dd110624491fe81b3036434791bb0882193c3288083033605f407a89bb0ffa036434791bb0882193c3288083033605f407a89bb000a280c8dd86688d1f0554527867b800a31241098c448cd319a433d85a314b519a65728c3e886b066c33440d982aa123c8ff848f01b2293c002819b0c9e10d462840d9891e05548ff848f0e0a26ec387815501b2193c3288083033605f407a868f054a1ad43fe470f834e068461140d981b2036c63146b5874211fc03f92230c9e1944041819b02fa03d44dd8057015e1a1c3ba866b0d6a1c3c614813b18011c3e32786510106066c0be80f501da015c0e0800f006a084c602470582aa0014624822918ad1ade327861b0c1e19be291845189be0cca21dd1e123fa32b20aac0050336193c3288155189a4684041870e82ab10ec0cd864f0ca6055435b91bb053619bc220808708a21154901913e8d6f0554002819b0c9e194435b8705010e420c22a8c51005605f2382c6b7087605540cd87050cde0a6432786510106066c0be80f5137628dc3fe864f0ca2020c0cd817d01ea26ec0028a030b4626e251bc64f0ca2020c0cd817d01ea26ec5304705800a066c9188c508d6f10ec8fb8155000a066c02b864f0ca2148c2678a370862021c22a802d00560e6c8628c59188a455424183f50e0a1d0c35b8c3d000a015c8bc8c46946f066c21d8669000a311451b84408cdf193c328866e88830014900415582aa032c05f80051406066c327865121aa121c62a8d0902fa168c014824f197505560aa80cb017e0014501819b23b648c424384410b4633fa0aac0cb018a02fc21d80051406066c3278651147226ec0be802901ea093c8ee8a4f040e155c2438155034e30fc61b8ae58b4630aa530cc3f14b704ec60e415581ba11dc0aa87fd8ffa30da527c9bb23e5292e660855f192528e60028a0318b228e48dd8a4a9473001462c8a03188a28e4525c48722f528e60028a37a372083462149b98cf630aa4dac293192526ce8d08c4d0c9e1944041819b0e1f05f407a813b181510ee14f80050336193c328848f08763154337c08321ea05f400e80f50e1e033221dc48f000a066c3278651087619bc8ef8c51010643d40be913f01ea1c3a46bc43720d510ee5f3848f07d610ec60847fd8276304a387c0e703311ad64dd8c2b0c9e1944041819b02fa03d433dc13b180519be0cd9218888300140cd864f0ca2314465b912502f9055602b807f227a475a002cbe70009002e64e8cf50c9e185c307857919d6157c5af40058cde0014005864f1a26120c24091891a0100de8908cd2800b001422080370cde44040aa466f800a002c33d83891949112e24785d4806f002c677844b0cde002c002803706a619443278a53149a194c2f888d71a25112e22591bb001632ea337c00b0cde01ec02b8441000a112c8dd91fd015e1a1c3ba86c10d3648b4677800b000a00dc03d864f0ca20d4c3ff816102be0024077817f0476094412a8253182e2fb464691ff00a202e4052467b84261102337c1a5033a31a2225c4410016338a220c00b000a3332005c0050336186c307800b08ee11ec23e84791a0a460490b82ef246e11ec90742ef8c9e436a005c00505de002c880844102ab089410991a71935002e002865305de17c400580370336193c328844102aa112c8dd867b0cde179452783532226148a337c2ef089646ec613807b00ae00dc00580050ca617c4220867b034a02bc34387750d821a6c0a7866e8897110400582132475055622080050ca60bbc2f8800b006e05548dd844b0cf7193c67a8ceb196617948418a36889746ec002865305de17c400580370916112a337ccc1239a26d2225c64f0ca2341c65b85e506a6293a0aac441000a194c17785f1001600dc24586170c1e341c2bc8154888300140058cc70916066c327843485df0bbc002848f242d0bbe00282ef0713123c8ff42ef8016066c327848f05de06940d18ceb224630ca177c00b05de112c00286530bea01ec02b800b05de0a2405786870eea1b0434d87fd00160bbc24785d5054a19ea177c005198e12348ef91eb192d002e00280370c9e185c307865307d6002c2f882ef22021ad42bc81550cde325c2af89b916bd0bbe0028653001617c41c48417006e066c02b864f05de46ec4d98441034a33d429185e502aa133c668444180160bbc8dd8c27006e001432985f113660e2420b807b00ae193c05786850d0e1dcc3ba871d0e1e110467a8cb30bca110c44b849717f633b2220c00b05de46ec613807b00ae02bc34387750d821a6c34287730e3a00dc00286530be226cc20b84410ffb0d4c4da444199be3302177c0050ca6002c2f8838907d6) (ReplayFast.packedGroup 6 0x384069878517ea1c3c02183a1037e01bc8d2840d0d8e1c1c1f8423d86a60a3c12886ff034a02bc34387750d361b0411e91a50012000c0df8161086e055435b870f991a09c45f646f185de123c328805900ba1df461a81b1227d1ade1a9828f0dfe06942ed80af0d0a1a1c3b987750e3a1a6c360823d234a002446b816088831bfc8dd806318c2110465d468b80160bbc37f91bb221e0a6c24785d50bb2155c0d2866f0bb6018c30386170ca60e0c160867b0a9e1adc1a986f10d161c3c3c28c7101ae2f5a3c2c0e101a62fb2387c0e921c51bfe23f92268de3194402e88010f52077c644468b851e0694057868b0ebe1bc48f446b781d20bbc8dd806318c232ec9148441997e32dc070841500ba0e841f886ff0ee61c7424b845b088119be0028bb1086a2f1c5e08bcb051e11e402e83a10b97105489c42ef891a477a01bc67b01d20a6c8dd80630ca60b2c871827e801700dc622800b05de312221cc08520b10bbe10a8c56806f00dc005839518d20bbc67a8cc30c2e183c32985ef0ae233cc2ef838d22390fd615285d885df123c32986b7018e459201ec48b0af100de01e800b072a1c3c91181a500f6001432780371786328c6648d0d18de016c1c382ef0f0a332463780df00f62fac0ca8183123e24642e5916e85df332463783871a1a0e54329865119720d4c5128a2b047716fc2f88a26806f002c1ca870f047600dc17783f5000a25445d343f5a4460014327838707ea2ebc02180e5140632ac30b860f0ca6122c2f88ca50af219ba1fac387034a01ec32783f508721e1602180e51406016c04286510196092c128826b222e08246464439834a01ec06f805b090202bc34487670e060e1c002864f0872148c267923d174244a48968bc08873021400286510196092c128911887eb00143278bcd0086039450180850ca2032c125826b04123242177d223034a01ec3278195055a032c29184cf05de317c63b91d517ae016c06a80af247a1a24611876722521c0c8968c6c85df069403d838701be0fd45ed81830f0a0bba1fac1a500f6016c177818317e2120491e80af17a61a248a887670742157c38183f485df193c21c4037a446325c631803719a626e402d81a500f6193c5f080d3015e1a243b38703055a032c29184cf247a30b4894912e855b02143298651220a092a11dc00b072a1c3c91181a500f6185c3078653055a28e4525805f0476020407280cd091617c489985790ffa0d4c52689a90d0e1dd436089b503820bba4dac651047e168c63b838721fa289a3feccc118c232ec1c3866f8bca447211dc00b0e1e0e5451c86530ca209f40ca89b5146e002c3878395147206544da864f0c36183c33781c100b60d4c91181a500f6122c11d87750d0e1ff4526cbf71a0108ee1a9807b0d82171411d825517e126d69118c9300b626d2525c0050ca22f345d88ba70b460d4c9104a39995a1714669470f8e1e00f630d860f007928de62f91ab17b5280e291806d80be01b24dcc00512a22ed24dac1a500f6193c6568bdd18c2060c06a8387087306e448c89170d5a10e48c249b38d1602ba4d4c47922d52546021805f21d501b6277806c8ffb11e405780e301c2318a387c64f0c36183c247866e8e0b33bc676865317ca11c40ca845b030624aa33dc0472109171e0219084807b06c4199400b8c1e186c19981b10016001433d8ba28017002c002867b1775002e03d85c70ca2002c0428299049609448e391b9034a19ec002803d178519ee00580850ca20a6433d824e807b00145e68481175e016c01e468f8cc62dba33dc0e90cd1171e328800b010a0a6412780050cf602e42e386691745171e005867b091a02e432880850532093c00285c70cd22eea33dc651010a0a64127801f243e17522e3c07b0b8e002c04282990ca2092c12891c7237244cc914867b182202e43288085053219a4127467b800a00f45e14669803e056600b806a807b00145d78bc717562e64149803d08b6035c0aad1490125002e30b860f0ca205542e3815f034a068c6768c9d196633d461991290b4615e4675800b0abe056452c45c78cd231340d385c7183d19a60d281a30b8e30ca177c5c51955055630d860f0666171c0af81550c9e137c291415fa3c606d20aac2ef0b8e44a40aa8ced1a1a0d4c32c8a5e82ab183c2e38617221e0bbc33491290af244cc23b80b902aa19440af8c9d19d610ec67a83a10abe02bc2d18689001629643b381570e0625441f8840d2285057e8998477017204ac327865106a61a3c33d8a4d0b4631dc07080af0d0e1dd434d86c121de057a347cbf7187119ee1a991330b8a11dc05c8061195631dc0e080e1015e1a1c3ba869b0d8208ec11f8251086e43640ad800101de453460e8bf1009643aa334c0050c2e183c3288baf17762f0c5e683530b4644a42bc92111781171e24785c688ab34240708c6e887733bc0708c68886b00145d380e1178d0bbe65c82ef19821204649805b000a2ec4074806102aa443c6308435087602bc0698441a1c62f7221dccc10902324c02d864f0d121d9c38191290a4632dc26783a114960fd221acc61197233042408c9300b6055421a80af01c232ea21accc10902324c02d8005176203a434487670e0633f41d08a4b19760fc4206840f196a01d6024807485df00145d880e900c20a7c2478c110bb20334009802300da))) (q (ReplayFast.packedGroup 6 0xc4418e8b99875e0eb431146038c060d525c1c77707c12d9e105825c96c30a741634b5f89461402572c2db06052986205825c94bf122c0ac4a5b8052047a52cc6f50935293e00a9068949b004c8344a4b853e0b1a51cc2e306d128de2d8827e944b0ddc0664a038366256a4dcc39d07dd26d62d78656935301541f0498d8eee0f922ebc48f0bad256e155906e92af122c201494985a60d524a2c45f0121250e05b80b5070124a601683e2921f072c0fb490d8c4a195a46bc6f72395180e3778602900300a40fd45d78556175a3fec39d07e11ea61e785b3212215323c2c47b02a91dee1d183e48eef0ea41d3862284ef09dc32b4775808a41a2198c331026d1dce02390688663190c195432986521854198415580f205523b5c07d2349110e03f84428ecf01748bc47658ca2421a3b1c07923e11d860288b828ebf02dc86447598c9e41e20adc07b02b5024e03c809282bb01ec0ae416180f605821f8c05d07e1023e03c808e887f01fc21f43ef80ba0fba1f9c05d07e5080602d8200825f0164097443d80fe10f2048c079012108fe03e823e8e97018488f47458ed61d2a38bc7770e2d1b2e3bb86ca8cdb1d9c33646f78ee64822377c6f70ddd1b9637b86e48da71bdc36946bf8dee1afa353c6f70d4d1a5e37b86968e7f1d1439f472f8e8a1cba38cc7450e311c363a2870c8d4b1d1435247538ec21d62385c7610e151d363b0874c8ce71dec33947258ef61d4a37ac6f50e491ab63af86ac8cd71dd433546fb8eea1bea301c7650c0519ce3b18602801f19cc007466d8cda003a335c66b001d1df61a981a5051e0dba3a1c08521291c4e042908e889b021c22640ad810202b2054c0810151153e313854e860f18ac18343098c560c22227c087089d114e0438452840f018c103424f810a093a123c085048d0926042824884970214125470f810a415a126c08504990d9632883648a27193c289440580ca1012039c05f00e5029e04080a6814b020405240ab810202aa09bc061026d1536313854c8aab189c2aa45518c4e15422a9c6270aa5133631484cc80df017c03743058c560c12185c62b06150c0e315830286cf19441b343638ca20d8a382c083209905de041817682eb020c0ba417b810605ea203c065080d10260328408880701942014037886200da177c08505dd1c0e00291708dff18ac83f46f3875641ea378c04720c51b3e0028bcc8d8f00145e346c1800a2f0a35bc00517811ace0028bbe8d3700145dc4699800a2ed2345c00517611a260028bae8d0f00145d54685800a2e9a337c005174117160028b9c8b8300145cc4455800a2f2a21dc26108171b84105c7610d9d066e2d9865682fb16dc13d415f82be060c0c08dfe82bf38ac0c28e9882b3019420540d98e861bca01bc00b0c36183c01b89bb02f900de22a898d006e03a406c808502b20bba06cc03701d2002c307861b08aa0cbc0d7898d0c2e066c0ca815f225203642bc90e1223e2f543cc81b5032a03a43278653223e2f544a2895b23f641cc4ab419b931a066a0afc00b0c1e186c22a832f035e193c30b8653032a44a406c857921c2057c2d18c9318c22f7465b81830abe250c21b8471125102be37a8712806f11540028bb9175e00dc8dc820b175500de0028baf00b62e8c0058ba7033a194414e860f0c36115419781af0702263403f8bb1051a10ec2e0808101ce00dc06690e108ee48c421a8bc1015e446c8bc45c1800a2e9c5d18653032a2e640c18bc708e2116c495443b800a2ec45d18ba7033a10ec2d18081017e2f340ca8b990baa060c16090f70efd1156005829d0ca20e3c88544418ee61a6221dc005175e2ec414685a3006e2f3211dc5c1155d01ae48b86611291002e005806b137600145d08ba722c603d40d690c480d710ec11e805f00d643ac05a823a887703d48d490c4871300ac1f342ef8ca230f211ec0450106193c32891b08477066487a41bf80b2016c614403780fe016c0028651053e2f1c21a8479015e1a243b386b3006e08040dd81c1049e2ec201bc29f000a155c2ec848d179615745e0400b806e314c00591bb02be0bbc62883a108fe0aa46268c47051e443c62a8c57082a310402e81a101c202bc34286890ee61d9c38e870322060fc2038c42b0add00de0388ced001646ec6598037071233d42d18c69000a2eec031819b0e0901c601b8395001646ec329865100e233246378cb9070e0d4c5158a25071208ec68640db838e07da038c00b006e0e5406d91bb037e10ec1a9823d00c601ac32780b50172148c27780708877194c2f88cad1982318465d83870bca1964568423d8c9e194c3288045008645040248bd508e624344878437121106fe00580370711036e8dd8005176a0e245254037837e002c06d8005006e2eea0dfc1bf000a2f0c00580db006d06fe00580db037e00de32985ed006d06fe8dd8005179a17145d840db80160a6c24782ef0baa17642ed8557037e33b406d8cef087633ac679805d0742105466a41bf80160a6c24785d50bb60bbc8dd910f034a06fc65c8d0908aa33fc685828f00ba11ec20a9060837f0694005829b091e17642ab85d50bb60bbc8dd910f0cde03a437f868b058e0944220828f06a61bc411e868718e231b463a80d7074210545eb83f112961c0462e8775037e1b048d24687851e094417786ff01d20a6c2ec855700c6) (q (ReplayFast.packedGroup 6 0x17c6af84151ab145ae032805f1b0610546bf516587da37728b1c5ad0a994586293853ca2bb0b041cc4e7180c2017c73851598c7a0d3485551558b6a195a8a9c10d0985446e31e834b22353f967dd821d1fc939c60a48e7122a634ae69c81411a55454e030805f028e354e09c8d529ce301840a4805f1a9634bc09e8d7a829305240a5813f028a39c20a4c1491d22050c73441498276052478051519aba04e46a1514d841236fa8a4c16d0325451636e82f29ceb04fc0a28e74a287106479d51418aba34ca89cc2151b1144ce6bb82151af144be10d82291eed44b6086919d0dc61cbc67c51299d9a34dc10d8eb4a24b33bc8ce511b80c6018416d832ea1bf16d42aa4f8b8a5a15d23b5c61d0c420762388c24f05c60d9237ec04322351b1602490de8d3f1bf438846819f16084c7be450d817202dc2ec415b874a1132004c0ef030a0572001c50d218500061a982550006056c00080090d01000e34f869d0d8a19fc3b58003011d1a061428680825f068c078812ea2470ecc311512180a6132c1f3511f831e04a288dc0e500dd44660ca819901ea430a88bc7530e79445639286daa22704dc19949ed8862169247dc8fb0212043449948fb91f6042c4f6511180c204dc01180cca20b018c10380250199440e350818aa1ff194432b50fd894e43de3218622a1eb011486950ef877a130c39687310e9a1b942a185ff05e943ae1de90e38a5214f267ac5f90bf633d286dc3bb0b2a14f286cc5d721c143560ca8193009602a2864c52d0a99425638c874e9893153c2a680551891423e17081150611421e2de852b0b4941fe2db80a304f941ee1e383d5005d0e2600a8388a0ef077c1588262a0df013c056506b8b0e2312831c529187f14fc61f8750a0b3041c17a5057810202142da81ed04fd413667687fe9e8b401c72d825520253a4e0858cf89d1b077c2a24e079d1a382c22c8e069d1b116c22e8f309cff18ec8554e7d855e098a730c72f0975389e2d686569c4316bc68448e38cba238a70ac53f1a271d343704ce9810202141608ce89a233a240c18dee949b02c45264d0d855e0dac1ca4d0b8dba4642684c087010211c2683c1df1a0b14a429f4cd5810a33546828183030a3a32682ccd5010202146f981811c4134062c9853e99ff14a467ec2350b4d33b6043808319d91f5e67e810b02121f5a67ec781021a1e3a67cc4a1097933de2948235086e16aa67ac4bd19e70bcc677c6e50e6133b6254851299d70204041819499d316c413e4ce383be21d266ac081010a020c7098f45030e39f2663c0bd01620b2a661ccc719863a4c0c28e26998f331c7a34cd38c56195a668c087010612bc2894ccd8cba20da33bc677097933263318808998f39fc0c38e14998706040c18df899830a840e78206997f0a6c6594cbb809e02a265bc1d503ae188a65ac62303ae0da2659c1c7040d32b622c845f1cc132ae0738267015111962328656881312342044ca985320922112c02b18c6412c0904211842236fc10b8fe68423089c10882251b4d32963328ac6994319746504ca38b2a163c57a4ca18cc62e2a64ec5830b1215f45764c978be63232649c663192319745814c8d9912323432f8661159d32365ca866715a53226331865d0cca2b42274c4b109d20ebc3114c7f8a52150a63cc055131931de63580cd01060da263ac45b08b237ea638c72b0ead31be019845b01211a0612a868098db01440924681811e1a048cc4c6b810a0a8c0664c6980aa00ba631c53318c319043114c5f890615641f84a05819602e4103801700dd231e24584089187121462f48bd84ea0b3e07380a885930b3c05b82c891770dcc1718362914b028c0cc488f911e16742c98a06911f284c2cb8a0490eb149c29f48478c7a42aa094c0f502e9048e09480150245208630786568f6f20844618847111e01ec03f84f70f6e21d242fc517089d211e32788211186189403f8079118e22f432b85ad117616bc452875b10be1c6423183bb09f6211a463c65f118d317e1d5840498bb1d143ab4c578c9e195a3dbc7b717d931362d685f487d314c40f3854e87bf0f7c00c83e89897013c2338c49874a0f8261fc6e505e11ede39e88c70cbe1edc45e4c3d85ba0da261cc7290e9214f42fe84ba986f12a42664c3583da0c22619c643065930c630e854f0a9a01541d383e0985b1c943644c2b87ae154a614c5bf0b51309e298802e98471cec39584bc983f0f3c23a4c1787861bec38f4c1382321332608c5310a5e00ba607c2bb23dd302e08d8308980b043c0c64c038da60982600c2c107292fee16085f097ef0b4c1ad4bf180fe01f45fa48218cba231a3dbc75311762fc441087b6917701fc03e85ad114a22ec5fac5290b552fc603e80790416097c15785f490432fc44108661118d2fc62d8807f00fa0b042f885bb0b5222ea5f6c4a30a0d2f9e03f84810ded2f9600a81f297c30e8c213840297b7013c0534bd797d248741d2847497a70c0402881f8979b455c3804bcb830e023a5e3c62b0c4e07e21b7c289070e1a3406c836e9787035422e803f01252f0622e803f02a92efe715845f1f3d2eee02180a6977306a407d8174976b16dc2394bb18a1a1c125d7c0b9016e17525d5c29d136a0b2a5d3c10105ba05d25d1c0d7007e117c0494ba1871e0e022b0c5610ace188a5cec4ff0a4514de29b86228623) (ReplayFast.packedGroup 6 0x212c25484cd09f2041c2f488ce8ae71e9c23087af108616a42d687bf0ae607d403f807d00f2391c3d784571f861edc45e900b0086088c6d847b780fa01fc7e180791c8e1ebc42184571ffa1edc072821d1b611ede03c807d00fe391c03d8f63015602a40c780431efe3b0c0a28db08ae71efc3d384610f5e210c03f80790e2615cc05b8249002e07243db80e71cca410c1078e348f6f01fc03c887b0f5e115c03d807f01ca02b442d818f10a115ce3d387af08c2210c38987bf0b5216b4432857303ea22aa2b9c07b00f201fc70c81ad0e26410c2f582991cca399c124855b003e075c3db8c9f091615ca455c07900fe21ee71a904304123942439c48f054a0332432c7130f5e115c05480170086013402582490532214242dc85b1eb1214603f885110b7216c6c982131f99216e104820d1b79214675d8f7b028a36923dfc7a708c216a42d687af1086115c03d807900fa121c2278be9005a00641d983ab0a1e07ec3df8e131e9e02a445e80e51eba08746b447bf80f601e4389824d049202dc15182a501520d9470d8e171c22185438dc55f0af21eda2d4c7af1086115c3df85b900fe01e403e885b11b6214438a871b0e4a1b4c2d485ab04c216ec292852b03b61edc31d85510ade218624584db17c1214642d88db00fe01e423184f710f60ee427d885090b71974470484380fe01e42da85b111562fc43ad871908c60efc1dd887b09ea21423ddc8cb0b621eea230c7a708c2197c46a483d86be0e52412c65f0cce20d23d9c1e304c117a61a082f888c31ebc230807f00fa17a45f88c290f9216d445b45e98f5e11843ab87450cbe1f242da88b70a521f4a2f1c4fb09ee210c1df883c88c301fc03c807d08c216a43ae875b0da61c642f4825e88c301e403e84610bc6097a230c07f00f21b4438c85e108c11ebe03f807d0f6616d42d685b310c221943d78825185221ca412c07900fa1f963ae86d31a011ece3f2807900fa216c2db85af0f6622ac45388251a030acc12f482580fe01f43648725185222da3f2c07900fa1f944128d010b5e232c3df8c0397e2078c601875c9a03209403c807d0f5e078c4308261185a2fc2412c5b10b6e21923f2c8251a0216dc3f28860904b01e403e81e304c21b3436486df0e4a2fc441285ff0a4e0bc43db8663066a39fc467482580fa01e40f182610d921c945f886cd0e8a14fc2c788cf0cce45644124d018f761f965f885290eae1d143e947e185c60caa3edc10d19f11f4e0f08d008f4f1e9c90387e48bd317a423047a78fc216b43ed8bf10eb61c6403f80790b5e1f4c23185b10f4e01f43ae86d3241214ec13052098b621e9c2d687db0fc22fc43ab87451a0d481e32f87ee99c716046715205845e21d43a486baa40700a400a81f8a403187c2ba51fd8c420cba8fdc2dd06c947e681990390b46401a8fbc3bf18fd18e631c86330c6e2e328fac6430c82101a2c2c5910b0a166c5ba51f3882e40f28f8caf315f216f457f4af38b8616fc57951ef8c8214b42b751ed8b3a161c57b51eb81d20b328f4c59f0b3a2bba8f3c57b0b22163c57b4c9d95de327457540038206000a4adc05f01ca256a5ddc0e5177547960e481f6a3c306b409451d98a6a00ba389c1cf0e253f967f2821323b1174e16385b1059917462e880cb0ba545c614d8206a0c30a2407185e720c1450e02780a49e0f01cc86980b90032100a0e2c06100be071478391711ab93c1e78381c500c2105c8a1516b894612ea0e2d16b038a478409d805f1b01478e1c785f4a3c304e40e2516b838a04e4783841722d5477e2878176a3bb07cc2a9504380f201fc72144138826410a8edc4b90c45475630e8574a07b40f420e841f208d3c1e0e291db020e3c1c8ea51db838a05148ea51d9841a3f2a8ebc18723ad19ae03e81c10cd5475e0698090a3a7474c6ac51d580be01940308d59038a474e09c8d7ea39b15348ccc61d099940fe20a9198a07b40fc81e51cb8b5a43228dec13f1e6546e620a8d448ceb19d424c51b18e6246ae37282f8a34f115432b51a383c6467e17c91899a2615128bbc5b10cad3e7602f91a30d313cb63858424838b071479691891f3a10348cf840f00be469c6eb84cb22ed469e02f8455234d469600e80110c5646928d3c05f1792195a8d2c6290249468e062806300be008491291a1806e1b028cfc1c51e5a46247ce805f1bc934a66f0845d1a513e76206805f0042004420a84111baa1b1c7ce51899e5a0714206806500be008400886b71bb6462420d8f9d1ba14626796805f00ca3772796cf2d0826107403280611e6a04fc7d34f2d9e5a071281fc421207d45de010801107ca16cc1f04f9d899645da796c005081a00840088f2d09960f941f0819b8c4e066a796c06500c2462420b8f9d1e594626798813f1f4145de1f283e10b6646220e2c1c500ca3b94032805f1a7e108477341c5838a105c20c8eec838b017c8bb8d42838707140e18672a33310446ea518f8a5a153a8a6d14d1b4d462600e801119a604927a4c6dd05f115de2bb86110ae53ca6794813f1f1d38a68c48f49030a38a28c4c1870302385a7cec13f1f393c1e03280611e0e04ec74b51858b6e028c23a5181874210f28bec1e1232145ee68d8d1d9a5e34640c18d2c9a37346c68e81851ac5346e0c381811a3545e60f18544a2ef019402f8d45082a34fa8b8c06500c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5a989c01700524c4a994c193032a4c9e025812492b704344ad5325821a33ca3a1c6510e854c8e1b5870ea64312c482e531f890e2fa298ec4b10c454c6e21883b508d94c668528502a5eb429497a5317822e4c560f88308a62704940c95311a0f61532987c713261b0c4c1b15087886e421a985c3d50aa149ae086926aa613121c22753078772422a982c52d25fd4c0e0e48ca8a60314b42a852ff87fa48e297cc64125f14bf62d6918ea5f716b42aa52f987fa15d297bc43720154bd6251904ea5e7005c01683e098c3189c2968c60a5e30acc12e509f8176427a977c2e906c54bb60418025255d4bae928837302ca04dc19452e986c60e54973c29901ce0b2a1a2c34513bd4b961b28367010a0ba2971c083010a0d9a970c169255d0ba617482eb005d4b7e0418081032d4b7606580b905951d0e1b187430c45389e3138e26a5b70f5c1d2844ea5b31c4c96a52d78b5a243296ac37305c6444a969c1dd05e14b462ba8571259f1234201509f818e06cc84f518d8b664632966c6270b6643fa965c1cb03e54b262528500a58f18f4171836306ca1c4c0b2816922254b165bd83bf163d49b645d837324d94b0e1d28452a583053c92852bf8096029295ec5b121fd475e8eb844ea577344c43a52b9866e2b2a954c65125514ade14d85eea56b00ac00c811ea567190429a8622a5631c4c1b152a78c3a184c95352af86d20d941518248a55b18a4955c5af21fd4aa61718842a54f080c2bc5053a0a61922952c05307c54a8e546808d130d4a8631f8622a53f49c463f529d891217ca1d9c5ad07654a6e2d685ec97f716b45f4845309122fec1d952998b622fea94bd0e31cc339843a75295877e4a02949c4a1168d4a461df900aa51f043425e5261a4c22412946cb812517198455e528980aa0f9261cc3bf18714a1e05c80cb058d4a1630286090add48c68df9230a50708cc5fa4cf399e6130a940c10f249631fa93fcbf524fb08cc45d527b821a49e6923874ea4ef0b8c45d83730c7a0d34389832aa4eb27a432e89e6a4e7076c1da895a984f15542a783db184d49c668982f8a37f46fc2fa51d1a3a217d2937c641065d493e04c924ea4db1c4c3f0526b99e61f6a84ac463212a150a934c5bb0b49499e231909521c5499619a90aaa4c7013405652618cba240a891c3b122450ece01680190765477606580b923b9497e29585c90b4949763308a08a4b716ec2f6525983c6023413052578cba2cfa92ac6e505ed494e24480cca4a30b8c1b98364a49f04940cb4f5d9eba09228eec2c71ef50ece1d983a523b9493602680a6a48349047cec6651f39492e3a787510dca1cbc17b92498c021302923c72f098549163198aa8a487189487f524192c2198448e523f95163a7e3308b249d0f3a1c74f81831c0948f60f08874a4770efc84552398c7e15ba91bc65105c6318a91ac3ab090a113a919c62721fd48c624485d8a45f0b8c916c37f06c548ae15585f0a453465c12752278762040c83e921c98270f646095223a446198432e8ab2a4472ad43328b70a30f461c32f865d1681461e5a18663168925168c386611289461e54e86651689457e8af8661230d487e90f92218cca219290fca170cc2277290dc299049d4866014802b049e032c90e5193818e03248c95217805600640925215803207e2909c4b1005d48461a78c80a41f42bc4a4520b8e5e1d3a904c489054a464a903d1170a0d475e1d983a50a99465e0eb81c90a9d464e127802d243946361e790c8a25f06a407d8176a21f1da487ec6dd0e520bcc30084bc98e331c425e4b3b80ba0552599cb3b0b862cca821c5bf0b922bd259ac5bf0b922cd281fc4b30c45402e2518fc317d93ff68d884c09f87429c25d4f9d8cba247a46bc0e311ad3dfe30286569ef712242f84f5d8532229a7a7c6610cca29aa761cbf7215e4642733ce67153a197c54c4e678cc239963338b429c6b16f459c4b29951e19845944e1b967e198454b4afb8cce2d5a49bc9370cc2465a579caf315f524de49b8ac89c2f0f3c2a94dbd80aa11d26d8c06500be215c68088b49b270f6c6b4c1ef0aa534061e7842e9947328c32f865d171d328e8c98b9291bf237c32f866311cd237e46f865d11b1316662c865f0cce277a62cca150cc2276a628c65d0cc62852622c8931797197c3318a1697634634508495ba362130a4a2c65d1535232e4fb865d13e922ae32e8abe914f0a942f741cf839e0a841274893942a1974509487b816e02d4127802902e921e607a812690cb19744ef485b8e32195a000c28900011a06897868090a302044ad466b80b619aa425c419207d210e31490fc8f7f15f465147bb81ae25123dbc03b17951d9e2d785f4888711fc221429185221d9a3d7c03b23ad15ee2bd88748ec703443b1475f81ce1d7a38dc07b0c9e01fc629908318a201f462391bb188a45cc62c86170c1e1c6a3d3c64f0ca205ec01590f3019248740d5800a8e33194400f80c3049e007406090c5221e018402f866f0c9a03c403286b70042193c062921d0d8211fc7ce80630d120a1c29184cf03464424348470f85ba0d8a001c1ad000517a60d68bb08b530a84387457397d2113c25483a5099913e603d807d17ed118623087a70f5e01ec03f807900fa15cc46587bb0b5a229c0f182610d9a1b2436886df214a1c64282846311260ed41df83bb10f2) (ReplayFast.packedGroup 6 0x3dc2941c1e113b92a069588a80a01715fc5c44a81847618a480592ab05ba046c184876502da0594276928294f72a2c5408a7aa5070664026904183324e24054500b84760b749a78c8c90a70714429423b85c6402c11d92b12081427e3b48648a01708ec17192b1201541069708ceb11760dcc1ca82bd058a092400b801f024a066499680a8a0174b8445d8373072a0a6412492e9161f005c092819884770b8c11d864522be08ec332823b161e19744c34b0fa08208ec94192c5161e191432e9223243e402c0f185af126e0ed41de846d14fa13bc84f9130a58b199431592ab258a402e322865d2446402c54652c58a2a19745548a8d0942165c99552838476429e3228944a083322411d503b8c8215c27cfc6650cc6260a76fc4a309422a7a11dc2e3047532d61df93868a432c0c3308a7888d305b42348512847708ec2788521214e457a290c23b0a4213c476f90a70a2a32d4911900b0cc22a2a76fc23b0a4213c49708b09167a1454595843709b6146c27791cf17d20f7c56e83bb20763e7c7979041082e04e46e990f51dbd148611d84f1214e148293fc9c103c6284a853d2e109ba473c45d837326d53986582865f1601386e9c18b708a43457c2908cab930a2ca633089c48a4314844a28c8d0b5e19446699223243e078c2778937077a2b0e5828a878cc229ea49bd35f22d508ee49b823b150e2ca46558ac316a62c745b484a1077e12ec39390a52582140a561d2b11586053c70d900b077e26ac5a38e6113fd386e5888b0d13ce2c9c8534cb596e2402c5924cab926e08ec5438c7182da49425b3c1df26cd2ca649b823b150e2cf45849251029e05b45958b27086e413c39e875324fd2a1e4a28a872446457c805923e950f457c6468b0f150e2512587c16d15874c4c9574a8782da0d941b492af002e1d943158303062e32d424f816d18e216ec0ca8cab0be508ee93b823a95030eec9b7423b9586053c0b68a8126a608ec70d8b0f0946140c39d872b22d60efc3308a86961f4b144df8a1122d6078c39687310e9a1b942a185ff021a0bda540cac302da4d4c9768b671652402c5408b0e96cf2b0c0a784a516ce4a0c80585030e761cac8b583bd0cc213ec536528389f61294281873b0cc21d144bd89d12506078c6824b67894a2b0c0a78b67201613ec99f8ad8a5db4bb499a8b48a5db4bb458989ad165a28041df8e618942078c7304a818cc22a0299ac661153d4bb6976866126694bb63308a9096cf268458581df209e1cec3a28c7f077613ec56f4ac38eca4abc989834b060524de976893715860ddc5b385af213e148c062848708e24cb62d7909f013241ca84fc165213d2d9e5618377265a4e34593865f13824ac462281e3117649441b98233029e0e5428182af16ce1cf29c6c3772707197c5b6532d96b22d145b884a12562494450b814f214f3f0c3ed4ac3a5da429c64685af15864cb404c8661105a4e0c9768365036641ca561c16d1586007c95750a78ca227144738c8d0b5e334c50b81e315864cb404c88e70b5e194466992ab25da429c9c1c16520e54cb62d792c788e2121c5eb50a7942e2d149708765255e005c092810d17f92b0e0b6836506d2424c28b851918d524de93b865126922b0c49b4fc3a14e140a561d2c70ca24d249c684a31f8618ec27d938f265a198453c938315854cb6581938317153f0e9c684a309fe19449a48625265a053c27d938f2722198453c83bd1f86140a9c8cb03267f0ef499f538f8cce197c53e83bd0b224a5a9c6c6512692399a963d277258d4e2605c852286ef05b41b2837506ee4e22963c65126924b1c1be837f27124e34330866716dd4e3655a938b8cbe2ac29c4d2ed02da4abc849801f0a2e03329c3c3bd15ad4e161dd85991d194e0e1de857f252d2c9e25184a5164d204e0e28812a70301a46cb537f8a56169a858c1c921611486328816d095e148495783690c8618ac65b5017a02e0bc29bec9e321b627a29bdd09b0731445e2d291170a094de631f862323b314cc8ec5377a56600ba9bac16d06c9493e1e484cc98ef01541f1802d03ed1ac637a86b08a434b840b684af06ca4abc28985210a3e0df400b801f005a113c9278c76a6e70cdc569534d8e8a1b7c17c82f1020e17fc9a684cca6e30d0c4ee536f98fe10dc3a3936da14a14129b5c71306654da62d78474a5630b7497092b0a6cf0efc93c91f6a5d712c463152b191760dcc1a487132562190c9754c7185ba1d941b483090466041c638536599de1302999d33318fd4c6698c86daa6c7078c9ab5361a41647da80bcd1318fd3f5e1dd80691fae405c33d8dd2a6bf482c63f533595062a7c99a935d877e1284730ce6123ed4d3e1a5934ea1df043487752b185c64ac43f052c9886e4b22970c02925c14d6e0a78192a6b30bac957480180a220029abc1e112dd4d561de8b0aa6a718f49a8c34b21554d3e08d830498e331c49a3534d876a150a9a5c08903294d262d7890ca68f14a42d3534588160be265ac651196a4aba8bcc1e322f209849a1c6d30ea111a62348194a683078c831533f8b324a5a99ecbed2677445c2d253398982482c87153378e9e1c3421252838b3229ba805c437077e45ac805872d029e1d4c9418368a66b077c4be532d8ca24abc1b4802926594cce8528746a66317d433d842ea65f2e640ac532d805a12e465b532b877e)) (q (ReplayFast.packedGroup 6 0x6649d591690ec20e4a9d9c2dd0609470e6188622a21306ac8614be580522f925fdc719032a066404193ab01ea45a4029800b0eb30e94017467588a614bc1d285528cd70b0414041638b5a189c04081630cd619d432b871909fa147428d834926f519d62d686270236195c30c861b099a4c5c18483d703da45fc054466ba466058c37e85ad0c4e19ac32b86170c9e19d42a98c2b009e2fec005910922ba1d7c054467582c6189c2d686570dfa1d648e1875f0ce9470e0b1838f189919d68e1868b00fa013432785db0d0a45741cc81f3015200b40e393ab08ae1a248d0864d00b60a3490e819d0d8e10d423b86748eb3189c2d686570c9e002c5fd80a307661d62335c5ad0cd64b82625c6170a9d19ae026866b066a058c37e85ad0c4e195c327915d073207cc01681c720f24682335c1630cd6312a9d8c04f275f0f84297854ea75b039c9b842a38546093a8f1d39512d9312e2d686fd0c4e195c30b869b0aa6312c0059109871e05e60bc86988dab05e4005466b82c60e0c37e85ad0bb6189c02691c30cae1b54342869b0d16472c335807d031e19340ce8c6d005203cc0f9866f04a20b0402c8699072a0a14884895306f21b5c23b85d88dab312c2d686270cae1a6c8f1800a8cd7470c02683830b5a176c31386570c9e1acc34d868b0b8a01049d681f304a2028c1608bfb0d32002c360828506260e7c3448193221243a415b80ed0cd61b529d6c193275700b4014864f218643a406493a9a44a002a226c3b108994e9e0e39389865e0cac0d78136a643189c949833b8c4e4e34990416382c61bf42d686270676195c30b85532712044418086850d36473c0a0866ea71317143428193137604e433752c5816a4e2219dc1630b5a189c19d92c50aa50cee19d81630b5a01340f985310a994e4e1538206a7230aac2ec5373891610129a7d39313894a4e16d90f686630cc4194433b82c6472c2d6862701460cec32b86170c9e154c229934e964f12dc0b5885e941f2c9c9498b2a8677028c0b191cb0dfa16b4313852f0aa607b413582710cae193c345834f0d360cec94e93730d821b3c2d1865d141d4a767bd8be8a46716b49194163809e02042d68627253a463c9c8809703ce09c413b93a70bde1c648c183cd0b9e00bc066811302c54e9e6258627014607b413b9089274b002c8749328a74341749be93a0a74719049b78622a7234e442fa53a182220c129cfc9df232228aa9cec58b15f14ae651582351599283e95c8a0ea73707748c85399865e4e5e07f8622a72b273411a8a0ea7272e4c11a8a6aa53b16b494e8c4d2723039c8df82c6a71f10542108dc2a71b190c81f53878a9e187c297853106124e06088802ea6fb0b7c170802ea6df0b949b75373a66a195a9b8c50d0be1139627284d90c45410619d865d20814d7e3308984a53b4ba4138935f18964a7496d536f85ce00ba9b5c2a9040d4d7e31385ad25d24d3e138933f8cae17bc99ad0c1001517e62fc84baa6671a6c32b532d85b60c220b1c16303254cae847830905be00ba974c5ad25c3189c2a792c58c2e195a958cdc92026084c7f952778c8612cc1738622a3db2b1c2c68a7c868b028c23843418c420caa19dc34106764dcc50b434195a60d044ef433b86760d128c4c05307c2049416d8776a0830cf49b84db783620ca25a8c853038a197442b4211842208ac11382191b3903de07b80f90c452ca6173832a88d311a47f1821b1b6d2bd68f68af50b162c02540c0cd012e446253dc63116a1289632e8a6888d308541148d9e86eb0dd451243778c7e15c211dc651047618a45408a7b0cae0ddc23485b909da0b8c45d925106e64b84119871302ca0e541c992d5055e0b1419a84f50c2607d40398b29256219749b189910b2e4e02594c46914f608ec540837709da22ec1b982e309ea0e4c970925102ca1c4c96a862d066a2ca27ebd18905e12ca632e8a1113c614a42ca905326f911a6328823b0c5229ec32b92ab09da11a445d925106e605941ca829927120b2a234c4a908d10dde328823b0c5229ec32b92c506ee16e417188bb24a20dcc93b8b29046605941ca8393055e0af419a8249002e00b427a84ed20820f8c22984c7256226ac4cc898f03c23f5c21b89bca563078c9a686cd04b90dde31492ab05c649441b9837702ca4ba49588198a58b08ec53d8a81258a13d427b8a0f12da27844f382e324a20eec594814f13fe077c9b752c58c524aac27b8c4494f74cac11d8629258a4aac53d864509ea13b432e866522be2aa45468a7d0a520d0431990db8b2a414c86d532b94f61914540921ea62714a486d52ed8c5e18cc5ab528384664bb274fc16d0a252ca6254816d255e00b442f4a7b950208ec31484f509ee4b149558e9f243e2ca453d819302da457c0a7931294f74b1411d862925563a7c0c984f509ee2a040b6915f243e2ca40a79283099a0ed480b860114f54a0e8af921f1652127c53dd22314f62c1459283bb2666413a74fca81047613dc31492c525564a0c0b6915f243e2ca40a784c709ea3a7c989d37314f7488c3308a7a9d3f487c594934d0e76488c2828a7b086e3a7a941c4c705c618a495584ed06ca4abc1bf802d10be4e2486a485f90be144a594d28303c62ca2976c4310b554b1611d84f719194ac627684cb031e44c42374f718746101a2d2c5290b493c4e6c58f13027e) (q (ReplayFast.packedGroup 6 0xaac2ea4247840e0c6c85e4147804e0f8a077c65d0cc6257a010ccb7048d002686d814701a650dc0108089033200ec1c18139238a13dc27680790c52218400493bb239e49440148465033a06e435586af0d5244348ab80d901de024404784ff08ae094496182931b8e116c6e2429380f20c5418c83711bc23734219829286e301e422d8dd91b9611ec149c77d05261bdc1b8865d0f390a4e1418293048e366a232cd6f1ad635c402e847b062a0c646b68d6703420a4c8b74009828e034c04483831aba19bc6ac8d3908f600240d0819d1aaa35241c7808301d635442328d5b08b61ebc34186f5092a12640e285e514063582232c465090e143c0ad40098076034c0dc86ab221a455c048845708b6356c243815b09fe143c0048d48a38b051486d50b78c66168419f8649216e4b4a86dc02109ea13dc8e28069286e008427a84f7238a218486d51c5811206648e289229cef04fc73b543d89fe05da77bc1a11ded50ee3d3864ca3730d241c9505385261bda695c3a108fe0fc2010d4370c5213d427b84cb0042414c6958e610b6216bc4c7808d15ad34aea1b8861099613b40c1818728764eec69590db9a7e46e46a15053830e39ce2e286569a5704fc73a84171ce50086a1b81870996171431486570cba132c2768187030650dc69584cb09da13d4010863315c616840348d448043132c27a8861076a198c86d8b0320a60084a1d5053876a0f5c5bf9053172100860d6817f011250f42da802102ea50ce00a9432a1b716c42d790daa87b270c0468b22a1b716b4a1e808d132226c44df852921b550f658f8ad9162e414e294859520a614f2a1dce811d0a105c6964d2b830e060c19a814b1a564eec6964375993e22ea010c1ad010616d42db943b07c600840158374a87706b40418011002a0dd60bb851727ea03ac1ba8394a873051c6954e6f9cde354469b4d2b829234aaa1bc04909ea434aa1ac07d00f6384aa19c02b07c550c609c81411bed50be024842d00dd50b602381f903e650ae2da854ca85302dc83453bb81f64eeaa13c0450249509624283ab02b1508e0fa80db228b0b6c1a48051060943361d29308932f04348a2499586ea1c3c64f839093132624a0c499388f2125a0fdc05503f5262627b84fb283e26242c6859f0b3226544cb90cd1325508610181f2a83f507c9a98998a83f162c4ca864126a25066a0c8998a83b14cc1ff8574a837046c85a54198cba266a99fc62b267d505e1a490b4a82b0d2457253ff8a521d343a993ff0a7d504e3278cd2a82301543ac540f8abe156c81646b581c61ad2a06c18f02ed502e2f58656a8130c3c18d932ea80f11fc1d083ee81df03bc0ce815c9cdf051409f8e6ea80b1ca4384540383c2405aa00c3d30b6a432278dc57d10e93c3609d81391b053bf616986729cdb018c030805f1a9e3c6c77e8223028a3c341808e6ca7ff4d1c0ed823304f54ff61e990c8a7f72fa42d78bd6a7f315ac9b54bb581462ed26c9c5b71b2530ae2d98c2a90a306cc42847b781a61eda1f4c5b507d14eae32893aaa7ef420c0054225805a08921b7c1a106dd4fd615f82b901994fce71381f6a7e316d487f53ef80a642240904737836e1cda9f6c10923394fae3a48544a7d312940ab8502a173014c1f047378946042c25e8737217147468e885eca7cf0a0413f82b9049d4f9645d837304ca0e529f1c0c701921752239c081010e11ca9f0c083010e144a9efc133065d4f769b7938ca47310042e69238a7b7184c30a8104a75f039405453338a5e0f342a6400181aa0002919d3af0aa935460a281391aa120de32e8665106d465e2b4862294c319042ba416382c6298499981ed2466465a9dac4a9095a430a999d3b520824cca9ecc5cf049d4cce9da834f14c2058c2d686272466465c0f790d326654f5e0cc819501ea31b29eac05302494f4617390c2a797185c2a651978b5a09fc8cb93a0a63b14c49dc4a7b8c864c7231cc63914f54e8613f82810576093a8f6c1f1274129860b193b514c20cd49e585ad0c4e43fc32b861b0c9e1c6498b83050606434c08881e923da002c9e8875908e94f2e9da904114c133f62e4852b19f94d7e0cc819502224f2a99fc2db18c547b65b08178a3bb0c743114d7b846a09726a9cfd51cb6095c8034ac780a207ca530c5ad14c2472c3138163158d34e60a48d7b1aa634e2563d0ff17f6195a530c6270b5a43fc9da8163267e11d423883cb23ba4894669935f158e2b4c4e28a1714d64d3c15881dd14c24e6a563c66523da2b1a9afc65d26be457c90f8661158a28a429585c927a708d49cd9115a22a169a99fd33f0b5a189c62b533f8b5a4ed49e8862721fe195c0058b61267d4f465f4928725394f3e1a78fc6a73f0fb45ac4ac7958e4e7c31887718dca1dc432453cd879a12ac266503f8c7e40fa9e5c083005d4f26041808506d11d660438758a78f06cc1b253c58c9e4dbc87b46d58daa1a629e1c0b1017a0b1a9cfc9df130e07749cf42998532092a87bc4af21ed453e32b914f03290ece1d9844ea19b16b486653c18532091a9dfc23506a943368e590cd231d4ef602490d2a77706a409b50ed818e43b2866c055219a0f825b0c94316c1292e2868a4aa77316b42a753b582c616b43138657032a06649da916918011eee01f87baa76b189c32b861721fe2fec9da8552a76f072412653b5832a) (ReplayFast.packedGroup 6 0x390c7ac818520ea3aea0a8c0810046020c7208f571f76061483a8eb8825b08b41b38351017a02ec0408083083204b471d8e1106a62e8471f412d874211fc11c8235046e015c05d80770046020c068803302a2054c0aa80930cfa44dc3369407025a133c09b8ef282a7020c22d8f5a82a305440a990f886cf015c043808100ee02140418fef1c7a3d547f68fdf01a200cc0a8815308fe0e8411b823921f108b6058801320d20db41168d2d109222fc46285ad06ce20344688025017a081c0428d9b046a1f14526cce90f9d22fe01180131a6921261168025017a081c04080230026020c691863d149a13ec27b90ab0696049442481911a363632424c8bf0b3e212244ac7ff046a22521b3c0bf010a020c1b393910bdd34b61168023002634b469ad1590c7a29349a88ceb023e34d43cb87df104604246c44d358026008c08f8025017a081c68d84fb1b1934b61b680b1017a08b46968d35058e415c1a7836d11a208b46968d35106202c405e82c720ae1fac19b8d3b118a009410380bf010e350c81485a30bb240ba6a1c0bf017a15642ae85d91fe9346e04080831a3645043574d41830a387a69dc22d118a009405e82070162020404280831b361dd466a81910f4134d611688c511a2009405e82070162004c042808324a233a440687c5046a41a46cd4d2d817a02c416691591a4508b61b680bd0162020c29691ef14c207fc6d082af1a5a0b2c16690570b6a4564928918f0fd620340ed833d045a46cc8c84d2d86da47bc6d08a4d0c4e02f40588085010616b469682c722b2494446887c5101a08d434586569a5b0db45268ce90f9e415c8e5852d14c219042ab80bf010e020403b80270046004c042808321560c4c18793a918c2131467581250fae34ec68c8d351a7e35046968d43034a0a3c2e5c47f0742172a6d0ca4d010202146d085ad25fa09f40098085004a07cc9a98c3d11a220343e282351b560ac41138831069236b26d0c0bf017a17526cdcdaf0aba366a6c4c1b71a5d348e83588dc9a43237432f88ea8d5f38a435748c9810202144644d1f9a42362468f82531a45362612a82571b1136363cb858d0f1523262da827c8f9f1f3c41848b98c2a4802402cdef0a7637ea1b6ca4d06d91f3e33088ea86db1f3c05e80bb147222e446288c9100a45641c0882306da18f405e8013004a4d4410381f91b42083c6c648b994721f3c6e1855d0b0202f405d8025116622e440191590702207c1b682071b4128e604280831471361689c8d849b5302f405f85d88feb366c2d18da88f9f1fd43e780870106144c309861d0aea0c4c6ec9461215622cc2cc88549bb342ac6ec47f59b8602fc05d80270026148c3fa84ed09de0f9442588549b73132c1f247cf8f9e377a2e5c05d01ae172a408d13707e11fd605f80bb09e2148a3e7c63b2156020c042836722b20d2c6dc88110f9e200c2cc84fb0fe91f3e009802503f20214041836d103e517c3e74811802600940fc8085010622e440887f128bf0784a2f4db9802600940fc80850102363405e80b1043e36e4a3282c6a8bf35941a98d869bb337644594ddf916637642cc946110a930f60428083187923363e088cd046a20226ecc59311b934866908d8704b236aa6e1cdc328be23440428daf010e37642d18ddf116602fc05e85d51c425184437946310aa0eec6e8545f8c7642ac04080bd0162004c042802522b20d2c0fc8d9128be09e4a32c5d304fd517e9e1821f1b75370ea2f8dc30b0222caa31c027002621bc1f3843719da2272a30c02700263884740842ea8bf23146e1c0bd002600941038da30432083c6e18d910c964d440fc4c278b66309aa2ec5b30a99516e2d8890ca8b30f5c8cc8c2aa8af515412192eea8ab00bc0b992e4907b20f413e4d698b6a0f746b4545384fe039c05354518a62079c61553f18c4e4fc2a21c6270c56510aa26cbc9289a343a9a1c2632686150aa27c67b07315126a2489f48ef7105c20e877a9a07197450a477b8ef6340aa26c4171a05512e32e8aa8a8930efc4f35447a27e15c2a22c65d1661510e13881f4a88317fc17850fb869e33923bdccfb00aa1dea37cd0fb0df150fe31286290c562b744f0810f12451dee31386290ef54f76064865520e54f1e32f8b80a75f24ec0868902a38b041c314862b23894b7e3308b58a59704345055207821a27828f0c5cf0bdd471696f87d6a22f190419947438e8610dc82a85fd240d1d0e21b911686b70b4c11a835a8bd30d842f48742a2df18a432b450b8762142c90e514d81ee00ba886d1e10a2524a600b8928a1b7012c05650a18b6a07b48c74fe78b6a153a560d3dd005d288e0d693c693032604560823514453efe7df914d1b2d3efe7df8213041a3f3a7dfcfbf043a3f9a745d32d069d3a061f384f507c539ee32b890d1bc318ac1a74dcd80ae016402e8d589b97068c0ce8d4a9b8b071c5e94d718c52315a34fc39f087e1a7c1e14d6f80864eba6b6d3a9074a002a6b3d08b094242826b0c48f052535762d985549ab7061c0c08e108683184c1a04d5584ae11744c442a5854a093a6a8c3bb0a791abe3578dfc8d531aa46f846af9d2e060c74046a99cf6060c74544658d521192355c1dd03be281a354c58b0b2e16745b94499808e4b2a232c46516fa161c5ba44658b02164c5c444338b322df21b8c3010731002626580088527)))) (q (q (ReplayFast.packedGroup 6 0x1f343e047d188b2264a3e6c7930582189431587cd029648423e6c6290c56051463687ac8f831894315834f208231923dac6270c560b0c2d88c0f193e1e6e04088eb04fd1e4e312862b05820d3c3158625058241043cd879301e630bc3d8c13f18c91e4e3cd82c10c5618943c947ad8c4a18ac1a79041180d1e6e00a82c305821e6683487948f2f330465f827e8f2b1894315834f20822eda3c9c34f208231940a28c068f1f24d408688fc88d3084423492b08d031a048998d828f1b043408589048f171e2c7b5821b1ae91e2e111820f1aed14062518c230a011e0689487811a8a084c75e4789820205d23c0c80d042a34ca11bcfbf0f0208dc6c24783840e0cca3c0cfbf043e088c1078d9c8293278c33089ce827b052469c94391a5e04f46a546af882e103c6eb459b845a17d22c1c0e900e908b60748072836b014c079812482bf129c95040778baa47ba00dc0770d5e06d445f815f06a2006c3c581b500ee0204011801301061e2444e878f112e166c2c1883f11224c040ca83d30241057e00d815f187a1ffc44e8889282e1e0c11687f282bf006c0da86af017e02f404080830fb21f343f18ced113a45243eb87810f2e33542d185d51d0d006e011801309fe006c0af8ceb023d006e00d81b500ee30f42ce8808803713fc00d878d02bf02040418191036a1abc3e8815e8f1b006c3c4c1b50f11006e0da86af003602040138013004a1e3452687e726be1e6a3c7c78b20ae06d418088c88f1b0d443c581b500ee008c009817f023e048482b84730cc61f04466878f10cd11ce2d984728f1706d4456478980ee505c415477f8946042c25e41b599d606d435780770cba1fc2116c077187a2274a0b8ced017a02c400987f9021606dc8348d2f0b2e08a4401822d1d1d06d603b81b5113a1994a0b878919aa30f43f9877f20ae209c11a87ac8eff30f43f987930f1a08d441341b580ee38840da877f187a19943c9878d0f2a1e2c3c44795802600940fb94148f17209c40e88170f161fca3c9c07719d2165c40f478d80ee165c3da478b846a1e3a3bfce210d5e008c009877e836b38843578023002606d43bfc11f02bd06d62d68e2120ae1e2c0da878d0f3210dc042808720ae1dfc3cc8c3d0f0608d465c85ad19a506d661e8087010606d4a0f87bd0f5610dc0ab8c5319a506d661e808701021e4c3ca808d036a201c21b8beb19a506d60418157046a06d466947958fee08d44314793987a0214041878f0fee055c6238cd28f1f021c0408085010602347238e13086e055c403478b987a0204042879310b21ec4046889517ba334a0afc7d90f021f543f1843702bd1abe3ee878f0026008c176878b02fe047c0af80bf0162020401380830212388427684f5080601bc35787950fbe106468e47df8fbe10dc41d47958f1e13d403b87950b2a21323cac0130f1e020c3ee802305da1e2c0bf811f010213d403b8bd50c52168432b85ad1089057e04380810106057c3cb8f4b030e38623c5c78f00ee02040418795032213d42d0878a8f2b0bb404080230026020c0ca811e8f1f0bb403b80810046004c041812503221e3c41185970f29208e3c787dd05da004c01181250102020c0c887d70f2e009c7108e81104631d442e48238102020c74d8e85030638023c7c0770b161e3a3cbc0870102020c0af8e828f1f0bb404080830026008c09281910fae1f7403b80b1067e41a43c7807705da004c012879710ee4bf40f98ce9106d1e5e03b833f05da020400980250106238c3cb866510461aa4674820f043607cc6984797817a009447182068f1f1e5c3c788e3a39649cc97e47dd80ee198c3ee47df99da13d441f447387ae11ca3eec8e300ed1f4603b87e70b1e166c2c187dd0fa246343ef48bf8b3a1f9a456ca4d117e22b2526c66300ed217603b859710b928de0408085146d23ae009802503f120ae332866310552326058801320d202f41658077010a167446683471b5a08a47fd48bf8b2e01da44ecced00360204013802300260094090935f0249222600d8081004e004c012935e90df10dc99d8500909316bc2f6480d843608a475a47cf8c7649923d0c25704aa3a9203bc077017e009c3d084f109f6100a3d0c0771a4219f43e787c51c4221bc04288d10102020c67587a1011a222440682351c2623ac0ab8849113922260419250909338844378ceb0f4202341f5808701020214676851527c2220444486210c6e4f2440682351c92391c22c8d668cfb293469042398b5a4742116d057058d04b630a861f0add034620c903c80ef08b400280bd016204b48ac807726a6054c2e9890c80ef18f48ac9351016202f4163822b044608a402b8087010201dc0098085004a020c0f982391f8e3f347a88fcb1c623f041038319062611fc1d0841901a2155c7888fc907e2068c147913c86db344473c43679c3a3d040c28e88847302f40588013004a0b1c0f98237843608a41118fb882a702040098085004a09e446481f8825b33ac0968a39101904b6468822d0456088c114821b017a0094096820702a647bc2dd87cf046e1f1411a8d7b0d9a1b2436f86e70e4a46442d387eb0bfe0d241aa836b072508de05f80bd19d217520a9c22d00ce377a0a8d39b081635ea096c7a1045a0d9c0a88153025a0204011808501063d4c71c8fb7030a41d47594153810e020401180831f7a) (q (ReplayFast.packedGroup 6 0xa3670180070aae15646fe8e010ab637c46608df3003622b411f840d085237ec21f8485227e0a0e10f8df4847f01bc50287f2800f38041008dfd1c06001c6fa822d040237f470180071bea10542ee88e3085a37ec06c91370e42264c3e88dfe8403122c701801b00be00345e88bcf040237d410a821f044e37c46f78df7008e071c01783a3075a0ebca1682fb051e188c32194088403380c00d88ad01d244fc4138df08387122414f8876825f00343cc40ed808e434a06cc47b081e1ff2057c47b107623f2006c2951bfa20ac06c8de9002a00346fa8ded027e421468c400d801a00c641f8df0801b00c41508df30552381403e8283053637d441b80d91bd201641538df9034e435c057800d019603b4456916d0d2100360068deb052a37f427f850f088637fa018ce0101b237a40978e0500622242097c00d1bd6040c080802917a22f3c5d04031852a37f47018031000e37d2006c12f1be208fc0068e0501b237a401188ad053e293400688ec837b13fc962400d852a37f4241812f1be2157c06c814f27b637a40d1807b00b20a0c07682e7065e041419a849f05d21a3486b869121ca1c1c268883f040200340de81c307e21ae47008069082a08c2097c029025e0a3441b91711be90a360a78385051a0a84153829b1be637e41b78df4851b04bc1464385852a37f406c801d004622b423b84831c0a0aa406682e7020a12dc25992c486df03646f4807b00b20d4c1b78dec825f0a546fe882b01b20a540a7838505d2158c6f481a300f60164141802b002a007401188ad17a22f3c4d99081025e133c2478523096e4e8a1c2d3db025a15bc30e8104864f0404081828e852b005414a8d190856434a14ac0d9112d08fe41f8df481b3036411f8df5053637c441388d71a3108fe11f8d190452380a11fc0d9016e293a07ec4ff2439036607e8df901b237c418a8df70432380a07ec0fd091e03646f880231c0605864568215043637d443b8d1881fb0ba470280fb1bd606941b580d91be2016c03d80fd050603b40158029050a37cc0e08353052a08fc2d18dff100a26cc34e816109fe41e214ac07b050603b4361912b0d3a47040b08483090213fc6fe90831bfd0a161b2824e81b303ec6f5807b01fe03f41418bd1179e0c9418c8df91bee069414a8dfd00ba0a3452c8e05050a073c2418df305d21a3406c877d070a37b2174c8e31c010a5607e80ff17a22f3c193862300521594103428f8aca15b4311428d8052081a141c28d0506381414b8df910de37b2141c48f05050a1617380fb064a0d92141c28d0506008c01488ad052a093c6f98285051e37d46fc88770cd10a560118283003a0a34015801500522f445e782e9052a2e861038a598ac6465a14ac8ad096e12cc291428d850600740118029115a37c414a8287051a38146fa8df314b2092460785d494b337c414a88ed891e38123ccc8ad026d10fe23e8dff0f3223b42d1839f087d293643b889093730b9495392b2932737ec6fe839d08f60174043840d11c622b424389931c0a37b4217805f01d221dc89f8c9f053a37c46f98df90abe068440888629327121c456829f10ee10ba49ac2e701fe477247ec8451c0523b64718dff0f3222fe23c8494915b22fc4568d1891c703846f648d78436380a466c40f1371232665b824e917f06c444bc8971bd922b605a8e03006237d410f87731bdd201623e8e008df712340ac46699a320c941898de9028637da018c0e920d2380c00c8031008e01244028dfb1c06380420d80e900e610ac6fe847b073a19a438086fb0786115c9848798909b03a414d884c8d270804349812e913b179446b4897827e37a244ac0fd272d224668c813f1bd9222621580ea90ef017c07480cc90df0c4c19294311bd1219e0d082890ded218e03e828f227521763bb8c688cd30fc462f85570aba38146f8866926d5038e071840f0e421f442f38e0290b306c409b483b881e37ec024883a83a32f3c5e88017005a074c0e8842b09c2100c05c806e909b19a4103484581c6179c24d450b890e142a41fc2151c0520ee20690d2906f037c6f646d98b5e17ba003c47b00ba105411382151bee37c41898ded1bf2068436c8c5f000e418236cc6d9106e089c6fb8ded042a37c41898df903421794071828b056e094423d805d226e44ec03e87131be520de11382151bee37c41898ded070e37e236cc4150bca038c23d8a590db120ae23d8e00904f380c107867b1bdd208e2d790d4903b0c0c85a881780a20482270c4e109ae188a406ca9b123a043c4ee47ffa6de30ca3f8c7f111de043447647f18212042c4b347c1894a21ba3dacf290296050c78247998f323ba422e8e008f33117c22c8dfe8d3f116434f4793873a317a15dc7c105821e543f8880d05821ffc3c980630f82181430682c3057616c41968799002e010c103827f0bda17349ec837f0f69203602388089007123440148098c4e18ac0e381f890074fe42b5802d02b11fc63f887938f26473a3ffc6251bc11fc6312862b05820d3c3f847f3803210123f8c6050c1a0cba3f3c3bf09424ce23e0c7c10c4a18ac160834f2082088c67247e380aa0f9a3eec6250c561f723efc6250c560d3c8208be28fbb0d3c8208cd68fb31894315834f208233723ebc6250c560d3c8208c808fab11643e885a3087f1c7c633843e8f9b014c09347c18582) (ReplayFast.packedGroup 6 0x11ec24b4c5383c61d2436e94410a7d311e2e4937e987f08fc2b84c3589524d32526c1f503f216c48e447d989be4eea2f5c48f0366065404187d9033203d45268c350bd618ac3148d612136509c07545eb949a30d40d981950fb2066407a91690106123c1b980030fba195c32085eb0c460c349bd8d60949b06543ec819922b245a4155848f234a29341cc940b0ba9293600880f516a20d2427a81248fb30aac0d98195091e0e04171865102da066429186430fb2017c030806309da0cbc8d28a4d0baa502c11b47dd891e4e423ecc48f272230d424781b3055606541c0816d0a46190c0cc81690ca20b8c04187d90caa17ac3ee86228bd747645d780450bd603aa3eec2ab036606541c0816d091e135429147d9855606cc0ca838102da1944486848f0a4606641af81690526195c27793fb0c5618a4313847118da0f7c13f87d7208239ec3ef87d90fba33946aa8cae986b33ac5014c238c3e0b9c172907b22c52456084810d12292fde1698fd697c70f3c6ae4bd59baa116c6e94bd19c0e3cba5e7c053242e0f925d0cb9908052dce00b8029024129361808c6d0246281607a819493e7045c08891d893df014c4c649b3860231b23c7c78f021604244f74993832a012c0c9494380a201340cb4939877e4ce2480c0f9242523f616d933f26ed23b62d88d7091c730440f6836e91af07b499548ad81ea05da451cfad08ba38b2053c04b014d227e1a590b4912f2e6420345958b2e2bc22c4c4b7096a41722c2c62b26fa4ea4311412f825e161444b85950b122dca44bc58516fa14e42c2900a845f078411782f89123224444b8d79041a3dda44bc21d041235da448cf6f1aea084c7b5486f8f26120c89e48238b62208a41fc029002a07da41dcc110aa107fe0ff8648906f0efca01482ba4a222ec1b980fb19820cca413c5b1058217d2402d37d06111fce1df853c8f7f188498a43d987b213323ccc52d26151b0e8a2941489b3045c18442e985b60c0c61981eb026600ba0ffc4d90c5e17ec2fb82e916ba07fc500859703c20cfc61f422f9a2615020ffc64503fe505491141ff8c5e18cc5a4863116ca0ba45ae81db03fe165c2bb83eb07fa2dac5748d0500d21b0c3a7870d084507fe317863316920d1c5ae859703b607fc5b58d050ea21afc11780690f310ba6317863116ca18cc5a4862d0f7e280429688a3113e15bc1fe8ae90b421a3c97e85ad05d211543be47bf8f7e18bc3188b650a5a189c45186331692227c316833f0ade10041fe8ae90b4201a43318b6f25fa16b48e582e90faa37223dfc62f0c622d94296863306ee2d2226cc62f09b228042dd87f30c622d942e68b6b100a0cfc97e91cb00aa076c2968627114618cc5a4889f0bf618b42fb87bf09de2ba42d082f10dc21d4c3ea8f8b283a4dbc413802f03ce26b42d3823514a619442704827a71a434c22a47d5861e080c1898d6d10551efe317863316921efc31784d914021fcc3188b650b9e17345b58805067e4bf48e580550a5a189c45186331692227c3168ce70faa080c0f9882710574e3442e48279146227c17182e7063e147452982a5150205d4408d01f200e0d4c7b447d58c5e228c3188b650c662d2444f862d1f1650749b787d4900b18bc5008b5d067e17ec2cb87fd83c2418a3f9c62f0d1d1b0e1de86c28fab18bc3198b490c5a138c19744d989b218bc3198b490f7f16843ccc4ef15d1136632284d90692488a3bec2db0a5a4c8497e46c389da2cb226cc62f0c5a18cc5a4863116ca198c5b785cd068e136436188a3113e280a361c62f1146227c32286c32445136616d862b18660cac2b18ce709b24a4a361c0b526f51ae6a0a86ff12851a761d2921c8d231c4c88b468d8d1a042c08689008d1b24e408489f28cd319a4498810913d519a6085810d11f1094e04380630552494a0e1c1c31ca638dc1298e4a8adb25740848a128ad30b8c9e844d18c26188419644858c4e4552221c0c7040d10fe16083908817358487040e380c6038a1f8c2e1022230d21c2c25b08160bc21b7c5b50aa50d160a78bf685d319ec2fa42a18222064a14ac1eb023a0c22146c65122dd0a0e2db8344847f187c308832a8403119c96141d181ea50320e1c1c31ffe095c7e741c384b209547e241618536071c65f82c70596508c8e58055282e07ca097cc9d0f7e479c58040af85ba0c22003c0af000d038e0e3885c815f137c09740318746100a003cde9000e2242006d0bd040d001e0e88557001a001c0e18df4800f380400681d10aae08046fe80071c0a380c00d805f115a11ec20a80310552033424480af1bfe1c841d08810801b07442ab82011bfa001c7028e030036017c0068bd1179e03a46fa8e0108f610540b08df10ad2087c1138def1bee011c0e3830f005e296442e839b076237ec1f88dff226e038a0b0ce03017202dc00d816083a3380c00d81d11be208fc05b80b902c108fe70181d1000e381400d805f115a00c48388df4838708046fe80071c0a380c00d88ad038638046ff88e308f610541d083f1226e1c8424a942f18e907460038e0505524dac65980171bde41a470180e90505001e701801b00be003400385570ab615646f88dfd198237cc70088e308fa17740e88def008e071c659802f016e0e6c1d183ab047e37ec6ff840d0fa9074670180070ab237f42ad8df10aae0a3405b81d1040d))) (q (ReplayFast.packedGroup 6 0x1647d88fa11c5a3ecc7cc8fa71f1201e414581a710dd29ee53d8ac097a32f448614e09970237f632f8b7c960f10b40e390b5025928ee2528a908f27198c51d45e98cba12d63318b2288df193c31183b1896e12d40174285800e3b6c22f8ed880e301c41918319008e41a405b8cb30c8202c433d842d1012071c02f812d060a03cc75e802f07fa14449754071808e41a405b8cb30c8210b40e3807126a204b6023812c80e3011c83480b7196610b40e38071025b07e4296942c80e313d44a8804720d2017c33d80b1016e02e4659812d06260c3c0388641038e20242f4851108de071c404864107620a14227918d01b616dc13e43b187624cfa2f4c3f927520c9a237c071025a0d24180830f0626011c83480b7196602d44a8867b085a2cec005846f0c8220240cc87930e1e17a45838663151624bc15a81b71dfd17a62f985f50b6217a2583cb07151224b408581b71cd11e4e4048793192d0c9e1fc8327005d1e4e52c8103033205d2038c12d061e011c83480b7196602c433d8809038e017c038916714b237f401792eb0f2537f60239069016e32cc03880b100be202433d9167025a0c3c1808dfd1d0e49dc962407180be011c83480b1016e32cc096830f060237f432080709bfb18746fe4e078ca646ec13e4bd18056040c2c24b3b9c0e2f4459d8e08825b04b4480c42d038e240430f82db285924060239069016e32cc32080b100be0cb4480852d23b203d477b4901808e41a486580b719661904058842d1012071c02f942d0c460c1474189010f2712d4962412d808e41a405b8cb30c8202c44a8867b085a20240e3805f025a459c2b1942d05b62964825830501ee0654090412d9df204b40239069016e32cc320842d23de036c12887930a6615ba59dc45f1e711e4e0239069019e02e44a8867b1e663cec7928e0d1e163bec79f8f371e0200fc0ce847d05162cea096c04720d202dc6598641019e02e405889510cf610b420681c700be3be48f7812d0ade382c0fc8ef70a66476478081110f253c0622b8e07089e3cbc22f8e089df3011c83480b719661904058867b085a20240e3805f0aca0fe4a16936f065a440474183048f27011c83480b71966190406780b912a219ec216840d23de15bc06d85331c16513c788844f0f25382e70580791df11e4e2f98f011e06125439091370f26179c77981b712591e4e7938f210f263c7a77ccf091e7a3c8c79a8ef91e620a2c02e819d10dd3c462db84749e033bfc1138f008a2341a405b861722ce15ba142c713050a1444464945724393c0e23d847d08f2411277bc1c7060a07e2779cabb0b2e2b3a778c48f0a45337e23e8cde9dd350a41034ebd81e646a409b4ebb8c8247bc2968b991d05102e205800a9b9713248364d638996048a6a4cdcb1ac6067c6a44eb99d72068c0cf81a71e8d3ae675c819d034a3c0a75ccef71de13ace2d481fd06553a1e25b8104979b23345e68ba290e70214439435d83560d743c445418a4e07842a04e8380be01148a64e7b83be4d5a73cc9610cbe2572729cb550cbe2d6244ec47d11391e863d080069a4306bc1c990ec9a3b348468e4e49a36608c2721c5f508e2039c71d4e41877e49e43f94e3f835a121c862802b244938ee238914308d938a60f08e290b024aea71cd2b50ae5056e244815a9c632e842bc45418b021502714c33722f9387e3b8919c828f004c0a3469d89121a7270ec6610cca239a70cc381053a48aa708c2ab070138163c6893d021227da4eec86513b9380e1f49310999b167448d4831999a20c26c2c4d1054e3612700c0bd26de38023e6d0890f99380632190f10ffd271e084810b138d37fe89290ac93eb4ebc085810913e937f608291d89bf73a747868f0a9bf3187c64f4df785a61ff26fac61f05ce4c426f9c343067a275a6f8ca950b922a5a4e5ca411222043c4e54cef99de0bda152c61f0c2a186c3108cb7039e0a942b844d3894a134a415c2e710551abe20a86ae82bf18a40af46b588fa1ad25fdc65117f5307e2d98c1e847714e411d4001834a00026f7c47f2301225e3048896919b11ec46647bf823a1efa6f6c5b72825099e13392e69bd709ac8584de9808e036a6f0c5af08d918fe31f941c8c73191431c466b8b6219aa6efc079286937660d490dc9bab183c30b85d10aea123432790830526002a112c02704490cee16d833a9ba742248c44dc385ce4e626dcc5b1274136be17693629b5b18ac9494dab8c9e43da31cc62f0c71368617292b28a2314449134d9d87460eb42664d9b8de611c26c6c0512165362628790788f2710443c94d858c2647f26bbc5cd07f647ba44bc6110c3e185c44b4d75879e11b26b3c5b122dd35861038cbf0a62153a6aac2c5189935460e482a4949b16c41608a4d0cd5352e6a883bb266d350e10582628897025c07542a98a5a3e2c2b782a9089534ee10181d89a7316dc8b74d35894642b42818d2d820e4d6a5d8c52d185528462db90fe93b32ec4508866122b22762691cb6f02ae257a690cd21171217245c74d218b7e170c5c24d1d971a2e542de8b92923f2a74087891e9a3707b49964d1989962f3a689c0531b71344629692a099d3014c26590890249337616982f68af749c42bd47d383c249c43e94cd583c2160495d82f8993f0cb419782a7001932767bc8f19027e367a63ac34b15c931a616d932098bf) (q (ReplayFast.packedGroup 6 0x1960e280c300ca197442b80c311be14f406180650cba222c31981c502ba02cc00e801109ea220c06081210f463a4c085872f0ede192441387c7014a001c2cb808d1b6221c2060c0c300ca1974441853d11161c6406280c101660044291856322920664407912d0fda18ac24d89b50151158e38c8e27116a220c08391a522ee26d43e3887116ce234a29ec4ef0a672d44061c4f70186446c00e8011024a39c2061c34d02b9019642984f501860ed4429806500be10ba061c87d0a66230442984ef110e422c396874d0a7a21ac0618563115d030e29980c50186237c2d685d90bd914f6032805f0a7a3404457453d8a4e160429e45638a4e16043f9453390a60194031805f0aee22e447385bb09de13d4443887d085e18dc1da908b0e4e1de432d806300c20dac88b415d80be02cc061815d058e018c00f8563046e1d843c0801103e601843408e6f02721c1c10a8e6c86c31e2c7ba8d83041a3df20aec15d06c20aec2d8885a86c305742d8871900c6017c008801f046e2f1c32b415d8ac6030c059806300be007c166823702ba0d8437c8bd311521e0429988d90b2e1a04383c06100be04e40a28d5e8df3158c0e28361109e018c02f80c301660b3411b81ed09f60d3a1b0c15d00c6017c06180b3059a08dc2b1836103da14cc1a7436186c20ad4031805f018602cc16682370ac6018400f8bd31cde1a020aec06300be030c05982cd046e158c0e28361003e16d45e987810df2210445484fb056a22bc2ce815c8df3007c2b1806300be030c05982cd046e2f4c0e283610e0e0ad442784fb0df11c1e02f80c301660b340318781038a05742c98597109e13ec46c415d80c2017c6df813b1e4903c607884ff02b91c16086924905e51be633288d88d5f028c2db82808ce316d448645e5899a188418245cb8f6a37022b1c8471c3a0d82299c719121914463da8d57028235f224dc5b119a50d86419836109f6204a1b0c65d105903ee5dc80fb03524b52010c62306c2008223fc47f16ea166457b447f8b1a1604577441388fe37942099046892b3f8410b8db288ff47cc3578ddc886716cc1eb91cc8787040c0c9439d8a62071c2a7436d88b61d8a1b3c36d06ce061c0c08e0e856f1b4c6bd415582aa165c8f485a115d905560aa8433160105562c991e8825b0f941f085b3231d04ae1b8941681b30004076409388be00fc207839d01b21be41e14071817630f41c0405993860ac45684001800210b40238809038e10ac33d9069016e32cc096864105fe144424a80db02aa011c0e38809085a000483480b7196604b417f8301085619ec320851100e204ac24a80db04a2155c06780b912a21034788890108fe16ec2b78533089e172c02c8093056e1a0c0a0900d1746393215bc47d0e0e1bd424d85dd203234ac80d40939f0e388c0498f8480b311f414585e519be1c8c38e8671056e0d0c02c8705033e158c7c8470597ce1bdc03d8f668b9701642e5828b0e0a3e4c81890231cb2067c2408bc08e0b05041138fb08b973e240a090108ac73e3c71280931f2511fe038812b0002071c216804720d202dc659812d0602190440482ff085619ec288832d092a036c4a88f1104a202e420682930aae15bc299844f0ac611fc7d58141205d11fe23f8d2b0e0244dc8ab87210e0a05042e590268e0b3ecc7c688451f69172e80a8bc31cb9158e7d78141206912560588ebb23962eba000c1c7008e3ba421681c7025a505c58381c7085a04b433d82fb0626011c404805f000219449718365069641a44a880b5092a325a280c43725211256320856314b211bc0cc8704889b2c842c98b148003011c3208b07038e10b4096867b0856144440482fb0b96188c24f805f20d202c42378951069612540cc850100022a6c5148ab3123a1dfc144c1571f8500060238641160e0c4c0e3842d025a19ec215851110120bec2e5862300be41a4058846f016a02e448d8951069612540cc80cf0a0200046f491cb0cce2d045338b6d0e6e2572142c2b1056a2702000cb07062601c40958eb9085a19ec0008557081a09441448155089a0a122e5cb07038e10b4096834b0cf6158c64b4495838e10b4023805f0b510a262db867b12a2073c13e4285892a001c14282891d8e3b24049c03f01250a2603c838705123a5c74e85cb1d310a160c88cc31dba0a1476285e7125912560c8812b1d7212543c28cc31cc6393c72f85e7195a24b23c2c0590f0a01fc23c81391c46418471747859c560e1c728449580b200ec09c80930f0a3e5a049c47908b612544f880928f0b3e1c7d28bbf05121e1254cc07d00f201fc723491b88de2f42280c665160e071c216812d05f6011c02f84f5085619ec83489510c8202c40cc8511158237a48c691cb18c216243318a9915922ac4544891b021610dc2804ac18cf6055464448a382164d9a437d0c90ca631822d4d04b0999000621680470cf600048e580db02ab16c42fa4001808e41a406780b501622c1c0e3842d025a0d2c32089510cf60bec189807100be10ac28894170c8204ac02c8809038e0664437856314b211bc38291fb1d722b047d08e9b1c5a3e647d38f891e9a01040c2800105123e0490485a911463eb4128847f02a92b0609c8ecb1dda3b6c7428007070e060c666891c90df01642068ac1033e04e47658eed1dc23b6c7728eef000e0a2403c886e9583) (ReplayFast.packedGroup 6 0x3a16a0a9417022a203a72fc61f1cbd3a0e00d85550a9e0f744604e8181da4ef42aa4e5f8c223976197832d073a4e4a72cc65d1c7316849ce4e238b5a19449128e19189a11c413890ec9c1b04dc19649ed909216bc4f68e428fdb19443f648ab8cca22aa701c65100c537d642485af2462390a4f6c5bb13d92c9e84b927695d700b400c81f68f1b005405440eb81d6165c32e878c9047121c736478d8b162dda0b3c16721a916562cb85a115d503ae6fa8e2301d6165492880f511760dcc1718641104e1c4c8e783328b2b39646fa86411c4603ac08388270b2a0dec28c8e8307260cd432e8e390b2e39722cace231bea03ac72c88270c8a3a143c692171c061654413878d242e3a14740801b09de208c41685230be62c9c99385ea9047006c05c848b1026397c07a88229c07006c1ca88e71392146c2458e3109f91e363208349282a1b0c3c680ed284607dc7068e029d0b006c42487670b9a20b2741c2db06925054a11832a9d03048c5b994150d8607da738c2db06920cb2736c4a9221939a62e684010add3836320801b0c560b6c1a494150d8620fca11892d06620cbc2b88a611c1a17342b0882d02f1398e712832e9cbf4f54a13842e8f1b190400d8349282a1b0c41f942303ee24b497c8e028ec3006c41691e1019903ae6fa80eb0b5e388c00d8827237e17d42f682c50b9a03340d68519258e064c2d787611c8503ae7118df5104e03ac171837324a222ec38987d9222d03ae07584ef0b2903ae32386451cb213f43c680eb1c46505c731842f07f6148c0d681931cbd398e4a881991cbd1e3628a8df51c46505c41381f51cb2191400d84fd0f1a10ac1fd8519105a17cc40182368f1b37d471186451cb213f40758827282e10bc4a881990cba38e43c680070b2e39864a789b1011a2c5a075cdf51c4639641ef84ef104e505c36280eb258a32ec0cc86910c8e397e2cb88fb0cba38e472ecb5d14ae37fc50440eb8c82006c32785190a2e20b42f98e2b072a0e64419830d01d61ddc0278e808d230b8c1b986909cb313d42cac65d0b29395e41985f28d23494445d912f0d213956320832b065a081409891109ca318a432784a90c45393e8d081789c8318a43f988d8800300042174e398b2e2cc2718d121085d38be00b81eb0612012c6dc4e2d86fa0dfc0664e2b8caa17d2112c0190449389616d8315026e03cc1824e238cba19942cb8abe9b6304746d847c785c61f1c1b24e1d84f62f4c13e45958b421652707c2bb21d9383630e84e714c1382e52c84cc9c0700a41728cef865633bc1974e018cba2e2a6fac5971a51163e694858f0cca3bca6f4c0f502f536fe1a4941a96a32d448ce4db1822a00ba6c6c373072530fe320829d053e30fa6bac6630cca2aea694c6632369349e13891189a4b4eec1994d0184062982677c37b026d337e32e894e999b03cc1974cc39b864e2265bc37b01991d8e250810f0ec532d6258891a995b03d40904c6b8dce2522634c4a326ca467261cc5af2825309e32e8c238cca29f2608c0a30329303e6498e6097cf19745784bd59c724c225e9c04d03f12f4665b824c978744bc1994bc188ba2fd23c2c2f10dc21d4c3c29298977f0b142f84bb98c521fb2575c58b15d5141e881850696cf46742528b5182ae4c6259dc7470e4a4d1a583c4a71235116e11a8bf487b304141ec802e85f70bec42e41c5967607140a18b0716a2116c22c8e5496a3408422f8e56838b0714694845908be349a583ce59206211748114b01a2120e52576c0e705992b2630e86211c612b0637e819895032dcc184417782ee22b441f80ae8b53039c0554011802216a2439c01110e511be008846e864f004419343b180220ec253dc01114f529660088d8c9407004470049f38022380a4f8c0111be9235e00888d69077004441d49958022308a3bec0110ef9201600888048b1300442c448e38022238a3eac0110fa90ba600882e8925b00448ec491b80224de2480c01113e51616008858491fb004447e48e78022427242ec01110b9237e00894108fff00443ff48d980224e8a469c01128a923060088c10917300449ee437580220dd245ac01125dd22be00893f4915300444ca489580224e1a3acc0110eb10cee008833a911700449e24887802247b2441c01118d121f6008937c90e300449b7486b80222a0242dc01126f5215e00892e490a70044613484f802241ea112c011044921160088c6a9083004460748338022280a416c0112135204e0089072901f004482e40cd80220332017c011005d1fce008904a8fdb45dc11d43398fb60ce48d847c7a7760cb23dac5b719a51e8e508823a8f171bcc2bc47858b7616923b7cc39213d1d8e677928e8ec3029400c90788c0708d430142b7856e341239bc5b7014609fa15bc2b70ea11c8e25092968e3b16ec82a435786d60d5a38ccadd196a2bba383c2eb05ba047a37cc3bf14dd15de00881172701158e101903a8a7b03cc09b4533912a04da0e2cbd51a49052e6af814b1e1505760a181411b0503162d98cd2818716bc8b74065820e505a031c5af19a501862d98d7480bf04fc09c8b9a803f042c720401d9d6a34dc1068ea48023017c0318065042201840ae82c10a66019419a8719003a004400f84f51ce204949f98ae480c3019419a806100be007400888df223613dc092813c81830abc059c08d04c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c4294ef98a1e06b4898485f8952217a53cca790cbe29f277bc2f10bf61922779c52d02bd3bbe13f921b05013ba637e90f503313b862dd82af0bdd046608c811311813b6e327849a9db346143ac82829d9707840ef89629d93042417c4a9194fe10dc5484ec78cba2a32624d0570b6a153c30f8895a62e22523b5c2430ed530fe615847318925162471d08f11c60dbc30f82948677186419d416f804605ba5dfc5af177d165614d8c3e88ff165423f44d38c6e134a152c60d05491dee206877a90a7222c42945638a6a158a6e5c3a71b9522e605c88b8911714bc44544ab8956493a177c65305020bbc13f4043808601140cc48fd8c5623f240ec2db10392276145889c915330f4454433b8c3a0cea6b0c29b1ac1219e06f88668ef710843bd48d3a5c6234a123c29b048d238e82b88e2917302fc45c4887910e39c25dac73725062ed23eac65d0fa93b1613690fe9d7b4094816840f206d25d684589749d7716cc2a74eb98142014c23a4e6d8de6002a411ce6d1046113a6adc05307cd334697e8c8c9237188c3bb84c9217101c605e8070895f193c66884af123528ee51d8a8e940b28140cc43c38ca6188c07b83c282cf02d40b342cf84e20b3a6a0cb57094a2dba45ac14f0315215e42b86211445215e0b8851282df00ac00a88b510ae09040b780cc8d531aa46ad8d411e853a1e2d68be3079e1d9c47f847485c3187c16f82e11d0b213c8b141ab82e64d62094c35d035604a41824e83a572261a738c3030616045c43e4e698aee21f41824e5d82ae4bda40bc303060a20fc40b4a8185be2a026edc5fd0a8537462da86af050202749194d239a4629a2583c52d0645212e3148b0681a303444258dd10836376a72cd38f1b8e10648154e47886e08d40468e469c8716cca094e39829e4d2a705c04f0331380609180068ec70b4c3b14ca58cc22aea648c0f310b1235e31385491d0d15a62b4833291170f2ca2e47619982235a323c0f70241167602680510331162e2968f8b07464b422c4c113023220ea1cec3cd07390c8e1eb945c855319148c340eb81d613d465240eb864603ac2ce858b1c0103ae64882db064603ac322801b0c82191c3298c610ec20aa444582031c16152c2c48e2307f241b4a0b8c8c9c4714b40004e0b8a5a189c00d93010f320c243bb846f20d91d86296801b0ec2340e44184fc8c8f03ac6528c91231e07c40f48eb50a5a153432084290c8e0c8c07586270c8a3234a0b83490d3603da648c3230b3a162c700832301d619141a38d030ca616d462285a10b3a0c8c3228c91230e03ac19182a91c16076c32e8b57021a46c43ed4e0b864603ac154852d0c4e006c9808799076a0f1c43888d9021a222c24f8203097e213c39881030dca4abc8ce8a249a070c8c2ce8d0301d6463c29681db06460d1c32291870a9a0ed44ad4ca58b3a0c8c2d08c90911714b432086271f1615c41fd888a904320849804c498a5e14c46d849f38b6a27ca5ebc0c7016a0b2a11fc6110c3e185c30e8627193e03cc09b80c7035e08fa4d4c0b717b5235e103829b04f5222e32093e3052614cc88b42a98c820ff4154400180021542410c86105511d8629686410c4e153c9808ae5282a194c2d98dd31d150e7629683dd1c810c8e1ce8827104203ac2d68323073a209c31386452192190497e90a108521d841a7869b22ed1d863229040873b0e743b088218cba162c652439d81d616b419185f5237e1d84163839d0036265431390c90c824bf429683d503d211bc27792c48fab19949518f9c8ec30e7407585ad0646006c4ca86270d8650540f48eb50ec2208472e4761a82e16b4361941503d23ad40798d550c8235dc3b0837b1ce10e7607585ad064617b48df85f50faa0b1c28685ad2192190497e83d503e60e742138f8a8fab03ac19185ad0bda26a46aa85ad0c4e43246bb8761078e0dec9d48656864703ac2d6864500360c8c99987d511160fa446b88270bea0b0c0379041069e1a6c8b748d79b62235a445c0eb0b5a46fc2fa801b06464ccc3ea887111163a145eb488b81d6222c1914bd7858e13b4962864f095219746308e38911716b42f6888b1353123c11c47d5802a0f743ea8e82911716b4999864123964bf4296805509da07cc1ce92d08fab4ccc313801b0a9a187430b86111c150c8e07583230c7e396407585ad0a5a26a46248c4d01d6472c1d191ef00360b0c419800b090918fe2d6862710921d9c31f923105824cd44da463f8ece0b04424862723964bf42e683cb136a388c9d443238c8a03ac0b183231cb2189c00d864123964bf402a863f00560e9c1d183a5219e48dc7c591ef11fa03642e6800b02f20c4c5b0837b10b518fe8e592fd00aa14b432085ad0c4e006c96889a910e2080c42487671c8611bc2e688ff27f5173e727800a864703ac32281630b9e396409986430c4e006c8e592fd0a5a39a444580550c7e433c09087d506460c122e7c64501d6058c72c86430b5a189c00d91cb25fa14b473485cf0bea222c31f84b1246e433c3ea851d05b630cc416910a91174bf42d685f511fe472c02a86430a5a39a4313801b1352222c5eb8e429d6b006c42788c10a993a66103936b256d08fe2988207047d173e32085cf040a15c2214c42901b23e2a72ec349282e03cc72e46fb8df617b24d4c5ad22c626a42a74e87898a188a708c1ab1c21) (ReplayFast.packedGroup 6 0x74c05d807122251c5e322941519a20f3461f941501d613b41da871710464cb238bc6390c921da438b8f8d0cca1f542318a8c9faf32a41c783629b672a046d9401f803e17dc3b74fcb8cba3f2a7e6c4f5025d3f2e3318b430ede17a27e4c66314d119de8c386770c913f0605d8fc09f8f2d2c5ad8b7925922c527e0c0b1017a02fc8828fc083971ddc0e548fd876223f20e9c1d3118202f41034fc3918211ba7e0d069046d07660ec86229f7f13d487a4fbd8c56243a6ddc59312b907660ec87f29b47254433d827c84d309a41ca42099fca368c1048dba9f570b2411b4285850a2b3c1428faa9f772c545ad843716f12cee59d8d048a6f0b741b4922d02ed0f2e1e58d5c8397072c29b4fb98b262c827dbc593171d3ed62c98b6c96832cbc2c98b40859f01341674fb3811a3ebe21b90949f5b356c3f183089f570acc4c24fa594ce164c52a4fa18946128449f4f018cc629022aec295060607942ae40119e0200427cdc9a5011a2c327ccc1e91d093e5e7ba8f179e2e04fc6cb4e8591823a12425c11d1095177e2ef8d7a9f2b199c5bf4effa73e2c1238cc5c10e3139c67388b789277267c584808d12753a3e2a18c7f0a4e2e1273ace7522a139be17e891a9af339bc7478d7902763bfa7c9c1391aad3e461e68db09cd704fc7354ea38f423a8a7c7c77723b53e36322865d0cca488c8af84371519156e2ad83649f13442c6194f8789da2512274d37309d2231a7c2d2af115a3e06063824924593df657e8ad7086e2b9a7bbc0a3078a3c427b5c51901993b762658f4a9b9f373c7cd81451db93d6e20485ec9eb31bc42fa4f4b9e723daa79ad30922193ca63338a7c9ce3295411a89ae9c6b128c59e4b35967a3cd45214b339c6a2cd45994e35968638d459f4ca5958a19845c644d589aa308e32e8a868c8f514c13d45c18b82191c5974b038cc22e02464c65f1949191e1dc83bd162917061dd83bd161113763338661160513566118b0485ff347486c415d8fe6191a097c15d025d09e64648278825f04bc31583490b8233ac1cc839306f60de417f8653229e039c28d80cc85ff0e64a0a862b0cae09cc3158ceb073234841c9829d0596039c0cc8a0509aa1374a0a82ff1eb52b5673881e503d639a22e0c349025e13c456a861b06063ca41a48ad5025e13c42e04f2983da45746fd4ad586920e641a4812f07260dec276864305b61b0ca0b94150c5620743238f2f00460cbc65f852d1e52146c45745c18ca2186c18193b70d162b542e0943b0d0a060c22a80eb12b223c411a89129e8f193c329800b1ada3d62794c2db102d3c3616d862b0c8e3cbc7944e77a79a203a4ddc19d033e19344dd866e9bf7055422a4d959cc6431a6afc61f1fcd33be26593ee86cf33bc1b34d218a3a146c416420d841a45ea677cdfb028a39da1b3c3671a8932d641985f097cf40fc65a802e95df34c41048d32915300ac1f2487d9f4646f46eb412fa2b204ba437c54b0cad08fe296823e825f04bc6df84fc8d532f9c57743679e1a357a061c0c307c504be1a4812e841b0d9c10686a8825f3d44097455ba7760ca2097c12f282912567bb8d9e825f3d1ca0b84cb1e8e505c08a82db025e125471391cb0c1e085c67741c5838a2c7224acf4709ee04bc2ad941715aa4da408a86c30c56508c57591e5092a22ec203847f1046114c068839908aa502c4378d21026d04be7a3812f0996505a437cf6710f91796124824d016e031c06588a8825f3d1c2f284c709ee156c17f812f10de085c46385d101a21fd457a8de71b2a40e210bd0d1197e0e42097c4f715d60554a118495080e174406887f5025e3fe410b8de695e70a741654ad591fe0e6243ec1c515a9156ea0a8f470ab607b431584f708fe115432b827307311fd63fa8af28abb21f47a5455b873207b431582c104e639fc0aa91a68ab315642ad855d205d15667f685591fe93dde7f684171fe13dbe02986469ed7014c1f24f67843247e27adc0510396188c52c852f03ed05761a48f50829705740a54f5988ea2fa27abc64509f93ce601580190241398e331865d1385268e84589a29b670b7405792af00a632b26d2c2652605125616d864106560dec16d86411cc508ae5cc907d1741086611582188827125446f42199b6608642094495874a07a41f2422b8456085c24a8ff90b463fda6cac2171ff100d66c88d95081e363a019c0350066001a3fad1f11e71104e3fa8da481a303442094de380a601541854db39bc636cc2d18de69ea7122c0184dc78cbe2c92004ce5b00123e526e0cdc71ea6108420d8dc09ea7372420e90249ea343d4076830a9e9b16cc8b74e599cb2372481b841720593d2e6d883049e8f456427e4f4383be0ada6a5c4911a953d060858f3d877a49e48754f39a0862c0a097c12f20713cd611a899e9e6312845ab4f2f86060c1402890669e5315941974f27a05e3fd42ae90389e4b197c5c94f239cb23af26e3d0371b8e107c81146bb8d7608c2579caf315fd3c8624880690772042c212940509853c7e327848498c7230443888428023516423983d70b664f3423a804d0022514405280b9243a42322d2c7490eaa438c98d85a490bf12a442f83a50a2524b6631892d11b13c2e08782f88bfb17f42604edf810a020413f479b8b6202143cd46f987761be251dcedf14753c0e0f288049e030f5c61b4efb9116)) (q (ReplayFast.packedGroup 6 0x3a6430f861119760ccc0da819882f713bc004415f9bb215a20a9c61d0c2e37e208fc00909ea054c053815f0582047a0a9c15f0012029c31385a9024605ec1b9837b02a616b497e92fb263a315c1da842d1d32197487981d282f7054c00484ef02be16a42d692fd27724bec98e861f0c220ed42168e9906660cac9dd833503b1057e6268153814e047e075811e81f7442403ac78d22310026388800902a619140b192dd00ea13b4482925102ca31c429140758012029c03a85b50aaa42242da86270cae315c5fd8201274901d60a986450012058c663883b195222ec97084fd0a2a147488c88bd002a430c4c9400982a6002429680fb057e0dbc5ed807502be16d413f80850a5a0dbc32086271ad20f345c18871039e394433a91a10cad03ee0af800925fa029c313852d01f623ca0afc0eb014e002497e811f868e312a004c15302be00242da82bf057215545ed83dd1fce0fa413f8611049e021441588c08013057c276811f048e05ec0a985a925ba029c075839306f6148c1a380091371091e171837311761c4c2ad411f814e057c276817b02a608b43b080eb02a6029c17192511fae4eec00b8029023e0d9a0bdc15302be05ec2d480eb068e191a0bdc38f1ae1057e0a9862702be16d415c8dd104fe1e5c7f392290c3e18441b98c571b65057e0a9817b02be0a642d4831b1cc603ac1a38d5282f719140bd85510c22054c1c786170c4e1874123861f0666137c27e431b82f64bea0ecc0a7024607620bdc31b02f6054c0af8299014e16a40758645188a398c19f8d5282f7422497980a70f9a057c0a982c5057a01d410385ad076a16a43138c5702f619740e9c34703a50c6e84492f3014e1f341da815f02a603ac3228335277a31242d486270b5a315c15e817b040e076632e81d3814e03ac0e9415f82a622ec65492f30a6215420a9c0a70c4e0c6c296815302be16d413d836f27e2195c1ca82a319d24eac0c9415f83b2054e18d92fd0a5a029c31383b30b6a09ec140836f02a62eec5ed804f017226a41e692db10e22e0c0e7887b0c8202e45d785790806057c002869900161d7c18a8d4912a52e0e32882431c812b2627692c493534bcc1f089a9074e48da4dcc2c3186d241605387608767189c18d852d01f60ecc05392fd11e713b43b0c6450cba198c6228e63181e2d5c53482d3216d162608689048767189c18d852d01f60ecc980454785ca34ea0eac64103fa1c4c126824b08722f440ea80cb1372445c2738ac88767029c09180eb25e641bc9de824d03861fc47578ecd043a351207dc64105c60dcc45d92510d221c4c6d580fb222d0c6e388831b03b32e0c1cc8ceb072a0c341b98317062607f497081d90aa218742c484cc83b3194c31383dd0a8e076218dc761073203ac19a80a7170613b431c86490ed21ba41d986450f1e0c6c47986630cba328c6228a691a460d6a18dc78f17064b8405382c319da12a49e684cd0a8e4ef41ee88711ca20c6c11b43b38b5a029c31383b326e201cc36a865691e719243b486dd0cba23cc4bc93ed12dd0ece2d68f7b076535c62d6916f1ae2382e33a800a9077005c01492f310751d862da827b0ec20a026e8d3b10aa9350e1b982a28ec3350c3b086111fcd0ca659488590651350e2da855507d226a22a7ce5f0a9d1d8645d82430b6a20ac51c837305c6189c3b08db31f86013c2aa4b838c8a2e0c6e88d431abf145427e4d4387320e54189837b06e644646b782369707191427e8b831a86029c091878f0aa2184431386530b6a18745e885ad01d6357c8a384df06cd357e0758d5e9a8715545c1c0a70c4e42246a18399072a4ca4186831727aa43a47058b829a874bcc71785b51a8538be974906f25e603ac3c7824d1abf070c7314d4384f626a43c7c3730729074e3c786310c921da439481d28f1f1e3c59c89051419074e10681d298971914624c663188a461c3468904987f0f4c980493d821e241667a910f0c91238e2da918e9047350c37047118b6a312c242464780124bea233c9e3092227a2161d2b51045074e48291531279029e0e98c49014e357c0e940a7987e029c7018c3f25f6074c05385b50612014c323824120ae30fc2338cad263a1c441bf85b5189a0b0c4094467861216d482b829511c63e441218646814f074c1848c3f08ce04bc3358d5517c6029a233c1d3061230fc97e85b50c4e38bc7228a810ec236e472e855512a2119c4da9335234217c272ec647014e392e05b824e9c8b074c26588e29b672f0c1b249a9a7ce26a41274cd1853a0b3238bc12f1919074e0e992fd187d074e0e9864505b6505498b8309022230fc0b193b9263a3a149e18716987f505464447179f8223020e9d41503a64bf464441d38e2e074c6d9941525f6322248dccc126191c5ea0a86450e2e4bec64647178e2e0f3c837941501d6322498e824d0cba19943ea8e831c951c5e38b8d5d0c4e1c5c2a886170c2218745e8941503a6197432286652482251461387d5151a3a0c1dc810b1c8a436c76047178cba50540e98c891eae37d432283b50a2a199492089452446457c5468e5d1455074e32e941503a602bc08e8c3d211e230438b85530b5a322238bc1d3015e047461e908f118230fc37f8651282a0b6c31383d3277a246c18d93b91f55074ea0a864519a213b416d9415068e1c5c184811d022a154416d86111182) (q (ReplayFast.packedGroup 6 0xd0c5654ac586862b12676c34313092b3e1a18ace909704544254ce98ba233a24b5c64112d533a668e901c999b4574a114cc3867a1faa64fc659268d321e4ac810f16790ade59b810f12a9089e4cf810f11e108865ea8347066a4104643833d056e45742cc8221044e25b44f0824713b24e544e685291af61b3436487450e4a31fc2d583b5086213d46f09448856f2f548208c87066a45745ea833d20820cd46c6834717aa25b40ef9041066a273415b89d8991713d423f42b7856e0e62643cbd518930cf46224c439b2e08b47e747c785c61f1c45d83730c8233042ad4a13867a284a4b2c1e103be2592183c2db060e42d422181e515c9309e2df8b3a977749ec8b0454f83be153a183c2db17b22eec183883f17b74e248688cb3065a031c09b4bd985b62b9485a81170222036c9c44bd58c7a49925ddcb730887110c9c98ccd2711110e196832b088614f212cc0070f42096475f4511866a14425d7d2b51b392e0e37086db04161b9c1318e392335091e9368643048d2dee535865f14cd2c7e17393de95cf448c2294ac186f60e4a53fc10d1e79296630e8621198527c69b0876e93bf4b7c55343dd87ba4d524d4c92315ce055c51749799dfe2e3215bc2af056d25be2d78099258d25ae93780f3271124ae8988e3a8c5f18bc9224929936a1d9c378845491fb193c47e468d9c0a197c34645f99406442a1b8c39907260dc42fc8cd304e245a40ca491f85b6008c05d80711c190f4605083d11e210ba632182db0606079485a8f391e5e0ba4868832e9213044476c47c786e61f1a479c1331f111f861de83bb14fd13461c084d08d630dcc3f0409f813e36f222bc0a3114a23cc0ca4435825e176c206862b0706115c2d78c39136a4b1c4a886c70d0a10d44dd81b90d6212721b8c62b0c9e315c13b827306e20662482c0a30b6e1ed45fd847491e703d49ea487b90be2962432c60f1efd217e016921490774674696919a906f09dc9eb4075a1aa01d4861482b83ea0dba410c7b5102d1f5615787668bef0b042fb47978b7621223b0c6a5031907ee49481fa803f1d84004801f115508061008eee803f0d1c00f476f877e130200fc01f0ec21994763401f81d61d84322876f0c56007c332865d191a3e743cb915f21c61d3c3a886a50da6208405792bd020e436c3ea898724ce06340ef8437029e38cc42f922290431d843228f9d191a197433282db1456208476d849b0612488c7df81572875208632e86650faa3a0c4c3880583be09823c6c08d20ed007e32280eb0ec23e7400f89448edf1dbc07587610c8a19743c68629244219946468f9d257a261c3cb87cd8212468a3cbc3bb09ea309a3c6c0eb0cba1d8432292210cca251448f83bf03c2467a3b8c1090c66387a3b7c6650ec21dbc075865d145637dc566476f8cca21943b0c34706dd0ce608683388a8f005c78142ef835e3892126c5350a8d08f6834804312a2011c00b82ef0c3601141848619009213345ff87f10ca2093463d8c870c9e0064329847508a6322c5ec845d047a310c0c2892b046a2422255c2e71ca90f6625583d88ebf121c5ea432781060c9a0bbc17721e519de2168ac08043462c010466982fe19a2172c2e513e118e6a2186568bf7197470245f984ea14c60ca819901ea44221b7c0eb0bf614c431c863106de19742fc81e10c8a19da2fdc36f0c7214c42fc86450bd2461c65188370bf63f2a33bcfc905a6418c651436f8cba14c400485f906dd191e67585171ed518e6a0a85310c8a17e46224631851a09a61b98269117517e6160866b22ba30044a88313046d17de94c85bb27fd15a60158111100914c632e85690bf236bca0a853101d617dc6d780eb0c621d4435f86e5232225e41b98395055e08c427a8069132118c607586388bef314c3b4853f8c6203ac29f85f70c9118e668289be8bf31974a0a85690a6203ac2fc874d0eda192431984ed13f917e673d858981d634144ec453181d617e46d78531161616243a886e5021a0be22c4cd05163d14c62fc8daf01d6162462987690a6218c63a886e51ded162607589a1077e16242a245319d1a341c29845f981d627dc4b789e9077e3a342c4c74f0e5e0efc2fc876e8ad3002432e94151412191c2c485690c8226c40ee8b7b0c72295c9cd82350dc23b0c105814f269609822b4c65d001250544d88a090c8e16240758b770c621dc42b44589a82a282407585891661191e00494150cba191c0758e611362505450481dd1c6e02ae83790db015630dc5644647929e2824075893d166118e645d925102d2059427692d88ad3077417c8f75020e13b40cc81931ade4eec78b454f83c225aa298c3bf167d0f761df83bb15bd0ece1df854486df198c5bf417b9b5e278a004c00925fa05ea18dc133193d08261718d2506c900260048645191a16b42f6848f23a108060258e5c83b3197454e41d3923e277a0dac0cb217d05ee0048c88823f3f941048d908013002432092fd1041002600484f5023d046630e8119099903ee06690d50a2e03ea08fc711023e002405380eb02f606d41c78ceb03a613bc1a381d883a716b46aa92fb263a153c65d884f01e606620dac009189a13bc31c80a701d60e6419a81d282f7047c05380eb02f606d41c9833503b318e40e9c64503a63114086918683a7191432e86770cc63cc48c341b58b5a4ee46aa92fb263a) (ReplayFast.packedGroup 6 0x183c028862b022a3e6410b8ac123ca0cc445d8379136a03ee1cc82c501f5045611280c1066a42d457282db02222f6c307863d022a07a4062855b025e213c2e893b7042e513c560853d066a0e641679119032a143c0e24115866a2b9416d90b502222f6c31e838081830d1c22187e7044a0cf43e381f103b61d8c0838bd5066a162c10c85e50b5a3e6408a8ced2826283c5258d23097a1cb41a1820b123a030462645e59a5a086610c833d066a16b46aa839306f6204a10cc7e717aa1ffc2218335044a0cf42c587c724c607a416d8219042e17442f28f2f289e10bca1281c484331f9c19a8225067a162c5ea87c703d218ac2a5855b0ba24edc62b8217289e4b0c10c8ca28ab70b6c1b985fb0ab51ffe27a844397aa13f4112833d0f8e1d8c5ea8347066a07a416d84430c1e04bc2c587ff0b5a45ba3ffc2c9050a2b3c674859f15e91f9e19e85b30ec608943e381e9066a0b6c43284428f8f089419a8ae48ec7297c112458b83da2b9219ec225067a14be08b8335060e0fa61a3834315790c1e16d863d060e42d408a8bdb15c90cf61129417025e1b0ca0a82db022e0cd427d82170726513c1778373065e183c19e881716e63ce441083e722ba10bc2e882a3284a056405c924d1a520cd40e2c21903890cf67e68224849b090c1264225888a0cf411284fb066a45746244225867a045c19a852f07d213c411290410c4e16d462b918f0b160e6456090ff1a4d162e08b83e909e2089419e85b51d0213b409184f1022e08942da86270cae17e42e243e98a5e0cf408b8335108e089482086270b6a463c3e38c5707d20e645608d2687d3045c19a8847044a14bc320833d0b6a14b42a6858b09fa16d48c781ef0a5a15343138c5707d2195c9998b0709a24b0c30d87a7005e002c1928cef020914be19e87630b6a189c19a8e81108e41048ae86570a5e1f8e2e886ce8ec7045c6f99159044913961ea83c709ca213a33ec3d3023215322fdccc127260d8a297c3471a390c6e313861d0c2e14bc18d45f98bf627d218dc64310e20c6c01744e5826612bc501820689a318746b487f2844b0d1c11244b19b0a1342257c643163d0cf61a3833d088b0cd44239040867b0cd419e839907262b046c683790962145428d911901ce033219ec4b109de12c42579159088a13b44fa8123067a4bf48e590cf00aa0f842d98627277a39ca258c4af0c82111419a833d25fa0ddc8e58be5132a4e9c427433da2b20cf2257d159066a111419e85ad07320b142f68d61106636dc409433d867a197c5094445888a045c6f94445822e456411243ffa58a24aa1e4cdc716410e0608b8e08867b0cf450b43778c82472c97e858b00aa5082174c99f134a23c43b18976844b0cf45034221912e3dc42a64143802a00ac09985f90ffd04769d59328822f088429c8117004a004c19a834717aa2b9433e81f6822f088416d862b0a720cd40a18641023a089485a8111022e240425782e915aa12c41ff92370a3a0ddc102832b055615e21bbc51b10d50ba685a8901022e2b9432082db0c56036c937832b026a0844272865107020aac1bb4225823a088419a822509da07ae57281eb216a0b6c79784ef025e3ce45018cad103a18ac4798ec506d1089608e822105b614e419a84ed102d04760a1864104422f541a38539066a0474a0d8ae5216a044408b8bd903b6079408388fd141e052c56589090fc6292a0a5d0b515ca1f1c1b8411d8286088416d8bd5068e0cd417490b512d62b9406c811d1e5e2b2c0a581418cde0504342414b868e2f54525833504420b6c79790b515ca076c4b580d9020e052c9b38d22829718ac4da8acf0b26052a08ec221023a0cd457281eb05b6050c85a896b01b2080c10282e917aa0d1c31585390aba045427a87f3044a48dc47e8dfb28760f2469184cb0d660eec4d443c9879237849b48445129647fc8ca411d84420b6c29c8335023a205a3f1c9f11a4504760a1822105b614e419a90b515ca25ac08e80da85d3050c11082db17aa0d1c29c8335282a1b0c0979417289e25ac666942309ea1f1c174864f08aa50ec6dd8fb502ae3e92174cf390c821ed478687e3085d057631582db0c461b0c0ae94168287088416d8bd50c560d1c19a81430c860844174941b15ca42d408b81db020e1f9c0f28ac5191a45dc2d88e9908aa0cac865823c8fcf190c11082db17aa18ac1a38539066a349406d832b158a2b2c52587e70ca243045b091948fcf14e448789b5093e24e469142e9866a08840a182db0a721f9c17488169a4b119469d47e789da050a108c4ef025d050e5ea82210c560d1c29c833502860844a0d90b5060e041c3078ac5191a26d456587e71a45292e1a18a9a8fcf25143f389de8423050c5ea83471a4a2b145ea83470442041c16d862b066a084457281e50886183c64685b11db626d48b78a0f1596348c49c894484232f541a3822105b618ac29c83351a762b9440b8051107e2bac7df80db23ca4e2430789b5159608449438a4b089e3d9a69dc285059233a2696cbd5191934961108a5f85b60cd4182414384420b6c3158bd50a720cd4a0a812f282e513c10b839306e60bbc197860f1f9a050c1b8865715d6297c2178fad029616bc2324143866a088416d941507260bbca278bd5068e14e440b882708ca174468e8de702863cfa691c34315152b162c08ac49597)))) (q (q (ReplayFast.packedGroup 6 0x2e140fe89b712aa0adc50582bd00ee08d40ee93d31d8614a40ab8b7516c6193c0cd41fd83fa30044ca42bd970a16ec68e82bd253226da15ecb8d04ba297403b823503ba464436d865918d50ade8dc81fd971a0d540fe8b8504ba297403b85af104e26dc11a82b7177e17c41c78caf19622eaa15bc50d2722122471d41fd970a097452e807704661c74505898117120af41b581fd12921bac37692990dbe1d4c2dd919d268e041c15b801116e90af64c08b890b5e1e0415e88a68f0326045c4825d1802092a38ec349282a07246d282a3072d097603b837324a222ec12e8605171a0d4c50583550ca226d43c091770e391e0658c814f12aa042435886a30dbe225417c46b1831a02344114353869250546d2839684bb265445d823305c60dcc03b8cc10d620d243c08a0b112a30041ca89b7055e3f5c12e81d70d9a4aa436f8353166d22560ee8823980226da3d4c95504a21ea44118b188f53077c09787a91709208e5c6865f1bea2e223d4c4f511462cda38ed0ff0b5a08ec5ba42e1994a26dc11a85ad0c5604bc17089551d0e2c6404682610d92315c2f687250e3a2d8a170c12f118a0b846aa85ad112a4c5c3d48f9901522812335cb8d02fe10d41aac65f1711052e169823506b60d540a7836b02951676335859d14990d4e96582f882970e541c98193020e06540448335055e052c16089b703ba208a0a5c3950726064c4e48107032a039c0448993066a0abc0a589b701520d4c5ba81e31047208c17c4353a59a066c52e864d238e0d4c345414b872a064c4e4819504e209d49708b7508ca052c0f08c8f0cad26565c489818cbe2e3241bc6270aa6194c311411da406167441b811d03f120de41b81f492ff46348eb494b825e2b0a495c4cb27a9247e26283e484b30964751491b802e296a484c8510bd5177641980810bd5125e2ee849691e72304a2e48a9844e25b2441c1f50d56323a425c59d03e51aae41086ab03c225b2410c6ab135d0f2e1e58008903f483c8ce4521981e4564290481d83da029a3ffc235222a46723f3c2b10bf51f1e3b481db1a151e06171891b04111dae32093508ec70acc2fd46fb9d760022340cae30cba2b8457191590cc229c22fdc1dd02a117963308af08ab7199c546452f95ee2c142e48afc873f11643e8839f182d13960cc819501ea509a258cecb13ae07744bf44ab88524322241c61b061111163288da104061daa221c65117710fde37d842e87df4edc3288e270b3a47921f4c2351af630b49a3439b879e058a1c5c5b31c2d0b362078c5e818f031c05a82cc870309cc164434789162e821a1ceef04f6039c668433d8196483218dc4dd14f10bee4da83de847f005445442258c5639ba10cc951033107ae6bc83670f021a0411482150272353a0e2ce9b1b0204ec784415d8c560bea0a1cbaf080d045e00a82e7131904461eb8d5c81df184c52c403d891e00f2060c0ef1cf101de0608077003602c4009906908a901de06080bf017a0cd408881170286415c9e1815d0c82247c03b9305189a175203bc0c1028607ac05d8111022e05740e282db066a190448f8c61187a12c427380bf017a058c03b41eb8182044408b814302ba0b6c19a8641123e3bcc011881c838b1f3c0aec2db018202fc05e80bb0162008c19a910500e20cc20a1c445022f03040118335022e04bc67584f51039045e0609159068e330a088c0c1022e0d0c40f8117018245641a388b281830cd411282db0182190c0a1815d0ca2185c18281110b1642ac277812f09da07148e5923902c64fbc6b68b610ecd071611280c102ba190c19a82db060a0444572805109de04bc855858b05220b2434c828501d611520aec1430182089419a815d0a5a220c572415d822e05740e283e882bb050c0608643044a5054361812f07fa05747de942323a90576112814301820b6ca0b884b066a18ac9758ad503d5050e19a82250182044485a858b0c860b6c0ae86510c2e3acc572805103d20864148823f028613948b1414382220cd4112858b018242d40ae82db0c861944759821915ca0144148823f108e050c0b184ed103908fe164823e852341a406c90cb065508fe2e8868b0d321b3c11f838b0d0908fe3288e831302170c88e421995ca07a416d86430b1619447598617099e04bc10b944f081a1394257832b0d121a2c8b1880f21b20e6c1fb86b709060fbc89a829082bb0cd4112811101822b9485a805102b9071627880c082bb07a418d88828297119422a4111822203043218117066a42ac1f441118182084411240c1844a0cd40608111029605742c591cb038a19448c18d6d16c231320e2c0c10c820574296822505b618ac0a592fd239601540f4846f066a31846e5830482bb045c112811126a60fa20a5c111066a03040a0c6412156323208ad3bb032904461129417025e1b0ca0a80c105b60cd44b58205022233347cc8d551aee32dc255411181820cd411282db282e25ac101941501b204bc0a081110aee0fe408a884f085d05060608335044a0b6ca0b896b0406505406c812f0c82045411f815d0ca64ff47978140822b0d1c08b8335018239fc70440c1868e0cd411280c115ca0b6c85a811117b618f402881150a5e052c7cc816282970894060833515ca0b6c85a811117b618f46468115866a0894060814b066a03041128ae505b642d40888bdb025e) (q (ReplayFast.packedGroup 6 0x121ca2c8d5f24390e5e0e18be326d20f5c2d68d5f258d070e2d6862718ae4b1c47f85f4823f070c08f404b8096013405741ab805206aa1c3c6271a210d7e330826b9cf626c40ee8a08813716bc04d826b089236241af43658d5632021b1c5af08e24eb471d435fa1fe0bae306836884f70d3c195409b8b5e026c1358f5d03ae1c4c22388490a2a14643b383f510e6039c9b48be114c109ae2d78c570b5e11c43058e9f013616bc8bf8e3a813716bc32782eb10ae195c15d826b050209ec04d88730be109ae17585af0c9e195c7138ded06be09ac238435f857618343cd85af04fa0d8c04d8cb485d716bc327850f088e0bac32b860d0576288c1b28369108a026c1af42eb8892111c28780870b5e00a400a82eb11a6288c1b488451082026c140864f1c4e37b4901435f8b5e09f414093690486237a1aec08d0166063435286d0864709f40ca824301e1046619183d708e60462047c6ff27661d9407a808e865327d47004321a6924b5c1ef42cd9ade1392145c6fd09c909563308a1483a3313433d85ad22c64cc41d783f68123472c97e852d0c1e0dc42148090838725041f68922832f028c0cb87368187030c94441bd837a198c0de8d75069e41040e1854f03ea3f520e1c58f037b0b2414281f50d5641049e741b9834a218a0d0c01b0102021466381c30f89067e1cc8af307250646010940f1e4d061e59e810b12b1060e05b829f288d03c61af82a2819f45dc6b74091989a1bc49dc408f8246048402886fe80cf16b494d848f1cfe4742010c0211ef10126475887a807f1a540a64021804200fc6cf80491e3204e43ba8eb6809300fc6cf8021149e473a01fc0670ac100ee041911f03a2147c7164021812200ec7bc81bd016a039471e80210306061c7aa8eb70f120114383402180423fac7f880e51c7a00ec0de803f1ef2067c3dd867908820124190835d258a3c640788f54809306f401f8615065100ee0108feb037a3de40cf84951fe2033c0bf809101d203947f18e3d08be1eec33f86830d5a1bd435a8ff512123fa41c381b8804306f47bc819f092a3fc406782551b3e03a407280491fc638f403c8861085a3fb402e847b03420b342858eb7032200ec010808f0cf20e5c37b8fe9051617ac7fa450b885a43d2166cf7904aa367c02480e51c7a06842168861037a187c30a84951fe615d4490850d0ab106860de80b502fe060c0c38f551d6e2e9c2658878833f06840cf8fe906423c6212ac067012300fc0de861f0c2a02d464c8c9b0a663272010c1bd0c3e185431080b71932094412a8020807f0b3401f84db1fd900fe2858feb01ca38f401f8ff108be133c466870118ce455c048402180423f7a285c6c5059b367c2b38f788123039471e8f790f5e3adc06780b5012219dc0bf818309fe22b47aa41bd9fe2033c2858fed0cd638f42b080e91fc63de433e8feb08be00fc7f985e7059a1c8438f913718ce455c4668677099e06f233ec6c50ac119de06780b50f5e02446f7867c8cd703942b0456789be04fc78c439786d60e1c4338397102915867bc86771b3d142e2858e3d01ca039c234450b81723fcc4308feb09b612547f880cf08be159c7f180e91b3e19ac24b8ff50a1650947f787d10bb6417a24bc47d092d142e7f58ff108be12540678c991936158428588bf1fdd19ae7bc871f22ae1abc33545679fe2022464d8c9901723fcc26d8495055e179c44488c7174214842b385f28d5f019c05a8c9d09c614f233eceb70cfa3fba24acff1092a3fcc20d88611fd512562068ff1092a3fb420793bd1fd519f60bf81831eaa03d48ef4677993a051426f8c911d6d19ae3d78eb6868b306c60c8656832f065c11983448bfb46340b145838d5e354483f446b83360ab630b8d9305c216d44458fe70a9a0f3c15688ff0dfa313434c86c708aa179c290841510c21ada156c46b00de160c05b82ad04f911ae32786170c1e11541b884312106487438186c7091210542f6856f0fea1b3a1b8c00b1c9e0c4c1abc0770d350d564dd868485c316d431380a320a2185c5fd854c856f19448c990c481f703ec652425d8cfa058a0fec54302971cbc2fe40fb83fa0974462814b1416505c1a49415171a0dc41c98ac106f219ac07d8354829701dc12e8a5d05a6052c59b82b716c614549358b4e856f01dc15b825d14ba052c6ff8b368297097452e81fd1b7e282c16982b700ee052c5ba8b8503c2322c831414b83fa36fc5058b85029626dc2da82e109ea058a0a5c1fd04ba297403b919d215e052a170c6290cae174468e90e10d9e46b460e42b783fa041ca0b92cb166e18a40cc84ed03264eec15b82e116c6315c61b804f08d619dc45e813d236e07aa170c1fd0326053c2769099169d0ade083941703fa066412e8a5d14160b4c03b873b0e821b7c37782f11076076c1b5839525a607844db8b7504ea4b820fec99504ba29744aa81fd16320adc50582d30dd60d5c36d86e70dc61a94170815716c6053c03b8515169e49ac59b84a90ebe144a375c955056e0424505435786ae26dc12e8a5d056e282c358c2d300ee4b4a1abc99504ba297415b8a0b05a607f458c895500ee04248ce86db0dc61b9c35282e102ae2d8c4768b37225a14545a742e186ae1ac215bcb8d06aa0adc15ec34922b90ade5c689b704ba2974a0a81db0cbe2e243d48b7505c22e120fec25d14ba) (ReplayFast.packedGroup 6 0x199403c824f01e201e4075807b00fa197446a407b83b601ec03c865d282a063c0f087ee849f019c127425b861e4c3a0c7c24f00ce063a127c0790cba198c470418f81e201e20c5c8bb24a21b0c8f28da51bd609b441e40f18cba22da03ecd0518ba2fc203dc0790cba20d203cc18f00fa096c03c84f7103101e603e825b01e201ec03c810b031a1a8c395818f1d2613c440d407f83ba10ea03ec07f06b201e403e82b1049e062c12f424f836e03c20c5c0f10da21a9403d8079031503c612d80f10f0e19843d2407f84ca03c412d807b00fe01e412788a10f4a20d415b8885094609ba15bc24f01e21e9412d883504ca228403d807f00f213b444684a504df06dc2834265849e096c13287ef1db62094470426585da063c078832304c9093e330818f01e20c8c12d824f28b620a2127c25b1049063e12d818e81e3096c078818f905e198447440f18c4a01ec03f807d070a03c4486824f04ee09bc15b8f63031e03c4132834b06150ade078862520a24c7c31280f120a248d4486826f0ce201ec03e850f219a3d8403e807b1ebe13ec03d807d1eca103c2f18838849f18940789051049e377c54c850f263e2a62127c0f1121a09b463a826481e301fc03c807d0ca2193c38d80f117ba0adc5f540f18e364eac327865101460fc4078824f0016032c5f443f18e3601fc03e83f0870b01fc03e83850e36462c1f8ce3f19710e169a9826486b319843e442b7a4320ada191c7a70e35096e8ac825a84cb1184486425b84b622c4313835900f601fc62b889b04ca1cfc282426584b622c403388db119e01fc03e875b0d59096e1ac88cf17e21d743ad86ef04ca1f0c12d832310160a3443f426597e21d74369826486b3194c467807f00f201f447483591162121403387c311b61f94614435991d2233c5f8875d0da609943e185b10709099603c807d1009096e12d807b00f201f41a884f906b21fa41b5862b18ae0d2457294171bd20e4447f82651c250c8e12d879f00f601fc03c86a50e7e30145f687e92826226a12dc8cf07e21fa421a825b08c622c45f8875d0dde13e440588e90cbe236c2d882c10646025c2ee85f088c7019c35088da87e310d412d807f00f218ac6df890511d221fc43688cf0d5e1c5423183bf116206cc24283f1218a1c6a21ac8e9070a233c3e185090fd218ac4748dbf10fe1abc3a3817f00ce22c40ef91f7086a21b2357c07b00fe01f4852872517da30a45f8889b11b622c42d68c568a1301e403e81dd0a121b2413045098a1222c403388db00fe01f439286ad985223a2284c07900fa300a1c2c65f11b5096e1c9825b06921fa212dc07d11d21ab4405865104b6300424288db1162164c0f08c27119d096e356880b07260cd41ca82af00f601fc03c807d0f86077412d83850d92180416890a526ea142444d46ad872a0abc03c807d09f21bb410586ad04be1f0a356c4f90dda1d4c03e88e900fe300446d8c29119d1a8632f88e886a722ec1b983528a7f03ac03b853e8313062435090988d530de465b41c59cea071234ac8af073119fe23f84b381da1152257c677046d0b9e0158d13002a434c259813305ce00ac32180770c4e19fc50184af0d360e1c006467f9ac60d2c03387168cfb006c0408085010620447a287aa8cf323ec0ef87f08cef46dc1cc466b980e302432b464b838e2f4a31fcd33041e34c2318c1230c2b254427246118ca219c2305c3f70b8917f62c0920485eb016c82941fd83c20efc17a86e10dc61d340fe45f5a40626ca2f5c2b30165179e5d784028bcb019c65145d9a82a27f200ec01d15de08741098ea0860707b418145cb9cea108420d8f931a7916ae7828d7d02763a522d3c055121d144628885ca8b1f3cb43964569821a27c22b3c6611c0908be087814b83c20be4117814b0dc515860f68c748ab3193c18993f68a9f0ab47a6454783c24faa183c34b060d148e2cf8f20856f193c15b4337866e1f9a255c4ab231d035e06b8c6e874f0e9c48f41538c22054a28fc0230ad1111e31484468a1714d468044e9804a151a24ac02b1e69054e3048152890f16446a5448183e23e62223c64f09d1104e02a8412848b31c41b988bb0c620e54654824515920b2a21fc6a90bca456453942978cbe14820d2c3c72191061621b8157233a4db436d40d586e610fc123404183c614a4169823523223b0c80b86e10db6010410587530dce1ecc6bd85a70b56252406a818508ba0a5c24081a52295110616981e323221b8436d87530dce33fc32c93be885b0d9c18a8dce87ef1bf49de847487eb0acc0ee8e4925a50f860f082b118a61aea1cdc4151d2d0ba6174896c872f3e6c4a0436392da04344cf4239922a23d20e8c07705f1070e371814f0ec1038e615800880cf189c2d68c5700cd02c6189800a8123457c91f8437244501be77885f080cf019c048806f263e16b405881b30016389a058d2c510250246033931f00de02c4048851b047102468e592fd00ce16b404884ef09da015429683e1186236b486740b18a3614744208c4c80df019c98f85ad0c4e004c05880e309de01bc1b8865681c702fc05d852280cf38842d68627038613c427d929b00ce222c8df834b091e192c20185d91f16463c8648313061e11ac5f28d6d01c5070e0e18163073617f427781d117c5070e0e18be325fa16b41cb93ad0c7e02941b192bf0032))) (q (ReplayFast.packedGroup 6 0xcb207ac3a3005a4ef401b91f505b604bc3158023002a03d40188f71259e02e40da8333065a15941a580f71c820f9409690a102c2325a07ac02d074647d416d812f01ea045e06581b508021e0a07ac3a3005a4ef401b862b24ee101429684ed047d00de8fa82db025e01dc34d8559066606d42028403099e00da064c00d005a0e8c8fa82db025e18ac06480f5026603fc01886f30c4606d400540c98c2e1874006802d074647d416d812f0c56138c0188f71259e03240da828f0a5a2ca4a19834b1092323201dc00d074600ec29a937280774ef401d40f589c6032601880c9026d00ee0148025002e0e8c8fa82db0c5603d41f2880f15ca0d2c27e8dab09c2420c01d40f58c56394426284cb2106188c182803b8ab2173a016c651074647d416d812f0c5600ec08b802d1f024abc0d5810301ea05a4311889f060a3a2c2a48176822f00ec08b848d0052005c61e865107460b6c2b1840702a6111c4218c63039a075c605853682a700a400b92f31df60f9208bc017187a19441d182db0c5610142018da10406129c273926f07ca0d2c3be871680770e8c8fa862b007602e42028403022e0794222411789da194416d812f0c5600b41858387022d00ee1d191f5025e00ec064837f245e05bc121802c80770e8c0e58c3d0ca247d416d812f02a600ec1828e8b1a3613a402a815d047e088669c83e280770b6c1b4870f0746072c61e862b0e2e014c07a85b1005e0794222827f0076101a0e5cc3d05b60d2c44f856115aa15747a54153874630f432891f505b604bc31582430482033401680150616188c0e5834b113e39a42ae8f2f1e1a054a0e5c3a323ea0b6c61e8243025e00b418581cb1b621c5c2bb8f4b05ce16c4181807d25fa08820e5c0150ca20e8c097862b060a3a2c68d8deb04da072c1f184011b350c2e61e865105b618ac14a80f91a36045a016cc3d0ca20b6c315802f10ba378c029802798ea3a2a006c00d005a00ac16d8027075a006431583ab0616002c49683af14f6231a185c00d003201dc8698dc107560b6c31583170626173c5cc400d801a02e41aa400d801a04bc03883eb1c5a12341be830b06961944097862b0e2e17cc2e9865687d7003409781b506ab136c201400d801a100c06486f300160c2c1a591f50c5613f41aa85330a7a46621aac30b0696003427e8403017e1bcc0058f07080e4b3c8fa82db025e18ac199828f04061fcc26382950f7e4a1c2f9815506cd00368fa82db09c6135c199800d08024ea40e0400d8c56230c202800b01960032155c0ed21ea3a2a0e0c2db0c56138c2708565222d068e5f3852d03ed00de2ab83eb0ca21c0c2ac93a9006e1a2418a86990cde0a1c1aa864d03461a4c4a981bb03820aac2ea93d90d150d563288e1106aa254a185d1f50a821bf403980b9080a100c2a3830b01da1ae2185c2db0c5630cc185832a8a8f02e48658f468a8301dc6e041fd877e078403b81fd0bfe18042a1920b0edd0ab62da82ad1c1514ee1c886ff1b4a1c3a287c1dd0bd5141e32f81fe89f3198419f4487836e24fa231c07721dd11860348599084a151c384442393fe2d1c528912d16550a3605b80b910d507fe0ff8b71051a13ec574433f83fe4d4c5b84295852a1fca0ffc33f14021914911846116ba165c03b941503b607fa19fc0eb08c6078419f81ff88461da40ff44238e9213e2146c28d16e2168403b81ff0ed21d242438b5d084628040f084f99a0a2daa243c28d08c22dc2211c28d16e21034097866515690a3603b9159156a0a34211876b140213dc596810d09e22d24250848711c616d424bc1db21920ed47fe448796922cb450089ad03ba0ce2211cb5d051a39fc211834d1569108e27c8486851b01a42838b5d26a628040f093531402108c2838b5d16ca0a34370874d0a820ef4243c4f716590a3603b919114a6456455a8497051a2cb2211cb650a0e2d742938487084626b2243c5b10b6e2dbc2438b1288472d942838b5d0b1a338c3a7870d0a1e2dbc2d78b130776108c1f684f11691143e67187510d7e077c159850980ee08c2283c06700d22d942c6840d22b2142474084f10a0d14265b78ab5056a2d942da8b6b0ba20b242de901c8a0f2d942c6840d169208848b24505821a43f227cc38324464d4c50084970706488a24bc077092e2ba41de8599021a052a24bc1e109e60ce45a4446396ba1186033868e88a74ca4091443b93660c04400430b89ce0a3a069c0eb13e9024ea278453081a25448ac915d04a20e6415f843b285e41a400b8045061611842db819906de13d44fa8ed51d223a9c76780071da61194107853b1746034c22f85570042024c3418ed10dea4fe424b8ed688c3254413f8399057e41a400b8d430725114e116839888770afc33d942f21bd09b613691e4886b2da44ac8a6327d22d4a1c5c38b00110fc60b2925087df019c38c823b165e3eec5ad916b0e4e42945af438582460f7c38c8c0c86b306540d691188647177c3ff430f87de321215bc5b1230a0a0c34e85ec84df160491e4197820e065a132c2c12556097e2c192988097012c056424f83ba4bc20c7c9e7120602344b640f193b2279c48189ff139a391c4b6407d80fa0c0448d805103e616d49e5848480fb0c040918629256a019c27a80ed07ae21bc327807b08a602c203dc60f0c2e11546ea80eb0ae23474367407980f2) (q (ReplayFast.packedGroup 6 0xb8c92888bb06e601e43ec833280f3300438940718c66192202ec65703264eac425405980f20bd2020c0790081014e03c889c801f01e4007404d80f219b201dc0790dad00e658e8999046a28f2000c0390a5a00eca158053276e153473f865322c60004075801b231a189c320807700b2080c06c8e2307f248d42b5804d00ba0e4c18f832500e2203c8d7813c80e303dc1828be4809b0fe40269263005e0c9c15081f280bb0a141c0900d1ff6403c80a8e4d08ba168c58e40598a5a00ec8b180010a9a194ca1580390036189c3208dc31f1615c41fd83f90526175440783410b2a126423440538a5a00ec8b18641285649b40a0403b878e000400d83d510e21904313852d084e142c01c807708521a6c630854b1d6a03fc07b813c80734c04213800100364c048c78653078e189c296879911b221c47f38ae5187e39fc075918d0c8201dc2858a61109e11bc389810301ee0f0c57392af015a03c401c8999137a23c445489ab030a25da01cc07713ea07747534001a31a14b4313864100ee339c000803b0a16298401c93b91cfe4c048c78799187e2b947f383c70e260684427887111b2040c07b83c3096e4abc76a80ad15ce03c46a98226807314b401d8a6101b201dc816850b0072014c217403b807215ac1fd852d084e10ac8b184690b2a175201cc00100ee19048f790370a5a15c48c69235084e40cc8c6852d28564094389845923f239fc58e4001807600e4296838b00ee142c530902d0002014e03b80d91b92152c81b8053206612244bf405381ba11ec277805d081a155c03b8d2b07421c0489b8c6722ae014c17182e5054a0c7c0419007203e06e47b4405387a601dc673852d0c4e19046308053109e3e3c04084ff1cb610f41b6808d01ad014e03b8ce701fe03dc795813b1da900e603b918d07f60fe481b840d0a7201dc213842b204a3724227803901ba40cc331839e807714b41c5918d081a14e43208077207215c48f780d907f60fe46e4903708fa109ca1590250e26113c01c91f90d3e40ca01bc05905660ad44c3402d801a00b432e81e113c500b6075800d00ee00b43b4865d0a7e278a016c7490dba1624682919118a63d24516898b021a19446b38ada801b0034012c12f26a61352006c02d004a0034068402d805a0d2c09782aa805b009403b800d1ea23c8a012c025001a04bc9de803b0c8200b401b83191f1500de296864105b601dc34d8c61216a0b6c31587770b1601dc2648f6f110e30f403893c30cf900b601d8641277a0b6c3158077005a1a6c3bb8052805b021c01d876b001a142c320802505b60c645308617075202c40168036816300ec0068025063229841d48d130c2e187432082db0c56169c184408780761dac38b40539a260c1201dc03b26a61c5a01dc03b277a18ac9a9806708fe1154029811b05f5014e0338edc8077019c9a993bd004a0b6c315847f08aa42d418e877700764a24184403b804a42d418c831d26a6003416d84ed277a11fc22a862b0eee4eec01d8c0b1286030a01dd3bb277a11fc22a862b0eee04bc24d802d1bea007ca19906f01f604dc10690ed023d00b602a80c2804f20cc36c4025804a4ef416d862b004e190401684550eee0c2402984cb025900de3158777025e428474589ef254a36c42db8ede805b00340138025005a0d2c097801b006e42847458edd069604bc74580532142142c32082db0c56302c28f8901131a1d6401d40378036009c3208025005a0d2c00682db025e18ac01b8c0b09b23a2c0968901074a1ddc01dc0b114c100de07580270c820094016834b277a04bc01b803b02aa0b24142918f0a5a1a642d982248077009c01292fd1db9009e01282db004e132c1844027804a00b41a593bd05b6009c22a8309069613f432182db0c5627bc0cd8dd2806f4cb4012c02d069604bc012860f0c86190401b8c8d08fe18ac27e89291ace31da01bc54b10ca0096016834b277a0b6c097862b004a00dc2a4854b03da021c189803b0c461944860807b16c217ba01dc037025e021c03893bd005a00941a5803b067613f2043c12f277a00b4012834b006e00ec2a482db066632cc05e80cb1ada340a01dc54b03d2152402a82db079a00ec1998cb3017a032c3f98584807707a4180834b05b618ac03883131cee1fcc08286230f4e097403d40378c560094016834b0cfe015401b83a7121d00de31582db0cfe31e402a87770441009602a93bd05b618ac01b8025047e26342098370804b00dc0168301001a0b6c012808703ca0a5401d88df074a3624082408780aa142c0fb403b805a00dc0128301277a0b6c31581e5007650cc1b8885c80770b6c14a800d025e0f6401d83131a72194430b8e110af100ee0058d38804b01540978025010e01c40a381f700161ed201bc02d001a0b6c2a48a610ade0c4c01b8e51160e056c00588d6806f15240068a61040a15bc01b80bf00ce175201bc02d0a92003453083130ade07a416d862b006e2174209800a806f00b42a4800d14c20c4c0158037001612249d440378a96334a016d3bd001a01dc72c402781d6163407d400d819200ec00693bd005a0e8c8fa82db025e18ac01b80f5004e01c442e802f00a60c22013c00d074604bc16d91f5005a00ec0648027022e10149de80370381009e07a83a3005a4ef401b91f505b604bc3158031045606d402a8053004e) (ReplayFast.packedGroup 6 0x14849a48ad915fe0cdc51887ed124a1e340849344820703d406e8f2881eb03d406e866114da16bc14b40f581ba0bb4078802d12ca01dc3308a7701ea31fc3a787510e5e1b9438280ff89ee02f207ac0dd005a13dc37c40f1805a194ca2d80dd01e2137453e40f1805a194ca2d829681bb4564016c0dd192603c406e802d087d03c60338c0e81c711ac78f8485072a0b3c15640dd960a0a5c42a80e315860dcc92880dd02ca0e54078882d0a364eea06ec0e31586494406e912f01e3038c56188bb04662bf41b9800d13c20b8c0338079087e445c0f0852f08fe2cea071c067160a10fc517800d13c20b4c03b80e3131e037461182c115fa1d9c7be81e10f09038e517894b13c201dc03380f5087d037607180dd131e03c4033843f03c603fc0b6809b08861c641ef87ed061e0baa07fc0dd131e019c21f8077145e03d607a8b0481e3019c5828c23124601dc06e898f087e2c140788a2f01eb110457e40f180ee03744c7843f03c6026c45d8ad715fa08cc046929504c22b7461a86cc81bb0374071c94b13c1037606e816301c5037617680dd0b62193c033865711da50fc1c240e3887e0bb406e8ad70b62193c8b78add240e07f206ecb050ece0b0454340d980ce275a06bd12d14a9032e26f8532819333ac45740c383be2e0201dc287007502f67338067152602f454a80c9153615f406185b100e21da43aa80cb03c2274476d8a9d152e37c492f85a51521032e0648a9b00e21da43a48067152602f478d8a948193019c05e84f1060e13c40338a9313a2078427d8a8f00ce2a4c05e8a950b02030c2d88a6f1eb601a41f68fdb1eb23772061c07700ce2a4c4bd80c913a2078c8538a9b017a2a540fa8ce301861d4453786e527360be450e8651122a01a49a483211dd21f846c740c9801a030e85384fb153502f605e81d9153502f673f834b13a213ec5378a97066a019c54980690b32078468287510d7e08c41578a9726a62744312807714de019c5498d050ea21b948c88a1d0ece1fb43f08915253d021e32e826a8107020c05e86410186094405f808705da0ddc64440c3817a1944313852d0c820b8c31180c3019628e406484d08187030c065c083010e0bb41bb8641017a3e7c05fc0bf24d9030e05e86510336030a064c1e70499030e320852d017a189c1718651010616d48e140bd819216cc296808700ee01c43b486dd019646440ed8553076a020c17680c305c20ddc05e872903ba198c4d1899c8197030c06482e10b6602f429680710ed21ca406581db0aa60ed406b897512e5035e06581dd010d032e041808705da030c06482e106ee02f478080710ed21b7403b80870e52030c06482e105e218042d9862709760ed46ae80710ed21b7403b82f9020e0bb402e40c9817a021c03887690e521b7403b800903b646440648a33146a422c1da800903b646448e587928193021c03b80710ed21b7400481db2322030c05e80830e5219140b186631482291c9838520818702f404382ed00e21da436e8077019200240ed91910185032604380bd0192076c97e80cb0cc60774235899c819716cc29680c903b6154c1ed83b50796021c03887690e5203ac03b893d0a5a189c25d908b093e3e843c8864f11b1032605e808700ee01c43b486dd23220bb4061c2f90cc6019c4e540bd8106021c176852d01c6030c05e837700e21da436e81db00ee0be48c886630212244205ec08700ee01c43b486dd0a5a038c0ed9191017a01c43b4873908e61fec403904d25921fda05ec52d01c6079c0ed8083010e01c43b486dd01d6134425980bc8187191404180c302c614b407181e7010e01dc03887690dba076c8c886410eda1af40758cc909a202f400280c9055e08c2064c5b50a5a0324883827d1c0e002c8b9878a81931bf422a40bd8a5a189c3208077073a02f431140c38106021c17683770a5a038c03b80710ed21b740ed91910cc6289205ec62105a24164266408389ea020c332852d0716076c000918d010e0bb432080710ed21b7403b80bd0ca20b8c63080bf219e2f9425c876502da0be432e81d2817f0b8c056c373015902f603b80710ed21b740ed82ed0e5203ac5f282f11366180494781db05da464417c89c712160b340c993bb06cd020e043807700e21da436e852d0716076c8c88729280250ac1da808314721fec84587f8810703ac32085b50956115429681a50716079c04194010002189c46c89f3076241b449a80eb06cd021e0438067001a00041a48c88815b4c3c104408780ce3142041c1ef1b260022038c07101d601dc04186650cba02f2041c6650cba01c40418067157e19140564083991201c6038866301d601dc041821100e2198c62880eb00ee1974324808709da2d0a041d2ed0c9101c6413806700e2020c07580770cba13b4277800d105609ac0fa8e21017e145428d851d1a42446447386d90132177205fc1231c0a3aba058c077105501c605f807701d601c432e86490c660af405889fc817f01dc075807100ce1974324862d0c66269c05f85d913fa0b6c1a49423107e4e2205fc1e30a7d01c6033865d00e22d3205ec0711551020e07580770c921994041865d0c8a32340338abf0c5e02b6056921f0163078429f40ad89de0032041c66301d601dc32283730106192497684ed230e021c62883490a75021e0868cf4810703ac03b86490c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c14080550c4e1894315811a80ab18a431580550cba020470240558caa020402a80eb06890206314801b0c56185202fc9510037006c0098e2a80ab18a4315812280a704345a140238cc202f200dc01b0026014c64a8023199d014e00d80530452084c653405380362eb40118bc88037004c313862500a611946608bc9199e021400986270caa18ac0e3801a80a7024c040805f0c4e18ac2b58bc91a1e345402b8077043a3394647877b00aa192c189831919f62fbc67880531875024e02f80931791014e22f81a700a5024e040805f289a00942178055010b0874647408180be004c667405f8026189c32a862b0102332c04280550c96331423a805f17bd021600980811766088c63e405580aa2022040c229178a189c32a862b043e2ea4404864b00aa11d45cb8bbd00bf117c075811e8047004c10d82151765006e70e81f48027004c00d86250c5213f2009c05f0176008c009801b0c5218ac8e29085026e04945fc8b9b027e2fca02fc08100be03ac63981470036195409b853d002a0d1484281451791020602f80eb18e606c40a3405f8102189431580770c4e18a402f82bb03ea045c35580851752171c31884e513ea2ff2042cc5b0c5618a40a2812d17fa06a4098845280bf020405880c701d201dc06e805f01260e4c0d7808480bf189c3128629168218ac4478465018e006c306838f0362445c02f8631024604ec1f881490c4a0434314862b1bfe1464211405f8c4e18943148b410c56223c0868bf917e6017c2e39069285e139419483d1181a305422f811e8163189431586290caa31cc0a08c3b035204c4994812313ea0d12040c62501d2189c31580d30d560aec04080cd02a6119405840d38206034c040c6250c560a6c15c834f0101034e08182bb0c4a03a400d86270c0e18a432a862b019a056c31c92030ee631b49eb813701a627d4082415b8c4e1894647846502a70fec2479284820703a4315862703ea03743eb88b9105903a6312862b00ee006c31380b5017203a40a982bf0206056c08b86ab18b62ea409681450a7a2ff20adc62b0c4e021c0758c8e82a703a405a807700361894315834f18ca1e540a280850a7a1eb20a4c6270c4a18ac52a81e11399037631386090c0a18945eb92dd059603740c18464823f189c312844c803701dc00d41038c4e18ac47588af03e9006e08f86050206006c30484eb0ae9040e08f810300361814306832f071e445a09dc62702762e7c5d28ba91b8a017a09dc627025a308462d813b1b8a2fe2096c6270c5218ac0a2813f17e617d46124085810a30ba08fc11f063204b463981479876050632a813f02722f244e48344825b047c18c86270c4a18ac075812d057607d43558c5b184a04fc09c8ba913922ff2096c6250c4e13bc0aa411f8036040c31386090c4a18a432a862b19ca03ac08b82bb057e223c0aa8b4107fa4bfc086866b0246485c5608253050618c471841178c4e189431581f506c904165cd813f17f1040e08180c79c1e031a069c6250c5218ac61d80d317e5040e302860d0c4a18ac081829d053609ea081c07702060aec94393c310ee18ac3128104820701dc00d86270c4a18ac0de8aed23d6094408180770aae133c31286290c5610341fe834f0f2a1f7c6328ce119b211ec5e6813f07e6335c61787010266455c9ea87b70f59040e0aa90fa81031814306829d0655006e00d86270c4a1194040801b0161037631386250c56220a058c6250ba2347468a40858f622eda040c01b01d6174468a8ca10c4e18ac04085c90b7a2dfc50a80710ed21d2413740818c4a328a00dc6270c560aec05880850102006c4758c8f197a2fbc12b8da90f7a1f2c3dc85c91a2902c608180dd0c0a183408b80b1117221dc14e8332816318a408180e90e960aec31386250caa18ac0fa86c512a246fc9b482c701621aac0cc8c8f01a62ff208dc6ab17f9045e08186250c52195431581172352254403b866b09ca034c6724117857604d487680dd0c0a18341c783328207040c31280770c5604163ca834f18ca04fc26f8c2e8207189431580770c4e0aec0fa80dd0c0a183408186ab19020e3c2284103857618ac31381f501d6323c15d86270c56021a078c0870d5503764268cbf053618a4315820700ee005c014812501ba2edc18c8b9f00be2e9206ec0f101d60372078c0770576189c312862b0d5632045fe814502760c6461040dd80ee339418c8366805b193c15b4025805a4d4c06e8025005a03c408f9243143103c608d8661022e03c4082802d02064644371872f09e213dc34087db14dd047e330811a820700940ed81e1231e10fa078c11b020603c208dc10302362be473f802c823700b4278810315f21a04016834d022e046c53e843f03c21a0401684f706722b7a08dc02d00ee045c012918f2192076c27b83b515be04342508ffc822f278c016866122b2273a082c7cf0059040e01691590206019c18d4103801a037421f8025005a18940a481050cc2040c03b826f0ea21b948c890ff1431040e0818148820b052453e843f004a00b43128e2921fe28c2081c1e1087d03d603b912c81e3198453a402581ba03c4016802526a6273a012c0f1004a19844f140f181ea037453e802d0ca603c421f92d7052d03d6016865301e210fc96b84dc81e301dc17680f101ea05ec4c880dd14fa194c01686250206) (ReplayFast.packedGroup 6 0x16c460082c1220e046c04e80971f764a7436081b300da01ba03ac075016a06b486a407596f226bc11a8351116601d405b80b9058a0e54125885b00ee0dac18a8349104207d45038f6d1e1e04e440f407586a222cc03a8517105a239c2ee85f283e719440c181650a2a13bc27683ee83df2e040f2c65f02ca2df20ecc1091299075e2d881b4805b00b40c141d583ca2a0207bc0690049020603b8d991b22157c2fe405389f613c427b807703aa03dc040806716ae014c250912d1ffa29a40ee8651090a270a040c4fb004a075427b80f7010201dc2788b7f169a0434250912d1ffa295c0b2826a81ef009407b83b91646019c58b41d589f600940ea83b922b2156a0eac07703aa043430082d3097e3ff4396870b03ba075a0eac1d500ee176c27d802509ee27dc585859f00d212441fa842508c226843848b310dba16d417881db11c6243478f8b330cea436400541d580ee13ec278932503a9075e27d80250b3e01a4040842509222c5c4cd8611147d075601289e913fa119c2cf80690b1e4c1a0e4c4f109ee10340e480771b8203441a58957242e07520e4c40d239e00ac0e441d586ce07142e58421083635f20e9c1e305f1073627d8025003207264ab80d081970724065935313a5032e0658aa1039213ec55184f7004a034c53f80bc83970154327816e832f46448ce81db032d0726a258aa68197019c552865f1551004e00980ca80bb004c02e41a38026068a067c013019d0476009811c8383004c1a340ef802603ba024c013009106f600981d48373004c13c41b58026315a0d7c013125906ae0098b268353004c5e841a780261fb20d2c01322ed068600983108307004c4da417b802627ba0bbc013281505be009905082d3004c997416580264af20b1c0131b410586009827682bb004c3114141972a29ac50b8b81138a05045c9415b802643fa0a9cdb51f0604fc78e414d85b61b0ca0a834901b649ba0a4c2db069225aa0a3c9fb021225020a0c529233a1b8410582d303c60c8c9a041378a7a04dc25684cc823f19143ba877306de3a2a07fc0130cad03de1ee802481d3197452b405f802616dc08188a520a2028c6088eb9275607e4777405580aa456402a84f700aa050402f800d09e2047c5568141004a02f44ea80811556019c55881ff0b860434034858d153e03a41f68ddd0812101c90b8d4680bf004c02a811f028e02f407f8aab00ce2ac40a080250b3e14b400689d50c7a017c034810d051611546a280f718da4f54980414789ee015207fc141001a047c4ea802500aa020407f414189f60152096c5bf13b103a696280728127004c3d1405580aa01dc074812d16b6024c0f089fe81d3024c4ff80e9162204b45ad81470776141c5b6814114a20b4c80b8b68828f00942778b69012627fc0968b5b01d22c440428b2b141e15a20a0c01300be04b43f68b5a82630eec0424093812626ac09882af05622acc09dc349073104c604989ab026229440968b5b03be07fc0748b1100be2da43308d7b15661b343a28dbf23ee2caa098c12d16b6024c11d805e825b019c70d410586e60e4c1ca82e3117649441a48fd704ce05a41228b0e81d3141c5b680e90209046e160825e81d3004c2838b6d00be488c0748265135503a600992230a0e2db45b485af0cae01dc0748a51113208d408d89ff0e3a0d24658411b8a52078c02081511dc21ffa08bc013255503a6009805f0f464b345ad40c789220092035c3bd0049017e02f802509f601aa02fc05f00d7031c911405f822e01dc06384f109ee03a402f811b00d606dc05e8a3b251e44b40408731143e2aac372806705f22ac40ee852312fa040c541406b818e01aa08fc66103fd046e0638487153d017e034805f09e213dc091811701d234bc2068f071d3a0e6c74d411780be031c47c89d5036e13c44fc84f713d63a4c398869700d201dc334814c818f456402a80c68207004c50840e98212043449840c79c36019c5ad805f13fe03a452882d300ee031c5b487fd01bb166404240c79c36019c5ad805f13fe078403b80e914a2251c084919d0dc21d3416980c701b903a60ff80e927060dcc60040e9928e017c4ff8077135603a407d810311762da411981ff188e07743ab86df1d91040e2838b6d14a2040c082c06716b5040e07480fb1356017c4ff807703c64644370874d04dd03a62838b6d1356017c4ff80770d2207fc528806716b611045b440dd9a0a2da2063c0c701a7166401240c78026251c595810f00be209c4d581e305ee1b84371874d0e5e02ec58885af00ee13bc87f842281770efc6ed876e8163172407d408589ea0092040c1e108c5017e9a98055128e02045ad805f010a0abc05889ab05662db405d8767162102ee0ef8b6909ea228c59540b180aa024e19f938300aa13e44138ab2810b015427c8ab3010a209c9c1833e810b01544a3808116b6017c19f89ab03be197c5b68b690a52021458885af1c06294492d83e8810b02349a183bf09ea2caa02fc12f244604bc040833f00be13dc042812f004a13e448b80bd1e822aba042c12f004a020419f859900bd020602a833f00ce4e0c27d8067025e0cfc27c938a80bf198455540558cba07fa00dc4f50019004e00d86270caa18ac009804703ea2f1c0e48da28027004c08380550c4a18a431589f50432006a009c01b0c5218ac31886550026)) (q (ReplayFast.packedGroup 6 0x199403c8096810f199403c806d010e025e01d8ec6810f01e400f80eb00e2076c3b487491a0a2c6c03c804300da199476388ed057a021c32e8a3e810f015403887690e72010c2768079010e27949f488f6810f01e400f87c700e1010e04380710ed21d24075807900da025c02183b303b600ec00f4043808601e42f4409780863222043c2a90087021c322894501d601c43b487490086076c04383b30cca01e4763404380da01e4075804305b60c24572801f146e16c46698edb02b6115408f91a90519010e0368079003e021c2d88645034a0d3c34d895100864214140408780f20dbc03887690e9203ac0ed8d0524ae076c03682bd00e21da43a48589021a3d2203cc0c900f201c43b486dd22fa01e40f080eb00e21da43a48d050cba299203cc0710ed21d543a480eb00da191403c800d05b613d404383c5012e3ddc79c941722bd025e2948d0503b60c245da8f38810f01e404d800d09ea0b6c03680710ed21d54394874901d616dc29c80b10a52438c68283b503b62ed41848a81020e032477780a1005e03e407980d5012e443402a80870466073c1519347222e42b4599408785b60c2407985b71dde50540be834315da0cf414d800b222e06ac0ac8086812f0b6c18480f30b6e14a45da84f515023bbca0a853908622fd4119817d06862bb419e829b2752445c0d5809681ab01e403680eb00e21da43a480b121c60ed46f08ded20f10326081806c81631914036807901623b6c65140b180f2003403684f50b6e02c483c846c8163015403887690e520ed48b59256813701b42db8d08812f5094043c42f12a23c4203cc0710eda03ac03685b713b248842fb8c5080db197403c89bf00f201b403887690e9203ac29c8087001a5054a0b81db284621d45c384ef0291021e03c80eb00ee01c43b48c5313b101e603680710ed21d2407585391a0a076ca0a808680eb50541a482db0722508c41f8bd7066101b603887690e9203ac332865d130e341c5664049801a487a022c3b9004900ee01d85b5090a3c7c0ad804506b2038c04b86fd0d0a26ec0248271073201b434c40498e2200ea022c03b1e3e0b8424280670b6a13ec022918f00120bfc1564045807613d424281ed27ae25441388074807700ec0248951140a066402284f5210a04ec0924049807601241cc839500be13d403c8517091610bc1c4834900de442499440798092112c1ca8ceb0d5101d60bc839480db17744a9404980be0124327931f00160e3c1ab404980760afc15c80ff04ea06543238055029e06645028273058213ec02f84ef09ea045403a833506de0d2401a892b009221f40368f9680eb066450283930a621bfc03b892b1e2601b4288404996823edc2808fb880773ba403b804900ea0d347748077009201d404b8ceb04a20e0c03c83950cee0c5435484770076058411b403b9bf61a144dd86990d1206fc2ed80df007501e60248ee9058209d46fd80fe80eb0e6434d827501fd01260978195035a01d45028195218a16740cc8ceb048a44649da85170d2a22bc1ca831706f201240dc407580be3ba401283df0392017c0978077023a0dbc1ef859d032a06b477481550e3221f4812831d062a0c64037815f072a145c064406d83b60dbc01a81e1289101a60b28c8c806b2c0c03a806d00f229544a68035165e043c0348055094601dc5a8406980d214545a5406980ee01b401a8b2f00f2035a01ace0900d201544768035135d01a6036807700f229544a68109233a1b6c852815709da42645a5403584a2382403682ed00ee01e452a894d02124674370820b104207d401a8b15011a39c4130403580da0bb427a80250b5e00d403483f71a6101b65818abd140e04bc277806d140e01dc03c8a5516062af45a5941706921b0c04d80751299026e083805502fe055c6f48189258a32448348ef5027e35aa036ca07013601b4327807716062af403c8349282a02c407d8217072604a40778513284a1f740c840b196062af436194150692505c16d806d0c9e01e4459896b038e508c1d888fd02de125204ed4150692505c16d8ccd12d5026e5038b0304222af203cc07903de027404d8b03157a4f1c5be80d524a20b8c1b98643261e2f0a04ec09b170207cc6fe409b80f207bc5bc8b03157a19445c0865f16fa060c7e38fbb0e7a1d4c92f80fb00da1a4203ccb03157a02745c08dfd1f9a0594254806d013626bc4a68b15011a01dc503882100f21d7c17c81c30a2502765818abd170201b44a68b2f03de197c4d78b7d01362c54046809d00da253408584ef16963a4c39886a72582063204ec94d165e042c097871907be048c41081f51d5501e60ec806d97024a2c1c18074806b01dc27a802521ea01a4036882103ea362c1a7838300ea246c03c80550a2e13b42f38d19006901e627f807905c63e1203cc4ff129a29546f481571ac901b627a90f50b6e4a34036815b22de06d44a68a552876055c02a4075957a01b403b8abd135e01d40ad80ff10ca29545bc8e7100f20d24503882103ea17ec63d82af21ce0e5203cc61b00ee3acc6584075957a194c03c8b8118e229546fe818300e901e63298abd00aa4f1c5be818317022de458a807514aa07cc928837311760b8c9dd814f046601e43a19117016101be134815a80db2e0403681d71bf901b65c081e500da2e0202fc90500bd01b632f8b7d034a) (q (ReplayFast.packedGroup 6 0x3c546c7813f1ee507ee0f1929f03a60ed43709369041602243ea82628123009c28a805503f602442768937128907ee2778025077a3e1a0dacf4f023d02be2a187310bfe4952048cc8d03b6077c0e7809103c2487a048c5b1036a01542768945094613bc01283bd004e166499c810709060c24057818305be06440488db90112499a0cbc0c9013e07f4059416b82d6015201ac6dd0dd2065a013c02722bd00260048034828300240a041478012051a061c009018500e60048038831f00240c74091801202420fcc009127507de0048a1283e700241cb41f180120d8a0f7c00905d103ee00480fa83cb00241e441d9801225e20ebc00923c5073e0048caa839300245bd41c78012277a0e1c00924fd06fe00494488373002438c4191801248fa0c5c0091669062600485c0830f00242b6417d801234720bcc0091019059e004939482c300249a7415f801241920acc0090fd50526004879c82770024440412d80122372095c00911c904a60048b54824b00245244121801227ea08fc009145104760048b0882370024586411780122a2a08ac00916410446004886881f3002449740f380122572077c00911e103ae00489cc81d300244cf40e38012270206fc0091309036e00489c481af002456940d580122e52064c009164902ee0048a6a816b00245ac40b380122d12055c0091479029e0048976814b002453340a18012290a04fc009142d0276004891c810b0024489406380122582028c0091349012e004896c804f328c4138027010a328a013c0090096298c4de805113b2179401a81e3004e018c02a809d09ea01dc8c886e10416256458e80ab016649644dc82c3055e04240fd87a0810b0024031805511a2021204ec0090096298c4de805113b2179401a81e3004e018c02a807723221b8c39786e10e9a234459e8c87194602ec58e80858a32145c416876680c7002402889d9137a179401a81e30096298c03b91910db64294013895909fe055c21a850309da38d2013c009013a018c5c7805113b226f42f2803503c6012c53188d100ee46448ad86e11706053c3a682af0326041c01380851639009e1ca9093004d02760048063171e01444ec89bd0bca00d40f1804b14c60dac03b91910dc21d3410581f5072a0abc13180890332041c04289c9163a023e3438182810b00240fe9385010a2cf2031c0091e4901462f28051025e50543619417107e13d409040518bca328c004812f09de26f401a81df1b7e2cf403b804b011e2c740318c3912de16bc11e868700a2027c34d80db087620fc8d08b010325023e0048b53006a0efc91d872d0e9a0274747404b8012179401a823b0bca02843288ca303063f340048b1d006a2cf41df89bd12b2023402581df05ba061c04780071e720c046ad8e328143179465180090136256401a89d9137a19440c18b1d011a028401284f500122cf464381fc81430eec2cc927d22f1026e004823b0069021e004823b259a00d2041c57f004901c600489c1137a16fc4e2406d8012394a02ec009142e04b444940438952015200fc02b09022baa008c3490001002600f8077001216cc0088043001a029c1e78061217601460ed80ff1c7e08f40c983010d35010e008805119d6010a028c083003e00242d98be521221bea021c645003e019c0418071188a00243b486dd0b66004403b885303b60be4083805c8023020c004801f0086021c27a83d7002211cc006805117ca23ca021c0830012007c03380eb00ee312c006806d0085020e004846b003d002600f80090c9e121404d4009803e026c40e80550012076c32e80670c8a01c43b487550142020c25a80a5112627648438a0c814b015403887690e721b7403b91910cca198c5688b911a8229a4960904e8143007c004809b03b6007c27680710ed21b7440e865d00ce01dc32280a10cc631148c38f0b12bd028600f80670c8a00ec646409b803e019c3228d95003e019c32e8009013601c43b486dd0d96076c03b86450cc6328c646810514d24e6c6bd8893055e04aa04dc65d003e00240ed80670c8a01c43b486630bd2398c6518c8d0d96257c0468261046608d445d8a68808716cc72183cf08ea029405a84ef07fd007e021809b19be007c050865d00e21da436e800d00ee010c1358ec91411028627a80eb0086026c06480d50cba253c27780a081ab010ca2240c9813603ac03887690e5201dc021865d1156253c5988b4d127a33e40328a08803f026c0758077008619744a7801f166203245a686330c921da43948e928193197404d801f01910286021800d01422822064c0710ed21ca40218b31129e1dfc058c51500a9007e021865d0136006c50480eb0086253c084807709da01c45a687690ee21b7452b82f90ca2076c0b7801e814301dc49e409b808634a4021809b01d202c401d80a100aa01c43b487390e5234d432e80710ed21b7403b804313622cc49cd8dbf141102c602188aa8143010c455864f0306069403b8ceb02ce20ac1a4851710b5026e08b804302ca22ac03b836f031620aa04bc7731c96368a043c111003d01b60f880a6808701dc036801b008501b604381e1008601c43b4874900da27649898084810f01b407580710ed21d242a28131008501b6331806c80f330dc02a406d808601b4043865100f2025c075801f03b601c43b487491a0a359c58d409780da) (ReplayFast.packedGroup 6 0x1dc042846500ea0d242eb9038810b000c00480fb0a4e11940788077010a2f2c293857b010b038c030889280e3021403b800306a6091c92888bb04b6009c0b6823301de49840ee82f900e21b8406080f904161d4c033826100122f0494f4085804e01dc0018353048e494412d814f00e2023c04a8067010902560048207012a02660698d04811f22ec1199251029e0d4c1b9817f00ee000c04780670012081c0fa809518fe06fc27a82f90246065c3708ea90ea6327a04ac17f0e9e1d4435286e5031a0be40c7408f80ee02160428c4503ba3652042c01524ea012c44982b306b9005617c86e3002a1d82038c8bb046649440b881730436000c0c1819b0012081c038815508ca190427792d480e314a459d807100c20172040d1870dc61cbc3bf407b80ce0022030c1e31c2a074a02cc0f3014a2d9c094404f8cbe04a200acd95011a0792009c0450985000e00a804f104e04bc027806703ea000c009867911f617e485182af0291013e009812f00061a3200ac0030026041c27d94170bf1000e0838199002a039c1cc834d0076041c0c98199002a039c1ca839901ca013c3ec81c5010203fc04c8095017206b46758105062e0c34001815d00b205ac5ce84ef09b6056202cc8c10b7100560838193009e004c0cc807b00b2021427787d912a23be401d8077035a023c10f848b1b9a505c08281f10446005405480610012009c6228041021a0282047c1070326066403d87d912a204f41c78ceb035a033415381ea810b33ac042406582aa0192042c4fd0a361aa2040d18b1c7e102c34586c10b46009a02cc19909f63ba403b834d0d36016203dc10703320e4c4a8834d0026013c01d83950596041c0c981ad25ba0a7c14d819904ce1f641ba8081282e190403d4081872a099c08394170666187c2b8807b82fa31140a9810d031501960788fdc809f041c0cc802b072a33ac02780951cad013e0328107033200ec0c9802b072a013c0c180a901720204083803b282e019c0fa807a810306b403381a702da00242788b9c80f7041c0cc803b032600ac1cc8395009e060c05480b900ce033c0d68ceb0006088c058834d282e19dc18b830d001203c40d7889101f605a4286814501010196083819300560e643ec819900760e540278183019e06b40338ceb002600a400a810102d602a405c8b9d069a505c27781ab034603c409f404f8ca638fc36a88510be100ae0c981ad19d620b42479175032606b4675882d043e34841628067007606640c180cf197602a400a8223034e0734004401389ee041c009802b033213d437e84ed03264eec0e280670012069c00184cd1ea60562015c4f509ee004c0278077104e01940338009025e00ac07881f502623f449de80f71b15013e27a84f70026209c03384ed025e051c07881f5009e11fc07d814304623f6a027c013009e09fa032c4f5025e004c2d784f7104e019c1fb80f103ea023a015d275021203e2009c10709ee004c27a802b00ca021202cc39901fe039c13a819e805713b40cc86fd03264eec09e401389ee13d42768383027221649dd81b100560c7418c813712ae4ef40c3814500f6016400981c11bb901660a28319063a041c03d8013038237946b9842d1b4e038423d8181033a016489341c18486055429680fa830f4ef40c38fa71f6209146c04187830e094c12b8d82830f35fc1258fa88273041c27a84ed043a133430986190c4207040c381c5027216ac126825d1afd04e60a281391aae09746ac418789ea041c10e84cd0c3213b431086130382187427b806501da1bf40cc81870aa209b40048139044e3ccc79d825d1e6d09b62a88009044e3ec47d1825d1f51087627a93bd020e13b427a8f5302eb07140acc3670496095c8e9408584fa061a027c5cd020e13dc033800909da02140cc8ceb0326069c00181ad099a2e74473804f043605ac18681ae810b041c2e684f51f9a0564084808482b313dc01385bb00ce0024413804b02ea03ac136815882eb33fc3ab874501a6341a0acc4f709da04840ac80670012009c29492750ae61f040218055043a133441694330f1e05d213fc4f509ee019c0048fcd104e17cc15781f501e2052606980f7188502b632d85a304c102167e684f724c213dc41380ef0292019c004802700ee13b40f18041010a4ab407c8131202e0b4432080ad048d09f632f827b813e0424031427993ba1f3404e42778d6e095c36342738a52073c0ef81911f664902138c00903c20814078426f829e01520dfd27500ce002409881be84db4ab46224265881a124a12fc40d09390096212802484bb103c0124257882a0092129c4170049093620e802484971084012424588320092121c58d0049090620d8024847b10440124237883e0092118c3ed004908ae2cf8024844f1644012422589fe2fa2111c4ff21850156289805482e305c402a42218892015210fc51700a9087628c805482e705cc02a416d82da015210dc64f00a9011e3078046802706c4009421980ee1f4a10bc0771bed085603b85fa842701dc3b1420f80764352023c0470521083603b83e0841301dc1fa4205840a3112103c1db282a03c2102c827243d01f603b84f5004a0f5c2d98555086601f475e420398ba116a0ffc3bb004906261b083670312051409c8d4d041e353a0c4c63f044639aa068c0d1004904fe01283df0312)))) (q (q (ReplayFast.packedGroup 6 0x7d407880030056060c5ff86310d0d00ae01c800b005a019c00a882703ea03c40018047033235bc6988eaf000608a40158ea4808f002c0338039005a005441381f5242e0b346ad80471c62122c2578ceb058a20b40d6820e808f002c0338015005a209c0fa80f1037203dc6c74039802a048c0058067002a00b4413801f03ea03c40018bff001200e40cb8047071e3aa432c81771d61011e0058015005a000c413806701e207d4010803909de07bc5ff80471a62002c0338015005a209c0fa800301e23a941148eae808f033c12c84390be500e600180388043002c0338015005a209c0fa80f10006008401cc12317fe060a010c00b00ce0054016882703ea03c400181b907be048c755401f802a00b40058827003e07d4033800a803f0054016800b003e209c072807700ce09c464180031d4e002427783990306034c68c82990199007e013801f002a002c033827100ee00b40018c8300420484250800913e2060c93a4021802a002c0338271005a209c004800300ee0be40fe86e10e9a009c682802103062622010c0150016019c1388077005a209c00182f90db600240fe81fb0a52065c08d813f05a6091c055401f802a002c033827100ee00b400188270012232c07481d30dc2082c01381fb253e04747e9845f1cfa0e6200ac02d0422002c00a805f00ee0054016800b282a0b6c00f80470305007e016800b104e019ca0a8aeb0d864794a0b90a9004e0054a11802100b606ec1c9836b040e007c00483e700720144092811b046a0efc8004039804e002c0338009005a000c25089f10942002c0338009004e14a4016812f002a209c1f393090192506401c80ab2002400c31b900507820edc23c82650e42013416c8602803f00b40978067104e04ec03b8247282a1b0c00f91e5031640146588183023a0f9c984900108b2400a02fc067005a209c16e8095102d00561a4802c801700548c3802d000601d4449805f08d616cc071815b014a066c848905b004e219430d821b046a07dc8968c69103e04a41da836b0a3620dc00590cf01f9017e00a8075112600b40019187001202c402f80f3010e029408180e300ee01c404081d2810f04a444981f72259017e00488930006017c043807701c6070c0528027046a0544686881e8163002403a8893005a000c8c380ef014a01dc0588c6909de01aa03ac02d025e13bc01680af0006461c09484a100ea00ec2db810301e602a4052828919f101d60168075010902be09780c5183e46344a8817d0fc500568c3802d000602bc00a8cf90251005600a8211005902be0168015025e13bc39390a50e5a1d4c0a180fb005a02bc00a80d5022a04a4093813d01c601c40528cfd004d050e01680af002a0046008812e827b42840144015815e00b400191871126005401485b503ee024605484a3092e463a00ac893005a000c8c38115002a17fc03b926b05e604a4371872f002713bc009401581c6224c0ee8893005a000c04882d3014a041403b925101e6053c00a4091822a461c09e8045112600b400180d505ee1b6c048813f894218dc339413d912600b40019187027304e417b92470dc504e630081338266130209bc077235501d603a82ef029902be0168009000604548c381fd015e224a093d2c9004d02be0048003025e02bc01389f103b65052057c4a1012313bc094407b804e084c622402d991a049c03d802d017a035c4ee80af023e02440e384a10c6e019c00481370e4e039c77e41378122422c0e340af817a01a407280cb0942037c01689dd00f6019c00480a103c605e492580af098101ee0168127017a277404881c70942019c00483bf021a045c03d810301be077c09ac4bd026701dc8d8407b823e01ec4ee4127928a049c016921f005a019c07880910672071a093c94500d200b41028f4f00f70b4c03b809124d6071a016c07b128a009c01680c38436126a016c067001214a401681910122071c2d8843719a648ec396875324d245d2016c091038e128403487b5005a086c92080c3023e055c281873b02161cac67c40c38f4e086c7a78157036e310203dc12700f6073c33082b100ce380c00480c31e9e009c3cb83e880f701ec06f812703be04cc08f8027026a02242d7847508e20ed4218820318fd04d606f81df024e04cc08f823504c21b24392879719fd04ce7018127839e02440e38191128a019c013800903be4d7203fc07f0d61041e2c9821682030b5402640ff904e00a2077c15b04d2039607280a102b616b408280e50142056c2d68c8c81cf14a401340e58c860b8c072925124da0dcc12d8333026604d4a1e807081cb3234048c09100f5011e023869a819b3f147ec81ff00710256050815b0b5a323404a80a102b616b408240b980ee077417c918725ea1b6a050c009012a08ea04dc095010d025e32880ff012a16b404d4095807601a2047c6db19b900a604a808f012e13d405080850b6a02a4235803b000616d42e881e5004e08940be84371dd6080400b802903aa049a054c21b01fd02869f88084812f4f94001808503da00ec04784f50246079c2da8097014101660fb8058812b02142da8003012a02e4047877309ea00ec0f681230143171407f40958e220212047c0fb048602142da817d0ba2345c07f408580121194042807701f6023c03b800319aa0812047c17d0ba20d2481c408582fa) (q (ReplayFast.packedGroup 6 0x7e00c800300d23d3a00cc003039e003c0018191001200040988019003e0dac00180090002077c330865909ea009c63f87470e4a034c67f9347023e08cc3878278803f003c00f4019801e006400fc06301b6032404680010006035c00481df0262007c02180270a5231fc84a93430e9e10c41c686a5116a015200fc0090002000c098801e8033003c0018009000213b400981c72482077c00c8190803f09cc0134019811a18dc00081310032009c00ecc7f0e8e1d443bc86d30159006604680010262039c84a400f80063234001800f039e000427a800d000649040138009243e04240fd40138006073a007c00f00120374000401180063232007c00300d206d400582050012085c013400b80360002001c00300de000c00580708007000400580430436000c008800f00320074013864102c606a400f80e3025a224c0528013042a08d427a839d055e01fc07b807901122b1c87a8d1e803f000427a806701e207d40048001003e3efc9de8078803f009c06980f71a0a361c3a8813703ad007600780190bb6365403d81c88033002c10d8003001e209c1028485004e002429482190027002400080a5042e13d40aa400b8006003c00084ed0016209c102803b0026006432f80588033004c005803b0002009c0078205104e000c06a8063017601dc08381850012153c064401380de002e00984a50016036c31b8d95001e012c00c80a700ce0024001800f004e14a40788efd011d00660338009001e012c0008003255a506401380f100ee007a005c0010006003c00580670012006401092ad004e14a40788077003a06fc0c78faf24e900860058019001e019c00480130006000401380f1004203ac930815721321cec3a284f50131008603b801d80ce0024294800101ba018200cc0670012003c00080030022025c03b802709ea07d407885291dd21a1c0de801901a6018200cc16701ee361a005c01d020a0004008800f0032009c622800b03b62ec4078400b80ee000c17c86db0dce0724169800b02a1006600c81e4803b000400884ed0c8202fc03b8013094a000c00e80c116a2072200ec00f1889006600c8bd706f60e5200cc00100ee000c00784f50032123c00e800903ea055403281ff2346017200ec01925ba0044320852d0cee00f200cc00109da2e72009c00109da004c0288019000213b400781210006019c00481e3003a0494956811b00ee009c00fc131253d007600084ed001e0484033800903c6000c66e86e10ea601dc01381fb19ee046a00cc00109da01b2009c00109da02d4413804e802303fc00980670021004e00084f5002203ec007800109da090c00985d102fa3f7400c88971ee2154200cc0fb048600042769049046204840ee8050802703ec121800f000213b48678407003208c40908013025100660018ee721ea03dc6ee4013800213b400790cf080e004407d82430026000c0ed801901f600042768051283208c40639046803301dc15982f90dc21af400ac0f70a11004e000811900f900460428827001e07d407880110032001c23f90d301ee365a008c827001e07d40788007004e03ec00084ed08fe101c7ed81d901ee17246cb8fdd0a1a01ca007cfcd0001001e27a8001805a001c00780010b0e164c07d8011001100060078015000e004c06d82b3005a5054361801d003e003c0168349025e001c2ed800102f90076016800f0692505400a8077025e004c00385db003a4b74010800103d20d4c82f93c102c24022010c013000e00b400794150d86005406d82b3003f00248f288bb01763d0c013401d805a003c1a4801500ee001c00980db0566404a007c00f1796001a009c0070cbe007400980b3019200b40078205214200240038593025e000c00f8939004d007e25084ef0169007600385db005200b200ac65f000d004e003865f0026005408180bb0026018c21885b702de02a43d3815708e225443264015804e02cc031802d001e081408180bb0b6e001c2ed80af02de02a400487a702ae14a462a85e12679004e01d802c801f004c003865f02be00b4001800f0192066c00480270a520862007c077000e176c00a8d95001e0304016800303ba4d1428740158026001c32f815f005a000c17685db005205bc0cb9187001201dc2da809080270b4c00782ed000e176c2fc812300ee461c179865f24d61b8c05a872f002a036c00e801303c900762db816f09de182a00ac077000e176c169865f230e49ac05a84ef01ee08ac104400f805a00ec01680070bb6197c6ca800300ee077415982f90dc2082c1278263011206540b0814f005a001c2ed8003013605b401380b903c9002e68693be800f002c033802b01420054091802d0016209c00a806701e207d40018e891d5a03840078d31003a001c013401d8016019c00a802d104e007c0fa8003001e00ac3288183014216a41ca83130039001e0058067001214a402b8015005a209c00f81f50056028401080f100063ab43288183032e039419a8033000e07e40c781f303fa0be494f84a10c6e097c36d83b70ce61c8416b8100801f002c0168003002a019c004801f005619440c181970142008441380e503ea03c419a80cf02463a24756800701c207e40c781f303fa0be425086370222506407c825f0db6009c04586f50a524a0433983b705ae0b54007402b8016019c00a802d104e) (ReplayFast.packedGroup 6 0x9ac08682b103a21b8435e80270486005200ec661003a003c008806f021a0744371872f0fb601f2010c0230042016c3308023001e00842c0805b00562684106802d804e03da015c02300b638a45228651034a3992010c00f004e020c0358bba8027008c0018081001608fc015885900e500360118f0700ce17b40188803259e003490b885f011e0622007c00f0086004c03382548027004c92e800e802700840138023005a27640698003008a259c0098968808b16c42cd8455034900b629c800f04a20ac40ef81f5004e0522007c027001e0144008c0670049003e011802d008a012403c853903ea003c07b8010808b012c010802300a2276401380d300b601ac871874f0e5e008c02d916b04360692021c5db004100e60f08086804b001c0118021004a04340364037804601b2012c025000e0082012c023004a00dc02d800300ba128431b8027008e014c02181dd03a204cc36d83b5008a01ac02c8055259a517401c85251df9014e0118047006e009c02d800300ba1284029805527e203d401c40538046016c0f0806b0265011e32f80248083008c02d8ee908aa375c0b78052806f19840124009836e002200ec023003900a6011800f0109006e069801a804b000c0148041004a0172014c02300da0bb43338afb094203d45348027000203dc08189c3006e07740e881330dc20ed403586bd16fe14242d990c900510096011805b05da009c01285ff05a601840008219259a00fa012c023045603dc02d808b04121c24023809100c2040c0328045018e0092048c02301ea016a03ac2371d39005e00b8075007d01ce0ba8073038901fe022810d012101f6001805c80ef01dc03f402b80fa00aa004c0770011025603b822e812301dc679408f834200aa046c07717ed022e03b8996811301dc8ce408780ee4642042c01f11dd020621780d080e701cc12b824b1a7d01ce6a282531dcd012e0338020803301dc4ad40178cc23e52007c12304a2003c00c808100960ac4128802701ee34dc37e90d300e603b412c8017016e0922040c25100ce07d40138019001e048c15880f706be3a941168d308033048c007801903ba01dc17c86e30e5e016c0018cf900b90066040802701ee000c6a28019277a3b8a040c0270059003e2b3800e80ff04348d1400f801e042c02d407d979e0bf40bd407b80b6014e035804500ad003e00782388003014c0004037801e00da03cc00f1d9501d600788c880e3003c48a406f801e12c2036c00f1ccd01a631d800080cb003c5464063801e2ae2030c00f1455017e0078a1a80bb003c065405b801e02f202cc00f1511015e0078a8480ab003c55d4051801e275a027c00f123101360078ab68097003c1644049801e258a023c00f130d010e00789828083003c568403f801e2afa01ec00f120d00ee0078a208073003c5134035801e25c2019c4f3000100c600783a3259e00c42f6833c805f007c499402d801e08ac4ed80d301b100ae4238000805308ac1218b8a804f13ec000402389ee0002010c00f18b1007e0078e67001e02f40db800f000213ec033800700ee02f400f8567003a27dc0f08f4901ee00fa00fc00f017a1984598401d801e008a00dc07700d6052a00ccf0700323b9c1208ee4803308f412e8eec802701ac39140119dd2365a007d1590001003622a86b304821b1a005c27708a900260868505007d001e9a98000800713c4000c00100ce0042000c0070006003490f80090016000c0c881ff000201dc00680208003003c7a78000801f003400c80090026000c050800b248206440ff800e8027000c03481ce8003001c0068077000e000c4ee800b022e00240ff800100d200e408f4001803a0284001800b022e002400080770036277400381ff0025007600180df0012002c08b800109da032c06b8637013a023400f81df0262009c2948c7f212a1d443698261046608d400e9323023d007e00580090006045c06f89dd00020274098800f83c601dc084929f004d002e0018c8d003e000c0348029001e002c1a78077000213d42768d671cda336a014c5b7000606cc70c401f800213d40068003039e009c0018077003e0024014809d13ba04240fd8c8c805319840138077003e002404f80db04f607ec008401f800213d400f80030091007e0508077005200ac00f80db02560bb40048027008207ec0a0401f8cc2007a015c0a11e9e007a014c0a3000600a49b48c8c8053028c0088bfb0349007e0508001001e000c27680cb01ae047c03b801f006a1cd426981ca803f01dc0508003023e0b4c06b800109da032c41884f5001e002406f81e305e21b8436d874d0dce1ccc269821b0086304c00983b5099a044c00f8163005e009c110826f06b5007e01680088027000c08f80df03c600a2007c01f0066000c176807700020024015801f05da003c0098003191a01dc01980a326d20ed4010403984e200a2019c00f000602840da40138006003c05081b5000213d400f82d30012004c0f18077004e405c11e9062805b03ec23f88748053034c5fb401f80160066001921e801f01dc001801900d206d400f80110032003c0018009000249040c881310186359c0ab87a7189e50dca1d401f8032000c034800f00120004102801f022e00a408f401f80320814001800f0012000400f802b832200a609880218012000413880dd17ed))) (q (ReplayFast.packedGroup 4 0xa40ff85b101a603dc2cd8dd68033008c091806b001e04340698ee2801300140158023024623ec01780090046048c47d800b07be001400bc1b71d290026002800f036e01d4004400b804a000c3b3822d001a002c0c1400d90c21bcc6f040058046003c02d800d002e07840128005003201ac0698095009e14a410b8c7f007a1d1c392816513d90066011805b0066017403884a1026900160138023002e0034049800f03c2016c03580d3000a023403b8034800b008c00680d3002e05bc22b80050081005e013802500460f7c006805b00d6003c00c80170b62166c038812301ee34f200cc023001a069c02d806b001e000c02e908b0e621b9400c803900bd0066011805b00d6000c02e908b0e5a1d3400781e101a60eca00bc023001e016c03780710271003601280170b5e00540268069004e000c3b3822d001a004a00bc02300b6003c02b8017004e01ec0378018802f008c02d800f004e01fc169816500750056011800f0042005400b805b002200fc0868635005a00740d28054803b005c0088021003900b6011805b0ca2086c01d8063094602242958efd0db5007632f803e802f004400e80150042005c015c661129d005e00b81a5004e090c7748454803b008c0bf801f001e00b4004401580460084007801d004a019c4d88b31007e) (q (ReplayFast.packedGroup 2 0x19840004009806e0024007801f002e00640698217034e002a00ac005002a006c330801c8037003c086801b002a2ddc00fc661000900760118b388033008c59f401780462cc2005c02314890026011800900160f7c00780050246006400f806b0046007c087801680330094011800900160f7c0118019124e) (ReplayFast.packedGroup 0 0x9c0038011002a0094034800300021d9c116800d00250006004800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37998 : (runProg 6 (evenMask 217) (s37998,get4 s37998 0) p37998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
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
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s37998 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4397,Z7644,(R u1 Z5 1)⟩,⟨(R Z943 u27 27),(R Z5396 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1808,Z6120,Z1808,Z1808⟩,⟨(R u57 Z2947 57),(R Z6896 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),Z5599,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6362,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z430 65),Z4949,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z5705,Z1328,Z1328⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6636 u104 104),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3644,(R Z7192 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z653,Z5242,Z653,Z653⟩,⟨(R Z1603 u127 127),(R Z5862 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u20 Z2670 20),(R (R Z6788 u80 80) u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z4060,(R (R Z7429 u80 80) u104 104),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4451,Z7742,(R u65 Z27 65)⟩,⟨(R u20 Z985 20),Z5515,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1837,(R Z6174 u80 80),Z1837,Z1837⟩,⟨(R u121 Z2963 121),(R Z6934 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,(R Z4647 u127 127),Z292,Z292⟩,⟨(R u71 Z1167 71),Z5619,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6424,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩,⟨⟨(R Z488 u76 76),Z4997,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1379 91),Z5750,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2440 111),Z6719,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3691,Z7241,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z713 7),(R Z5276 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5964,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2686 20),Z6809,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4116,(R (R Z7463 u80 80) u104 104),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R Z7803 u104 104),(R u1 Z44 1)⟩,⟨Z1051,Z5548,Z1051,Z1051⟩,⟨Z1895,(R Z6236 u80 80),Z1895,Z1895⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6964,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,(R Z5643 u117 117),Z1223,Z1223⟩,⟨(R (R Z2161 u46 46) u58 58),Z6492,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3519,Z7110,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z552 12),Z5027,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1410 12),Z5786,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2584 u58 58),Z6742,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3741,(R Z7293 u80 80),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z823 1),Z5310,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,Z6004,Z1732,Z1732⟩,⟨Z2828,Z6840,Z2828,Z2828⟩,⟨Z4244,Z7501,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5581 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6304 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7003,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4727 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5678,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),(R Z6550 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3568,(R Z7147 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z625,(R Z5056 u127 127),Z625,Z625⟩,⟨Z1490,Z5829,Z1490,Z1490⟩,⟨Z2651,Z6763,Z2651,Z2651⟩,⟨Z3830,Z7336,Z3830,Z3830⟩⟩,⟨⟨(R u20 Z879 20),Z5361,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1760,Z6060,Z1760,Z1760⟩,⟨(R u64 Z2886 64),(R Z6869 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨(R Z4299 u117 117),(R Z7576 u116 116),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4412,Z7651,(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R Z5407 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1816,Z6132,Z1816,Z1816⟩,⟨(R u121 Z2951 121),Z6911,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z4616,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5605,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6376,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,(R Z7068 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z452 12),Z4968,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1339 u94 94),Z5715,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6656 u104 104),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3653,(R (R Z7197 u80 80) u104 104),Z3653,Z3653⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5247,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1615 64),Z5866,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2674,Z6795,Z2674,Z2674⟩,⟨Z4072,(R (R Z7439 u80 80) u104 104),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4459,Z7748,(R u65 Z31 65)⟩,⟨(R u20 Z989 20),Z5519,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1848,Z6184,Z1848,Z1848⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6939 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,Z4682,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5624 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6444 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,Z7086,Z3469,Z3469⟩⟩,⟨⟨(R Z492 u76 76),Z5007,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1388 91),(R Z5760 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2512 57),(R Z6726 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7249,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),Z5289,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5974,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6817,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4197,(R (R Z7472 u80 80) u116 116),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4496,(R Z7832 u116 116),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),Z5557,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1902,Z6252,Z1902,Z1902⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6977 u104 104),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4708 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1230 u84 84),(R Z5647 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,⟨Z3527,Z7122,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z560 12),(R Z5035 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u91 Z1421 91),(R Z5795 u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2596,Z6748,Z2596,Z2596⟩,⟨Z3776,(R Z7300 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z843 65),(R Z5336 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z6022 u116 116),Z1743,Z1743⟩,⟨Z2836,(R Z6846 u116 116),Z2836,Z2836⟩,⟨(R Z4251 u127 127),Z7513,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4545,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1106,(R Z5585 u127 127),Z1106,Z1106⟩,⟨Z1960,(R Z6316 u80 80),Z1960,Z1960⟩,⟨Z3318,(R Z7038 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R Z4731 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5686 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2232 111),Z6568,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3591,(R Z7158 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z631,Z5199,Z631,Z631⟩,⟨(R Z1498 u94 94),(R Z5833 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2657,Z6767,Z2657,Z2657⟩,⟨Z3859,(R Z7360 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z899,(R Z5372 u127 127),Z899,Z899⟩,⟨Z1764,Z6076,Z1764,Z1764⟩,⟨(R u64 Z2898 64),Z6884,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨Z4307,Z7588,Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4420 u127 127),(R Z7692 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z975 20),(R (R Z5414 u117 117) u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1821,Z6144,Z1821,Z1821⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,Z4632,Z269,Z269⟩,⟨(R u7 Z1145 7),Z5609,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,Z6400,Z2042,Z2042⟩,⟨Z3425,(R Z7072 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z472,Z4976,Z472,Z472⟩,⟨(R u91 Z1370 91),Z5730,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2339,(R (R Z6684 u104 104) u116 116),Z2339,Z2339⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5257 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5870 u117 117) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2678,Z6799,Z2678,Z2678⟩,⟨Z4088,(R Z7447 u80 80),Z4088,Z4088⟩⟩⟩,⟨⟨⟨Z35,Z4464,(R Z7754 u104 104),Z35⟩,⟨(R u20 Z996 20),(R Z5531 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1871,Z6196,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6948,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4687,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),Z5629,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2123 121),Z6456,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3475,Z7094,Z3475,Z3475⟩⟩,⟨⟨(R u91 Z531 91),Z5013,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1392 91),(R Z5778 u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2542 121),Z6734,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7267 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5302 u127 127),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1703 65),Z5984,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),Z6823,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4224,(R (R (R Z7481 u80 80) u104 104) u116 116),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4503,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R Z1921 u117 117),Z6268,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6986,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4716 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5651 u127 127),Z1235,Z1235⟩,⟨Z2209,(R Z6528 u116 116),Z2209,Z2209⟩,⟨Z3533,Z7130,Z3533,Z3533⟩⟩,⟨⟨Z602,(R Z5047 u117 117),Z602,Z602⟩,⟨Z1447,(R Z5810 u127 127),Z1447,Z1447⟩,⟨(R Z2610 u116 116),Z6753,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3783,Z7309,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z851 65),Z5342,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,Z6032,Z1751,Z1751⟩,⟨(R (R Z2872 u117 117) u127 127),Z6856,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4268,Z7523,Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4550 u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,Z5589,Z1114,Z1114⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6332 u80 80) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3326,Z7043,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5697 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6594 u116 116),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3610,(R Z7173 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z641,Z5222,Z641,Z641⟩,⟨(R Z1578 u27 27),(R Z5837 u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2661 u116 116),(R Z6774 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3864,(R Z7401 u80 80),Z3864,Z3864⟩⟩,⟨⟨Z910,(R Z5378 u117 117),Z910,Z910⟩,⟨Z1788,Z6100,Z1788,Z1788⟩,⟨(R (R Z2928 u104 104) u128 128),Z6888,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4312 u127 127),(R Z7592 u104 104),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4431,(R Z7716 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z979 20),Z5509,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1828,(R Z6162 u116 116),Z1828,Z1828⟩,⟨(R u121 Z2959 121),Z6926,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z288,Z4641,Z288,Z288⟩,⟨(R u71 Z1158 71),Z5614,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u48 48),Z6410,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3441,(R Z7076 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z484,(R Z4987 u117 117),Z484,Z484⟩,⟨(R u91 Z1375 91),Z5745,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6713,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3677,Z7217,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5266,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5956,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2682 20),Z6805,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R Z4108 u117 117),(R (R Z7456 u80 80) u104 104),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4471,(R Z7768 u116 116),(R u1 Z39 1)⟩,⟨Z1041,(R Z5538 u117 117),Z1041,Z1041⟩,⟨Z1885,(R Z6216 u104 104),Z1885,Z1885⟩,⟨(R u57 Z3032 57),Z6959,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4692 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z5639 u117 117),Z1210,Z1210⟩,⟨Z2131,Z6472,Z2131,Z2131⟩,⟨Z3508,Z7100,Z3508,Z3508⟩⟩,⟨⟨(R u12 Z547 12),Z5018,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u12 Z1406 12),(R Z5782 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2560,Z6738,Z2560,Z2560⟩,⟨Z3735,(R Z7278 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z782 u48 48),(R Z5306 u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1723,Z5992,Z1723,Z1723⟩,⟨(R Z2821 u117 117),Z6830,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4236,Z7490,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5577 u117 117),Z1088,Z1088⟩,⟨Z1925,Z6292,Z1925,Z1925⟩,⟨(R u64 Z3220 64),(R Z6996 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4722,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),(R Z5662 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2219 108),Z6542,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3551,Z7137,Z3551,Z3551⟩⟩,⟨⟨Z615,(R Z5052 u117 117),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5816 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2619,Z6757,Z2619,Z2619⟩,⟨Z3806,Z7326,Z3806,Z3806⟩⟩,⟨⟨Z859,(R Z5348 u117 117),Z859,Z859⟩,⟨Z1756,Z6048,Z1756,Z1756⟩,⟨(R (R Z2877 u117 117) u127 127),Z6863,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4284,(R Z7544 u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),Z5595,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z6352,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z7054,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),Z4944,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5701 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2282 108),(R Z6612 u104 104),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3632,(R Z7183 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z649,(R Z5234 u127 127),Z649,Z649⟩,⟨(R u91 Z1584 91),(R Z5858 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2665,(R Z6782 u80 80),Z2665,Z2665⟩,⟨Z3880,(R Z7413 u80 80),Z3880,Z3880⟩⟩,⟨⟨(R Z914 u84 84),Z5382,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1794,(R Z6110 u80 80),Z1794,Z1794⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4384,(R Z7632 u116 116),Z4384,Z4384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4400,Z7646,(R u1 Z6 1)⟩,⟨(R u91 Z958 91),(R Z5404 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,Z6124,Z1813,Z1813⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6899 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4586 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5600,Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6364,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3380,Z7062,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),Z4950,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),(R Z5706 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6646 u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3645,(R Z7193 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z654,Z5244,Z654,Z654⟩,⟨Z1606,(R Z5863 u117 117),Z1606,Z1606⟩,⟨Z2671,(R (R Z6791 u80 80) u116 116),Z2671,Z2671⟩,⟨Z4068,(R Z7433 u80 80),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4452,(R Z7743 u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z986 20),Z5516,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1842 u44 44),(R Z6176 u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2964 121),(R Z6935 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z293,(R Z4648 u127 127),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5621 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6428,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3454,Z7083,Z3454,Z3454⟩⟩,⟨⟨(R Z489 u76 76),Z5000,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1381 91),(R Z5751 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u111 Z2453 111) u127 127),Z6720,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3694,(R Z7243 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z716 7),Z5282,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z6811,Z2735,Z2735⟩,⟨(R Z4118 u127 127),(R (R Z7466 u80 80) u116 116),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4491,(R (R Z7810 u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z1054,Z5549,Z1054,Z1054⟩,⟨Z1897,Z6240,Z1897,Z1897⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6965,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,Z5644,Z1224,Z1224⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6500,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3522,Z7112,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z554 12),Z5031,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z5787 u127 127),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6743 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,(R Z7294 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z825 1),(R Z5311 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1735,Z6008,Z1735,Z1735⟩,⟨Z2830,Z6841,Z2830,Z2830⟩,⟨Z4247,Z7506,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5582 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6308 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7007 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4728 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5679 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u108 Z2224 108),(R Z6552 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3569,(R Z7150 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z626,Z5195,Z626,Z626⟩,⟨(R Z1495 u94 94),Z5830,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2652,(R Z6764 u80 80),Z2652,Z2652⟩,⟨Z3833,Z7337,Z3833,Z3833⟩⟩,⟨⟨Z882,(R Z5362 u127 127),Z882,Z882⟩,⟨Z1761,Z6062,Z1761,Z1761⟩,⟨(R u64 Z2887 64),(R Z6872 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4300 u117 117),Z7578,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4415,(R Z7676 u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z972 20),Z5410,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨(R u121 Z2952 121),(R Z6912 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z264,(R Z4618 u127 127),Z264,Z264⟩,⟨(R u7 Z1139 7),Z5606,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6380,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3386,(R Z7069 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z453 12),Z4969,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1340 u94 94),(R Z5716 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u111 Z2332 111),(R Z6668 u116 116),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3656,(R (R Z7200 u80 80) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5254 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1623,(R Z5867 u127 127),Z1623,Z1623⟩,⟨(R u20 Z2675 20),Z6796,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z4076,(R (R Z7442 u80 80) u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4460,(R Z7749 u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z990 20),(R Z5520 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z1853 108),Z6188,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6940 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z297,Z4683,Z297,Z297⟩,⟨(R u71 Z1175 71),Z5626,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6448,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,Z7087,Z3470,Z3470⟩⟩,⟨⟨Z493,(R Z5008 u117 117),Z493,Z493⟩,⟨(R u91 Z1389 91),Z5766,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7255 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),Z5290,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6818,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4200,(R Z7473 u80 80),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4499 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),Z5561,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1918 u117 117),Z6256,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u108 Z3107 108),(R Z6980 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4711 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R Z5648 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2177 108),(R Z6514 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3528,(R Z7123 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z563 12),(R Z5043 u117 117),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u91 Z1424 91),Z5805,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2605,(R Z6749 u80 80),Z2605,Z2605⟩,⟨Z3778,(R Z7301 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z845 65),Z5337,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z6024 u116 116),Z1744,Z1744⟩,⟨Z2839,Z6850,Z2839,Z2839⟩,⟨(R Z4252 u127 127),Z7515,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4546,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R Z5586 u127 127),Z1108,Z1108⟩,⟨Z1969,(R Z6320 u80 80),Z1969,Z1969⟩,⟨Z3319,Z7039,Z3319,Z3319⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4732 u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1280 121),Z5693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2233 111),Z6576,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3593,Z7162,Z3593,Z3593⟩⟩,⟨⟨Z632,Z5205,Z632,Z632⟩,⟨Z1553,(R (R Z5834 u117 117) u127 127),Z1553,Z1553⟩,⟨Z2658,Z6769,Z2658,Z2658⟩,⟨Z3861,(R Z7398 u80 80),Z3861,Z3861⟩⟩,⟨⟨Z907,Z5374,Z907,Z907⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨Z2908,Z6885,Z2908,Z2908⟩,⟨Z4308,Z7589,Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4422,(R Z7695 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),Z5415,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4635 u117 117),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5611,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2051 u48 48),Z6404,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3427,(R Z7073 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z473,Z4977,Z473,Z473⟩,⟨(R u91 Z1372 91),(R Z5731 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u110 110),(R Z6688 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3670,Z7205,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5262,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5871 u117 117) u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2679 20),Z6800,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z4092,(R (R Z7448 u80 80) u104 104),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4466 u127 127),(R Z7757 u116 116),(R u1 Z36 1)⟩,⟨Z1023,Z5532,Z1023,Z1023⟩,⟨Z1873,Z6200,Z1873,Z1873⟩,⟨(R u57 Z3021 57),Z6951,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4688,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1195 20),Z5630,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2125 121),Z6460,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3501,Z7095,Z3501,Z3501⟩⟩,⟨⟨(R u91 Z535 91),Z5015,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1393 91),(R Z5779 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2547 121),Z6735,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,(R Z7270 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5303 u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),(R Z6827 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4231,(R (R Z7482 u80 80) u104 104),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5565 u127 127),Z1077,Z1077⟩,⟨(R Z1922 u117 117),Z6272,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3197 126),(R Z6990 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4718 u117 117) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5652 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6532,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3534,(R Z7132 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z605,Z5048,Z605,Z605⟩,⟨Z1461,(R Z5812 u117 117),Z1461,Z1461⟩,⟨Z2611,Z6754,Z2611,Z2611⟩,⟨Z3801,Z7320,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),Z5343,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z6036,Z1752,Z1752⟩,⟨(R (R Z2873 u117 117) u127 127),Z6857,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4271,(R Z7526 u104 104),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4551 u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1115,Z5592,Z1115,Z1115⟩,⟨(R Z1975 u110 110),(R (R Z6342 u80 80) u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3327,Z7046,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R Z4936 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5698 u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2276 108),(R Z6596 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3611,Z7175,Z3611,Z3611⟩⟩,⟨⟨Z644,Z5225,Z644,Z644⟩,⟨(R u91 Z1580 91),Z5854,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2662 u116 116),(R Z6777 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3866,(R Z7403 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R Z911 u84 84),Z5379,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1790,Z6102,Z1790,Z1790⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6889,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨Z4372,(R Z7595 u116 116),Z4372,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4435,(R Z7721 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),Z5510,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1830,(R Z6164 u116 116),Z1830,Z1830⟩,⟨(R u121 Z2960 121),Z6931,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,Z4643,Z289,Z289⟩,⟨(R u71 Z1161 71),Z5615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u48 48),Z6412,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3443,(R (R Z7077 u80 80) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z485,Z4988,Z485,Z485⟩,⟨(R u91 Z1376 91),(R Z5747 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6715,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3679,(R Z7225 u116 116),Z3679,Z3679⟩⟩,⟨⟨Z705,(R Z5267 u127 127),Z705,Z705⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2683,Z6806,Z2683,Z2683⟩,⟨Z4112,(R (R Z7459 u80 80) u116 116),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4472,Z7797,(R u1 Z40 1)⟩,⟨Z1044,Z5539,Z1044,Z1044⟩,⟨Z1888,(R Z6226 u116 116),Z1888,Z1888⟩,⟨(R u121 Z3046 121),Z6960,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4695 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,Z5640,Z1212,Z1212⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6476 u104 104),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3509,Z7101,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z548 12),Z5019,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1407,(R Z5783 u117 117),Z1407,Z1407⟩,⟨Z2576,Z6739,Z2576,Z2576⟩,⟨Z3737,(R (R Z7285 u104 104) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z811,(R Z5307 u117 117),Z811,Z811⟩,⟨Z1724,Z5996,Z1724,Z1724⟩,⟨Z2825,Z6832,Z2825,Z2825⟩,⟨(R Z4239 u117 117),Z7494,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),Z5578,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R Z6294 u80 80),Z1928,Z1928⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6999 u116 116),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4723,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5668 u117 117),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6544,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3563,(R Z7140 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z620,(R (R Z5053 u117 117) u127 127),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5826,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2620,Z6758,Z2620,Z2620⟩,⟨Z3808,(R Z7327 u104 104),Z3808,Z3808⟩⟩,⟨⟨Z864,Z5349,Z864,Z864⟩,⟨Z1757,Z6052,Z1757,Z1757⟩,⟨Z2878,(R Z6864 u104 104),Z2878,Z2878⟩,⟨Z4291,(R Z7550 u116 116),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4579,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5596,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z6356,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),Z4946,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z5702 u117 117),Z1316,Z1316⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z6622 u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3633,(R Z7186 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z650,Z5237,Z650,Z650⟩,⟨(R u91 Z1585 91),(R (R Z5859 u117 117) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2667,(R Z6783 u80 80),Z2667,Z2667⟩,⟨Z3881,(R Z7417 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z915,Z5388,Z915,Z915⟩,⟨Z1797,(R Z6112 u80 80),Z1797,Z1797⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4388,Z7633,Z4388,Z4388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4404,(R Z7647 u104 104),(R u1 Z7 1)⟩,⟨(R u91 Z961 91),Z5405,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,Z6128,Z1814,Z1814⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4587 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5602,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6370,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,(R Z7063 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z436,(R Z4951 u127 127),Z436,Z436⟩,⟨(R Z1337 u94 94),(R Z5707 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6648 u116 116),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3649,(R Z7194 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨Z1612,(R Z5864 u117 117),Z1612,Z1612⟩,⟨Z2672,Z6793,Z2672,Z2672⟩,⟨Z4069,(R Z7436 u80 80),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4455 u117 117),(R Z7746 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z987 20),(R Z5517 u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1844 u44 44),Z6178,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6936 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,Z4675,Z294,Z294⟩,⟨(R u71 Z1171 71),Z5622,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z6432 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3456,Z7084,Z3456,Z3456⟩⟩,⟨⟨(R Z490 u76 76),(R Z5001 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1384 91),(R Z5752 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2507,Z6723,Z2507,Z2507⟩,⟨Z3696,(R Z7246 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z719 7),Z5283,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5970 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6812,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4119 u127 127),(R Z7468 u80 80),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,Z7822,(R u65 Z63 65)⟩,⟨Z1060,(R Z5550 u127 127),Z1060,Z1060⟩,⟨Z1898,Z6244,Z1898,Z1898⟩,⟨Z3071,Z6974,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,Z5645,Z1228,Z1228⟩,⟨(R u108 Z2164 108),Z6502,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3524,Z7119,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z557 12),(R Z5032 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u20 Z1412 20),(R Z5788 u127 127),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6746 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3763,(R Z7295 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z827 1),(R Z5312 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1739,(R Z6010 u104 104),Z1739,Z1739⟩,⟨Z2833,Z6842,Z2833,Z2833⟩,⟨Z4248,(R Z7510 u116 116),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4543,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z5583 u117 117) u127 127),Z1103,Z1103⟩,⟨Z1956,(R Z6310 u80 80),Z1956,Z1956⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7025 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4729 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5683 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 Z2225 108),(R Z6562 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3570,(R Z7153 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z628,Z5196,Z628,Z628⟩,⟨(R Z1496 u94 94),(R Z5831 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2655,Z6765,Z2655,Z2655⟩,⟨Z3841,(R Z7338 u104 104),Z3841,Z3841⟩⟩,⟨⟨Z895,Z5364,Z895,Z895⟩,⟨Z1762,Z6068,Z1762,Z1762⟩,⟨Z2888,(R (R Z6876 u104 104) u116 116),Z2888,Z2888⟩,⟨Z4303,Z7581,Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4416,Z7689,(R u1 Z17 1)⟩,⟨(R u20 Z973 20),(R Z5411 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R Z6915 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,(R Z4619 u127 127),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5607 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6384 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3388,(R Z7070 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z456 12),Z4971,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1368 91),Z5723,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2334 111),Z6672,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3658,Z7202,Z3658,Z3658⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5255,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),(R Z5868 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u20 Z2676 20),Z6797,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4080,(R Z7443 u80 80),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4462,(R Z7752 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z991 20),(R Z5528 u117 117),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u108 Z1859 108),Z6192,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3018,(R (R Z6941 u80 80) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z298,Z4684,Z298,Z298⟩,⟨Z1177,Z5627,Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6452,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3472,(R Z7090 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z494 12),Z5009,(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R u91 Z1390 91),(R Z5767 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7265,Z3712,Z3712⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5291 u127 127),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),Z6819,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4204,(R (R Z7474 u80 80) u104 104),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4500 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5562 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1919,Z6260,Z1919,Z1919⟩,⟨(R (R Z3119 u116 116) u128 128),Z6982,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4712 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R (R Z5649 u117 117) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2187 u110 110),(R Z6516 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3530,(R Z7126 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z5045,(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨(R u91 Z1427 91),(R Z5806 u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2607 u116 116),Z6750,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3780,(R (R Z7302 u80 80) u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z847 65),Z5338,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z6028,Z1746,Z1746⟩,⟨Z2857,(R Z6851 u104 104),Z2857,Z2857⟩,⟨Z4260,Z7516,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4547,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1109,Z5587,Z1109,Z1109⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6324 u80 80),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3321,Z7040,Z3321,Z3321⟩⟩,⟨⟨Z387,Z4921,Z387,Z387⟩,⟨Z1288,Z5695,Z1288,Z1288⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6580,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3594,(R (R Z7165 u104 104) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z635,Z5206,Z635,Z635⟩,⟨Z1557,Z5835,Z1557,Z1557⟩,⟨Z2659,Z6770,Z2659,Z2659⟩,⟨Z3862,(R Z7399 u80 80),Z3862,Z3862⟩⟩,⟨⟨Z908,Z5376,Z908,Z908⟩,⟨Z1773,(R Z6084 u104 104),Z1773,Z1773⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6886 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4310 u127 127),Z7590,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4423,Z7696,(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z5416 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1824,(R Z6150 u104 104),Z1824,Z1824⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z284,(R Z4636 u117 117),Z284,Z284⟩,⟨(R u7 Z1148 7),Z5612,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u48 48),Z6406,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3433,(R Z7074 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z476,Z4981,Z476,Z476⟩,⟨(R u91 Z1373 91),Z5741,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z6710 u116 116),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3671,Z7207,Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5263,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5872 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2680,(R Z6801 u104 104),Z2680,Z2680⟩,⟨Z4100,(R (R Z7451 u80 80) u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4467 u127 127),Z7758,(R u1 Z37 1)⟩,⟨Z1032,Z5533,Z1032,Z1032⟩,⟨Z1876,Z6208,Z1876,Z1876⟩,⟨(R u57 Z3029 57),Z6953,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4690 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1200 20),(R Z5631 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2126 121),Z6464,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3503,Z7096,Z3503,Z3503⟩⟩,⟨⟨(R u91 Z538 91),Z5016,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1394,Z5780,Z1394,Z1394⟩,⟨(R u121 Z2548 121),Z6736,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,(R Z7273 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u12 Z759 12),Z5304,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z6828,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4232,(R (R Z7488 u80 80) u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R Z6276 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3204 126),Z6993,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4719 u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R Z5659 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6536,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3546,(R Z7135 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z606,Z5049,Z606,Z606⟩,⟨(R (R Z1469 u30 30) u61 61),Z5814,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z6755,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3803,Z7322,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),Z5344,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6858 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4272,(R Z7529 u116 116),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4571,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,Z5593,Z1118,Z1118⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6344 u80 80) u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3328,(R Z7048 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4939,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u58 58),Z5699,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6600,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3613,Z7178,Z3613,Z3613⟩⟩,⟨⟨Z646,Z5226,Z646,Z646⟩,⟨Z1581,Z5855,Z1581,Z1581⟩,⟨(R Z2663 u116 116),(R Z6779 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3868,(R (R Z7409 u80 80) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R Z912 u84 84),Z5380,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1791,Z6104,Z1791,Z1791⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6890,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨Z4376,Z7596,Z4376,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4440,(R Z7732 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),Z5511,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1831,Z6168,Z1831,Z1831⟩,⟨(R u121 Z2961 121),(R Z6932 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,Z4644,Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5616 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u48 48),Z6416,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3446,(R (R Z7080 u80 80) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z486,Z4989,Z486,Z486⟩,⟨(R u91 Z1377 91),(R Z5748 u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z6716 u80 80),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3689,Z7237,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z707 7),Z5274,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5960,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2684 20),Z6807,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z4113,(R Z7461 u80 80),Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4475,(R Z7798 u104 104),(R u1 Z41 1)⟩,⟨Z1047,Z5540,Z1047,Z1047⟩,⟨Z1893,(R Z6228 u116 116),Z1893,Z1893⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6961,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4699,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,Z5641,Z1217,Z1217⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6486 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3512,(R Z7105 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z549 12),(R Z5020 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5784 u117 117),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6740,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3738,(R Z7286 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R Z5308 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,⟨Z2826,Z6833,Z2826,Z2826⟩,⟨(R Z4240 u117 117),Z7495,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4532,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5579,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z6296 u80 80),Z1931,Z1931⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7000,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4724,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z5670,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6546,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3564,(R Z7143 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z621,Z5054,Z621,Z621⟩,⟨Z1485,(R Z5827 u127 127),Z1485,Z1485⟩,⟨Z2623,(R Z6759 u104 104),Z2623,Z2623⟩,⟨Z3809,Z7332,Z3809,Z3809⟩⟩,⟨⟨(R u20 Z875 20),Z5350,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1758,Z6056,Z1758,Z1758⟩,⟨Z2884,(R Z6867 u116 116),Z2884,Z2884⟩,⟨Z4292,(R Z7566 u116 116),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4582,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5597 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),Z4947,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5703 u117 117),Z1317,Z1317⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6628,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3635,(R Z7189 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z651,Z5239,Z651,Z651⟩,⟨(R u91 Z1590 91),Z5860,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2668,(R Z6785 u80 80),Z2668,Z2668⟩,⟨Z3918,(R (R Z7421 u80 80) u116 116),Z3918,Z3918⟩⟩,⟨⟨(R Z916 u84 84),(R Z5389 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1799,Z6114,Z1799,Z1799⟩,⟨(R u57 Z2945 57),Z6894,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4390,Z7637,Z4390,Z4390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4408 u117 117),(R Z7650 u116 116),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),Z5406,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R u121 Z2950 121),Z6909,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4614,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5604 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6372,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3384,Z7067,Z3384,Z3384⟩⟩,⟨⟨Z440,Z4966,Z440,Z440⟩,⟨Z1338,Z5714,Z1338,Z1338⟩,⟨(R (R Z2320 u46 46) u61 61),Z6652,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,(R Z7195 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z663,(R Z5246 u127 127),Z663,Z663⟩,⟨Z1614,(R (R Z5865 u117 117) u127 127),Z1614,Z1614⟩,⟨(R u20 Z2673 20),Z6794,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z4071,(R Z7438 u80 80),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4456 u117 117),Z7747,(R u65 Z30 65)⟩,⟨(R u20 Z988 20),Z5518,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u108 Z1846 108),Z6180,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z295,(R Z4679 u117 117),Z295,Z295⟩,⟨(R u71 Z1172 71),Z5623,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z6442 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3458,Z7085,Z3458,Z3458⟩⟩,⟨⟨Z491,Z5002,Z491,Z491⟩,⟨(R u91 Z1387 91),Z5759,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2509 57),Z6725,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z7247,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),(R Z5284 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5972 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6816 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4191,(R (R Z7469 u80 80) u104 104),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4495,(R (R Z7825 u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z1070,Z5556,Z1070,Z1070⟩,⟨Z1899,Z6248,Z1899,Z1899⟩,⟨(R u64 Z3089 64),Z6976,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4707 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5646 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2166 108),Z6508,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3525,Z7120,Z3525,Z3525⟩⟩,⟨⟨(R u12 Z558 12),Z5034,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5794,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2592,Z6747,Z2592,Z2592⟩,⟨Z3775,(R Z7298 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z840 65),Z5330,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z6012 u104 104),Z1741,Z1741⟩,⟨Z2834,(R Z6843 u104 104),Z2834,Z2834⟩,⟨(R Z4250 u127 127),Z7512,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z4544,Z141,Z141⟩,⟨Z1105,Z5584,Z1105,Z1105⟩,⟨Z1957,(R Z6312 u80 80),Z1957,Z1957⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7026,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4730 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5685,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2230,(R Z6564 u116 116),Z2230,Z2230⟩,⟨Z3589,(R Z7156 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z629,Z5198,Z629,Z629⟩,⟨(R Z1497 u94 94),(R Z5832 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2656,Z6766,Z2656,Z2656⟩,⟨Z3854,Z7356,Z3854,Z3854⟩⟩,⟨⟨Z897,Z5371,Z897,Z897⟩,⟨Z1763,Z6072,Z1763,Z1763⟩,⟨Z2897,(R Z6883 u116 116),Z2897,Z2897⟩,⟨Z4304,(R Z7586 u116 116),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4418 u127 127),Z7691,(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R Z5413 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1819,Z6140,Z1819,Z1819⟩,⟨(R u121 Z2954 121),Z6918,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,Z4631,Z268,Z268⟩,⟨(R u7 Z1143 7),Z5608,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6394 u116 116),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3390,(R Z7071 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z459,(R Z4975 u117 117),Z459,Z459⟩,⟨(R u91 Z1369 91),(R Z5724 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u111 Z2336 111),(R (R Z6682 u104 104) u116 116),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩,⟨⟨Z683,Z5256,Z683,Z683⟩,⟨Z1637,(R Z5869 u117 117),Z1637,Z1637⟩,⟨Z2677,Z6798,Z2677,Z2677⟩,⟨Z4084,(R Z7445 u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4463,Z7753,(R u65 Z34 65)⟩,⟨(R u20 Z994 20),Z5530,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6194,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z3019 57),(R (R Z6944 u80 80) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4686,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5628 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6454,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3473,(R Z7093 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R Z519 u27 27),Z5010,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1391 91),Z5777,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2541 121),(R Z6733 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z7266,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5980,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),Z6822,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4211,(R Z7478 u80 80),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4502,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),Z5563,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),Z6264,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6983,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,(R Z4715 u117 117),Z334,Z334⟩,⟨(R Z1234 u84 84),Z5650,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2189,(R Z6526 u116 116),Z2189,Z2189⟩,⟨Z3531,Z7129,Z3531,Z3531⟩⟩,⟨⟨Z599,(R Z5046 u127 127),Z599,Z599⟩,⟨(R (R Z1446 u76 76) u84 84),Z5809,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2608 u116 116),Z6751,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3782,Z7308,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z849 65),Z5340,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z6030,Z1750,Z1750⟩,⟨Z2858,(R Z6854 u116 116),Z2858,Z2858⟩,⟨Z4264,(R Z7520 u116 116),Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4548,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1112,Z5588,Z1112,Z1112⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6328 u80 80),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3322,Z7042,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z5696,Z1302,Z1302⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6584 u104 104),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3596,(R Z7166 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z637,(R Z5207 u127 127),Z637,Z637⟩,⟨(R Z1574 u27 27),(R Z5836 u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2660 u116 116),Z6772,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3863,(R Z7400 u80 80),Z3863,Z3863⟩⟩,⟨⟨Z909,Z5377,Z909,Z909⟩,⟨Z1787,(R Z6094 u116 116),Z1787,Z1787⟩,⟨(R (R Z2926 u116 116) u128 128),Z6887,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4311 u127 127),Z7591,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4428,Z7706,(R u65 Z22 65)⟩,⟨(R u20 Z978 20),(R Z5417 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1825,(R Z6152 u104 104),Z1825,Z1825⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,Z4640,Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5613 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z6408,Z2053,Z2053⟩,⟨Z3439,(R Z7075 u80 80),Z3439,Z3439⟩⟩,⟨⟨Z483,Z4983,Z483,Z483⟩,⟨(R u91 Z1374 91),(R Z5742 u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6712 u116 116),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3672,(R Z7213 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5265,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5954,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2681 20),(R Z6804 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z4104,(R Z7455 u80 80),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4468 u127 127),(R (R Z7761 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z1038,Z5537,Z1038,Z1038⟩,⟨Z1879,Z6212,Z1879,Z1879⟩,⟨(R u57 Z3030 57),(R Z6957 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4691 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,Z5638,Z1206,Z1206⟩,⟨(R u121 Z2128 121),Z6468,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3505,Z7097,Z3505,Z3505⟩⟩,⟨⟨(R Z541 u76 76),(R Z5017 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 Z1405 20),Z5781,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2556 u117 117),Z6737,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3733,(R Z7276 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z770 12),Z5305,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1720,Z5990,Z1720,Z1720⟩,⟨(R u126 Z2818 126),Z6829,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4235,Z7489,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5576 u127 127),Z1082,Z1082⟩,⟨Z1924,(R Z6288 u116 116),Z1924,Z1924⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6995,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4720 u117 117) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),Z5661,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2217 108),Z6538,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3550,Z7136,Z3550,Z3550⟩⟩,⟨⟨Z609,(R Z5051 u117 117),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5815 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,Z6756,Z2613,Z2613⟩,⟨Z3805,Z7325,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),Z5346,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z6044 u80 80),Z1755,Z1755⟩,⟨(R Z2876 u127 127),(R Z6861 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4276,Z7540,Z4276,Z4276⟩⟩⟩,⟨⟨⟨Z194,Z4572,Z194,Z194⟩,⟨Z1121,(R Z5594 u117 117),Z1121,Z1121⟩,⟨Z1977,(R Z6348 u80 80),Z1977,Z1977⟩,⟨Z3337,(R Z7051 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),Z4941,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5700,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6604,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3620,Z7179,Z3620,Z3620⟩⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨Z1582,(R Z5856 u127 127),Z1582,Z1582⟩,⟨(R Z2664 u116 116),(R Z6780 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3875,(R Z7412 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R Z913 u84 84),(R Z5381 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1793,Z6108,Z1793,Z1793⟩,⟨(R u57 Z2939 57),Z6891,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4380,(R Z7621 u116 116),Z4380,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4448,(R Z7739 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z983 20),Z5513,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1834,Z6172,Z1834,Z1834⟩,⟨(R u121 Z2962 121),(R Z6933 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,(R Z4646 u127 127),Z291,Z291⟩,⟨(R u71 Z1165 71),Z5617,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨Z3447,(R Z7081 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z487 u76 76),(R Z4990 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1378 91),(R (R Z5749 u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2438 111),Z6717,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3690,Z7240,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2685 20),Z6808,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4115,(R Z7462 u80 80),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R Z7801 u116 116),(R u1 Z42 1)⟩,⟨Z1049,(R Z5541 u127 127),Z1049,Z1049⟩,⟨Z1894,Z6232,Z1894,Z1894⟩,⟨(R u121 Z3058 121),Z6962,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4700,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5642 u127 127),Z1222,Z1222⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6488 u116 116),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3515,Z7107,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z551 12),Z5021,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u20 Z1409 20),(R (R Z5785 u117 117) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6741,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3739,(R Z7292 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5309 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6000,Z1729,Z1729⟩,⟨Z2827,(R Z6837 u116 116),Z2827,Z2827⟩,⟨Z4243,(R Z7499 u116 116),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4535,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5580 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1937,(R Z6300 u80 80),Z1937,Z1937⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7001,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4726 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R Z5671 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6548,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3566,Z7146,Z3566,Z3566⟩⟩,⟨⟨Z623,(R Z5055 u127 127),Z623,Z623⟩,⟨Z1487,(R Z5828 u117 117),Z1487,Z1487⟩,⟨Z2632,(R Z6762 u116 116),Z2632,Z2632⟩,⟨Z3823,Z7335,Z3823,Z3823⟩⟩,⟨⟨(R u20 Z877 20),(R Z5351 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1759,Z6058,Z1759,Z1759⟩,⟨Z2885,Z6868,Z2885,Z2885⟩,⟨Z4296,Z7568,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4583,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),Z5598,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z6360,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3376,Z7059,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R Z4948 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5704 u117 117) u127 127),Z1322,Z1322⟩,⟨Z2295,Z6632,Z2295,Z2295⟩,⟨Z3642,(R Z7191 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z652,Z5241,Z652,Z652⟩,⟨(R u91 Z1591 91),(R Z5861 u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2669,(R Z6786 u80 80),Z2669,Z2669⟩,⟨Z4056,(R Z7428 u80 80),Z4056,Z4056⟩⟩,⟨⟨Z917,Z5395,Z917,Z917⟩,⟨Z1805,Z6116,Z1805,Z1805⟩,⟨(R u57 Z2946 57),Z6895,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4392,(R Z7641 u116 116),Z4392,Z4392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37998 ok37998)
