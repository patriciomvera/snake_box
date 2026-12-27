import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163071557696) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 100062269603894) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 666609715362562060) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326235) (lf 6789194543922755797030) (lf 3326235) (lf 3326235))) (node (node (lf 9664798852) (lf 810733703289798684) (lf 9664798852) (lf 9664798852)) (node (lf 16040452263) (lf 117656200593480) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 6051225691885624573972) (lf 52232641470535) (lf 52232641470535)) (node (lf 3457357) (lf 909828285167910968) (lf 3457357) (lf 3457357))) (node (node (lf 5570207763) (lf 864793387331960872) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 123153758847072) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338137) (lf 8191093041535610290198) (lf 6510338137) (lf 6510338137)) (lf 1105960)) (node (node (lf 10537361549) (lf 94566456524844) (lf 10537361549) (lf 10537361549)) (node (lf 35737953509409) (lf 7231862342004387381256) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859763) (lf 828759092217905184) (lf 1859763) (lf 1859763)) (lf 119857237147676))) (node (node (node (lf 1597573) (lf 15704342600) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 100064014680118) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 7231817308207136849932) (lf 6375989323) (lf 6375989323)) (node (lf 3457321) (lf 882796791798988838) (lf 3457321) (lf 3457321))) (node (node (lf 95118293082253) (lf 8633941003393546321948) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 8265105227498765598796) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 882786895388737556) (lf 1777753) (lf 1777753)) (node (lf 3408215) (lf 972885277557702724) (lf 3408215) (lf 3408215))) (node (node (lf 10182981059645083369476) (lf 116554944118824) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405154423445291048) (lf 7453115184498247565320) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15772442787) (lf 7969849206241004863510) (lf 15772442787) (lf 15772442787)) (lf 14630469643)) (node (node (lf 14966579355) (lf 864790092957876276) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 16510550200) (lf 972885277557686304) (lf 16510550200) (lf 16510550200)) (lf 15033172008))) (node (node (node (lf 1409392645) (lf 119861129461846) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 8265096213702441074752) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 7010501415318493364236) (lf 5839167571) (lf 5839167571)) (node (lf 3522869) (lf 8191183124523274141738) (lf 3522869) (lf 3522869))) (node (node (lf 1302673) (lf 981870489130188828) (lf 1302673) (lf 1302673)) (node (lf 31339638464533) (lf 981901275455766612) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569931) (lf 6789149498030877360148) (lf 14698569931) (lf 14698569931)) (lf 3359079)) (node (node (lf 10256777044239291965446) (lf 7822230229749414133804) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 102816351084699) (lf 6124994647185017716744) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630363545429098538) (lf 7969732114849716273178) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060728872)) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8191183105831576469512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3383707) (lf 7010528450110397169700) (lf 3383707) (lf 3383707)) (lf 105565196386356))) (node (node (node (lf 188423) (lf 1032294) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 1053947873035321408) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 828739302619283468) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178821) (lf 972874282441506864) (lf 3178821) (lf 3178821))) (node (node (lf 3288473613) (lf 94564845453352) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 1008923972731666518) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008926177527169180) (lf 8191237155624174780436) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3424627)) (node (node (lf 102814874558611) (lf 94566456295468) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 738665108095631368) (lf 106115691405495) (lf 106115691405495)) (node (lf 13503584176538181550126) (lf 90164651393056) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060532296)) (node (node (lf 94569074278532) (lf 1053941275965554740) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 909801896888844296) (lf 58829979623499) (lf 58829979623499)) (node (lf 3260687) (lf 8191210142822503530532) (lf 3260687) (lf 3260687)) (lf 117659958689846)))) (node (node (node (node (lf 548869) (lf 123158187999296) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 918834386253217846) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920055308) (lf 8191020978444014092300) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3211553) (lf 7231952430489609371686) (lf 3211553) (lf 3211553))) (node (node (lf 614411) (lf 7527091322972686172188) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 123152013983816) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 7010456383720266088468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211601) (lf 1071957873766563896) (lf 3211601) (lf 3211601))) (node (node (lf 12013707411) (lf 105561572507688) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8456552548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 7969741119849947774998) (lf 6510338081) (lf 6510338081)) (lf 12214919222)) (node (node (lf 2214846491) (lf 819754093060210740) (lf 2214846491) (lf 2214846491)) (node (lf 12953567408) (lf 8191093033839028895752) (lf 12953567408) (lf 12953567408)) (node (lf 8523800679) (lf 882806686598234144) (lf 8523800679) (lf 8523800679)) (lf 128653330300956))) (node (node (node (lf 1204363) (lf 123158993305676) (lf 1204363) (lf 1204363)) (node (lf 129204227498147) (lf 963872580610621498) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 7969687071156861091852) (lf 7449862223) (lf 7449862223)) (node (lf 3309867) (lf 972868784883286054) (lf 3309867) (lf 3309867))) (node (node (lf 7527046280383705464964) (lf 918820092736274460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 8634058123372137234508) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 999880487445200916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359067) (lf 111056043720774) (lf 3359067) (lf 3359067))) (node (node (lf 99516339626117) (lf 117654589980712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 666607513789169672) (lf 12416639157) (lf 12416639157)) (node (lf 1603336999258325028) (lf 82468741365782) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1138788)) (node (node (lf 53330676293661) (lf 981883680853655604) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 765686708812726280) (lf 55531042054213) (lf 55531042054213)) (node (lf 14093884494345342271550) (lf 999910174259494944) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 1032232))) (node (node (node (lf 9463472261) (lf 14362329174) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 8265105220901695832128) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 7231871351402665394188) (lf 14430150867) (lf 14430150867)) (node (lf 3522871) (lf 7010591507102250238000) (lf 3522871) (lf 3522871))) (node (node (lf 1433739) (lf 1008892086894460956) (lf 1433739) (lf 1433739)) (node (lf 1387139475112755220) (lf 1008922873220038740) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610245001371) (lf 7969741118750436147220) (lf 122610245001371) (lf 122610245001371)) (lf 3539303)) (node (node (lf 118209782210711) (lf 810742497772208172) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816283967642) (lf 7010438362724686807048) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407411962059) (lf 828746998529589274) (lf 131407411962059) (lf 131407411962059)) (lf 1053944576715079738)) (node (node (lf 12013887651) (lf 954862085505450036) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 7969849198544423469064) (lf 48933166964805) (lf 48933166964805)) (node (lf 3260681) (lf 6789194542823244169252) (lf 3260681) (lf 3260681)) (lf 117659824472116))) (node (node (node (lf 1237127) (lf 819740897712603164) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1008918473160097864) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 7453367388276404027404) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211591) (lf 7453340390867895566392) (lf 3211591) (lf 3211591))) (node (node (lf 5435957257) (lf 963869282075574312) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855654) (lf 1008926170010091610) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701911) (lf 972858889278717972) (lf 69825498701911) (lf 69825498701911)) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 954857685848326188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 855758700152094728) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407344681134) (lf 999889283538255904) (lf 131407344681134) (lf 131407344681134)) (lf 123154362826848)) (node (node (lf 1368103) (lf 1053941277307781172) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8191327221019652587528) (lf 129206509478091) (lf 129206509478091)) (node (lf 3195157) (lf 7969876235535350530084) (lf 3195157) (lf 3195157)) (lf 12214648886)))) (node (node (node (node (lf 286739) (lf 12885934144) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 954863185017077814) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931085) (lf 6789077436038792790028) (lf 13758931085) (lf 13758931085)) (node (lf 3309861) (lf 7969822193439333613606) (lf 3309861) (lf 3309861))) (node (node (lf 1663115) (lf 819740900933943324) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 8456536136) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804250415255) (lf 7969687075554907602964) (lf 135804250415255) (lf 135804250415255)) (node (lf 3342673) (lf 7969876249829001691198) (lf 3342673) (lf 3342673))) (node (node (lf 14161207443) (lf 123151745351720) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 5534653800828964536328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321433) (lf 828744799506333718) (lf 15101321433) (lf 15101321433)) (lf 12886007872)) (node (node (lf 2080595991) (lf 819754094939258932) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7010510420318724866056) (lf 4765294659) (lf 4765294659)) (node (lf 7986798647) (lf 972878680487821344) (lf 7986798647) (lf 7986798647)) (lf 12214255656))) (node (node (node (lf 1597587) (lf 13691240524) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 102263037919290) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783569098) (lf 828739301008474124) (lf 130856783569098) (lf 130856783569098)) (node (lf 3178801) (lf 999890383050244134) (lf 3178801) (lf 3178801))) (node (node (lf 253963) (lf 8043735265026314502172) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 8634085144969901506636) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 6493992585651732906004) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 972888576092667978) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 123152148201512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 6789068426640514777096) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 765696601867157530) (lf 61029808136231) (lf 61029808136231)) (lf 1138814)) (node (node (lf 10625756967207516225552) (lf 98964502806580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289283) (lf 792708305905909768) (lf 117111747289283) (lf 117111747289283)) (node (lf 3162371) (lf 7010510435711887654948) (lf 3162371) (lf 3162371)) (lf 116559775957036))) (node (node (node (lf 10000375941) (lf 14630764634) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 981890278594658368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 7231889365801174908940) (lf 14698602707) (lf 14698602707)) (node (lf 3359035) (lf 8191183127821809025072) (lf 3359035) (lf 3359035))) (node (node (lf 1695879) (lf 1053928081826037788) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 1053958868151615572) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794253) (lf 7010591491709087449108) (lf 1794253) (lf 1794253)) (lf 3506539)) (node (node (lf 963870386419851398) (lf 7896026213243641315372) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823350956091) (lf 675614716265152520) (lf 69823350956091) (lf 69823350956091)) (node (lf 130857656139978) (lf 882790194058133530) (lf 130857656139978) (lf 130857656139978)) (lf 954868679756480523)) (node (node (lf 55528357437477) (lf 981883681524891700) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 882780299124572168) (lf 48933166964745) (lf 48933166964745)) (node (lf 3195149) (lf 7969786163542802956324) (lf 3195149) (lf 3195149)) (lf 12080431156))) (node (node (node (lf 9740061023700435124228) (lf 6641602571436743295004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 116555078336584) (lf 11879702699) (lf 11879702699)) (node (lf 14564368533) (lf 972854491232124940) (lf 14564368533) (lf 14564368533)) (node (lf 3342663) (lf 882806686732550200) (lf 3342663) (lf 3342663))) (node (node (lf 9731940489) (lf 98962892029992) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 119853613351002) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008928926708973774) (lf 6789095455934860443670) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3416479)) (node (node (lf 1286173) (lf 8265123224305089069100) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 74772159660040) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 974899) (lf 828753594659684384) (lf 974899) (lf 974899)) (lf 98966515908636)) (node (node (lf 88859811084653856798556166) (lf 837769592960401462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 666609712812425228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3227927) (lf 972867685371658276) (lf 3227927) (lf 3227927)) (lf 112162668904506)))) (node (node (node (node (lf 1106053) (lf 14630469704) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218129416) (lf 1008906378800791606) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465223) (lf 6125012663782550487052) (lf 5436465223) (lf 5436465223)) (node (lf 3260711) (lf 7453340380972290916390) (lf 3260711) (lf 3260711))) (node (node (lf 81000833945388945089052676) (lf 864776895194464284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460909) (lf 954875278034370636) (lf 12953460909) (lf 12953460909)) (node (lf 999917878962176150) (lf 747678904554356756) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3473749) (lf 972881979022901310) (lf 3473749) (lf 3473749))) (node (node (lf 1220629) (lf 981896874993221672) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 6272523563778688778248) (lf 35737953558569) (lf 35737953558569)) (node (lf 7181475939) (lf 8191183113528157863958) (lf 7181475939) (lf 7181475939)) (lf 14228185172)) (node (node (lf 6375596055) (lf 7527136372163099492404) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 747672310303211528) (lf 14161584323) (lf 14161584323)) (node (lf 16577650871) (lf 972881979022753824) (lf 16577650871) (lf 16577650871)) (lf 13690830888))) (node (node (node (lf 872488965) (lf 14227898452) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 105561572573248) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 76971182915596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3375413) (lf 7010555475006696325162) (lf 3375413) (lf 3375413))) (node (node (lf 647215) (lf 8265105201110486532124) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 112158642585676) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 738671708118220820) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424613) (lf 1071978764487606352) (lf 3424613) (lf 3424613))) (node (node (lf 954862087519248516) (lf 128651317035048) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 7969660047360073564168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1925227) (lf 84667093221402) (lf 1925227) (lf 1925227)) (lf 4832165899)) (node (node (lf 2886000675) (lf 918833286875807796) (lf 2886000675) (lf 2886000675)) (node (lf 116561454579844) (lf 828737102924939272) (lf 116561454579844) (lf 116561454579844)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619)) (lf 11543560236))) (node (node (node (lf 13221666949) (lf 15033417824) (lf 13221666949) (lf 13221666949)) (node (lf 96768634421388) (lf 1008911876493148224) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 6789194529629104635916) (lf 1744981) (lf 1744981)) (node (lf 3277119) (lf 7969876242132420296752) (lf 3277119) (lf 3277119))) (node (node (lf 7600842271574581133446) (lf 837764092583575592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517749035156) (lf 981902374967394390) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843357) (lf 882786895523250196) (lf 1843357) (lf 1843357)) (lf 3342703)) (node (node (lf 50031738740763) (lf 8265006130714777223212) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 693629111553441800) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071985919098699946) (lf 792723697592205344) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 105561572507659)) (node (node (lf 99517413499043) (lf 1008905279423381556) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852041) (lf 74772159971336) (lf 48933703852041) (lf 48933703852041)) (node (lf 3326221) (lf 828752496758816804) (lf 3326221) (lf 3326221)) (lf 105565330604086))) (node (node (node (lf 79174032212100) (lf 774704906270769180) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 1008923970718318664) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 972854491232206860) (lf 1761367) (lf 1761367)) (node (lf 3195211) (lf 909828284765225016) (lf 3195211) (lf 3195211))) (node (node (lf 1204243) (lf 864791188308672552) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 119855223980122) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926440472734) (lf 6125057705276382412822) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 9060024331)) (node (node (lf 18143888187405) (lf 1008900881242652716) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 6272631650169745866760) (lf 1581121) (lf 1581121)) (node (lf 2023651) (lf 91264834125856) (lf 2023651) (lf 2023651)) (lf 10469572636)) (node (node (lf 95668720124038) (lf 864791192469504054) (lf 95668720124038) (lf 95668720124038)) (node (lf 1679437) (lf 6493920523659648335884) (lf 1679437) (lf 1679437)) (node (lf 3195163) (lf 8191327236412815376420) (lf 3195163) (lf 3195163)) (lf 12483067962))))) (node (node (node (node (node (lf 90117) (lf 116561118134336) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 1053942375476953142) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495239061920104516) (lf 7453151215494289850380) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3473693) (lf 792724798580326438) (lf 3473693) (lf 3473693))) (node (node (lf 106507) (lf 6863008536317934354460) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1008926169741606984) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907527) (lf 6125012668180596998164) (lf 65427317907527) (lf 65427317907527)) (node (lf 3490125) (lf 8191264197013148352568) (lf 3490125) (lf 3490125))) (node (node (lf 1812127763) (lf 102263037575208) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 1053965465221382240) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690018337) (lf 6494001593950499291158) (lf 53332690018337) (lf 53332690018337)) (lf 1138728)) (node (node (lf 10537312397) (lf 94566456541228) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 738665110377365512) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728691) (lf 96761721258016) (lf 1728691) (lf 1728691)) (lf 123155772080156))) (node (node (node (lf 1204359) (lf 1032264) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 1053942376819408950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 693631313126834188) (lf 7449731147) (lf 7449731147)) (node (lf 3162411) (lf 7969876236634862157862) (lf 3162411) (lf 3162411))) (node (node (lf 112711552868493) (lf 864776898818342940) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 963882477289128012) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 81368558338068) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424599) (lf 999906875724578884) (lf 3424599) (lf 3424599))) (node (node (lf 10182981059645553156100) (lf 1053958868151468072) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1405158271937331240) (lf 630578719991365640) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 128658095751330) (lf 8191210135125922136086) (lf 128658095751330) (lf 128658095751330)) (lf 15033491552)) (node (node (lf 12819095703) (lf 918833285130944564) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181763) (lf 6789167505832317108232) (lf 42336097181763) (lf 42336097181763)) (node (lf 8523735135) (lf 5369282592) (lf 8523735135) (lf 8523735135)) (lf 819240))) (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 954868680964603968) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 7231862344203410636812) (lf 6107603027) (lf 6107603027)) (node (lf 3359031) (lf 7969849217236121141290) (lf 3359031) (lf 3359031))) (node (node (lf 1433745) (lf 1008892085149630492) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869924) (lf 1008922871475208276) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698504347) (lf 7231871355800711905300) (lf 14698504347) (lf 14698504347)) (lf 3408231)) (node (node (lf 84023517546408279781031942) (lf 7896017206044386557996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 6272568599774962565128) (lf 104466155454634) (lf 104466155454634)) (node (lf 1630363545428901930) (lf 8191093043734633545754) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 864790093830291508)) (node (node (lf 11476983971) (lf 954862083760619572) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 7231979435594699227144) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3178761) (lf 7231889378995314442276) (lf 3178761) (lf 3178761)) (lf 12080185396))) (node (node (node (lf 319495) (lf 15704506474) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 105561572802624) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 8191183108030599725068) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227973) (lf 8191327243009885143088) (lf 3227973) (lf 3227973))) (node (node (lf 5435957261) (lf 94566456066088) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 117654590095446) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 81369229738004) (lf 1826911) (lf 1826911)) (lf 3473779)) (node (node (lf 102815008776339) (lf 8265060173910305767468) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405487) (lf 747672307484590088) (lf 106115691405487) (lf 106115691405487)) (node (lf 110621361574202983892762670) (lf 909817289648668704) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060728904)) (node (node (lf 98967120789636) (lf 98964503035956) (lf 98967120789636) (lf 98967120789636)) (node (lf 99739700883462732043010058) (lf 972852292208951304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3293455) (lf 882795691616272420) (lf 3293455) (lf 3293455)) (lf 119858981978166)))) (node (node (node (node (lf 155659) (lf 12885721152) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 918834387998048310) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980293) (lf 8781316788803793485836) (lf 13758980293) (lf 13758980293)) (node (lf 3244321) (lf 828753595599355942) (lf 3244321) (lf 3244321))) (node (node (lf 1155211) (lf 7896026204447548293148) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 123152148201544) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110882003) (lf 7231817312605183361044) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244369) (lf 8781650079365475319864) (lf 3244369) (lf 3244369))) (node (node (lf 14161191059) (lf 112155286896680) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 128651317035108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288977) (lf 792716002487304214) (lf 6510288977) (lf 6510288977)) (lf 12214951990)) (node (node (lf 2214846487) (lf 7822239241346715402292) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 6272640657369000624136) (lf 106115624272048) (lf 106115624272048)) (node (lf 8523800663) (lf 101159767834656) (lf 8523800663) (lf 8523800663)) (lf 10470015004))) (node (node (node (lf 1335435) (lf 13691027532) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 7822338323837052616762) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 738667307118886924) (lf 14966972619) (lf 14966972619)) (node (lf 3326251) (lf 999890383050162214) (lf 3326251) (lf 3326251))) (node (node (lf 7527046286980976582794) (lf 8633995046589074866204) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550840499) (lf 981896877409255500) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854937160) (lf 1071938082556870676) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3440987) (lf 999910174259494982) (lf 3440987) (lf 3440987))) (node (node (lf 117108525670533) (lf 1008926169741606952) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 6051198663690790535176) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 972859988790345750) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1106022)) (node (node (lf 10625612834976808796176) (lf 1008905279020531764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 8781415865796572561416) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040481) (lf 118753162035232) (lf 1040481) (lf 1040481)) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 123159932829786) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 8634040102376557953088) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 8191102043237306908684) (lf 14698586323) (lf 14698586323)) (node (lf 3178809) (lf 7231952435987167510576) (lf 3178809) (lf 3178809))) (node (node (lf 1695883) (lf 85768752889884) (lf 1695883) (lf 1695883)) (node (lf 101716973740197) (lf 116555078467668) (lf 101716973740197) (lf 101716973740197)) (node (lf 999919527894007962) (lf 6494019607249497178132) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359083)) (node (node (lf 819742003734659206) (lf 8633886968994110799916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 7231799291609604079624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407411962027) (lf 828746999200677914) (lf 131407411962027) (lf 131407411962027)) (lf 105557948629003)) (node (node (lf 15235113123) (lf 8265105214304626065460) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 8191210127429340741640) (lf 40136939708425) (lf 40136939708425)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449)) (lf 119858847760436))) (node (node (node (lf 1368199) (lf 918820090991149084) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 112157031759944) (lf 4228243495) (lf 4228243495)) (node (lf 14295916741) (lf 882782498147827724) (lf 14295916741) (lf 14295916741)) (node (lf 3227975) (lf 855785089639366712) (lf 3227975) (lf 3227975))) (node (node (lf 3288604689) (lf 981883680853491752) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407757334) (lf 1008926170144309338) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 69825364451415) (lf 8191327227616722354196) (lf 69825364451415) (lf 69825364451415)) (lf 3449251)) (node (node (lf 8043618172539944263818) (lf 8634031084182186917932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 882780298318970888) (lf 105015911309471) (lf 105015911309471)) (node (lf 1958065) (lf 1071946878649925664) (lf 1958065) (lf 1958065)) (lf 123153758814219)) (node (node (lf 30239724216359) (lf 7084387493895012302902) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 8781650052977196253192) (lf 129207314800843) (lf 129207314800843)) (node (lf 3227925) (lf 8191237164420267802660) (lf 3227925) (lf 3227925)) (lf 12214845494)))) (node (node (node (node (lf 548883) (lf 13690830920) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 963870382661222454) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713499443340) (lf 7231799293808627335180) (lf 112713499443340) (lf 112713499443340)) (node (lf 3162407) (lf 8191183122324250886182) (lf 3162407) (lf 3162407))) (node (node (lf 1155085) (lf 819740902544556060) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 8456552520) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 8191048004439824875540) (lf 122609976631447) (lf 122609976631447)) (node (lf 3375445) (lf 104458973921342) (lf 3375445) (lf 3375445))) (node (node (lf 12013756563) (lf 6711476264) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 5682227753418909384712) (lf 1515577) (lf 1515577)) (node (lf 15101313240) (lf 7453313350578433622038) (lf 15101313240) (lf 15101313240)) (lf 1105992)) (node (node (lf 4228112411) (lf 819754095073476660) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7231871349203642138632) (lf 5033730115) (lf 5033730115)) (node (lf 7986667575) (lf 999900278654697504) (lf 7986667575) (lf 7986667575)) (lf 12482723880))) (node (node (node (lf 1597603) (lf 117661971955796) (lf 1597603) (lf 1597603)) (node (lf 8633913991695816810634) (lf 963875879145504832) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412361) (lf 855760899175350284) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211569) (lf 8191327237512327004198) (lf 3211569) (lf 3211569))) (node (node (lf 385035) (lf 8265096193911231774748) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 1008918475173527628) (lf 12282388643) (lf 12282388643)) (node (lf 123159866687700) (lf 6789140490831622602772) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 999910174259544138) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519248530) (lf 1053965465221333032) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576115755) (lf 7231790284410349322248) (lf 34638576115755) (lf 34638576115755)) (node (lf 13208400242012121219142) (lf 828746997589868570) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 94567328481320)) (node (node (lf 1335331) (lf 7822338320538517733428) (lf 1335331) (lf 1335331)) (node (lf 116561924366530) (lf 7969786148149640167432) (lf 116561924366530) (lf 116561924366530)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075)) (lf 119858310889516))) (node (node (node (lf 11074117765) (lf 15033204832) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470564) (lf 8634058116775067467840) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134467) (lf 7453250294686092181516) (lf 14430134467) (lf 14430134467)) (node (lf 3391803) (lf 855780690921766960) (lf 3391803) (lf 3391803))) (node (node (lf 1433759) (lf 1053928083168247836) (lf 1433759) (lf 1433759)) (node (lf 101167217918116) (lf 116556689096788) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794205) (lf 7231952420594004721684) (lf 1794205) (lf 1794205)) (lf 3539307)) (node (node (lf 7896026205551422750854) (lf 8264961094718503436332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356211759) (lf 7969669054559328321544) (lf 35738356211759) (lf 35738356211759)) (node (lf 130857656139946) (lf 84667764621338) (lf 130857656139946) (lf 130857656139946)) (lf 981890277923356683)) (node (node (lf 55528894308389) (lf 981883681659109428) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 7969876220142187741192) (lf 48933703852101) (lf 48933703852101)) (node (lf 3244301) (lf 7010591500505180471332) (lf 3244301) (lf 3244301)) (lf 128654940913716))) (node (node (node (lf 9740205138888510980100) (lf 8264916049926136627228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 1053958868151468104) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 909804095912099852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457353) (lf 882806687403638840) (lf 3457353) (lf 3457353))) (node (node (lf 11879456909) (lf 1053941275965161512) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1053962166686482522) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265145767599913156766) (lf 747680004065984534) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3383707)) (node (node (lf 18143888236565) (lf 981879283612598316) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 972852292208558088) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 811091) (lf 882796790993436704) (lf 811091) (lf 811091)) (lf 100066027552796)) (node (node (lf 88859811120685952419553286) (lf 7822284278442500816950) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478226456714) (lf 6051198665889813790732) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3277079) (lf 999889283538534436) (lf 3277079) (lf 3277079)) (lf 116560715481146)))) (node (node (node (node (lf 1138821) (lf 15033172040) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8634085132875273601078) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (node (lf 3309863) (lf 855775194034716710) (lf 3309863) (lf 3309863))) (node (node (lf 81000834017446539126980612) (lf 7527136358968959959068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 8634031101774372962380) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068054) (lf 765693303332274196) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490133) (lf 999903577189777470) (lf 3490133) (lf 3490133))) (node (node (lf 46732801187861) (lf 112156897542184) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 6493884492663606050824) (lf 35737953542185) (lf 35737953542185)) (node (lf 7181492323) (lf 7231979443291280621590) (lf 7181492323) (lf 7181492323)) (lf 14227767307)) (node (node (lf 6375858207) (lf 8265006135112823734324) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 7969741112153366380552) (lf 15235326147) (lf 15235326147)) (node (lf 2023641) (lf 999903577189629984) (lf 2023641) (lf 2023641)) (lf 14227767336))) (node (node (node (lf 1409359877) (lf 14227914836) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 918839885556187200) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 972854491231813644) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3424565) (lf 792726997603581994) (lf 3424565) (lf 3424565))) (node (node (lf 81605370723245044590002182) (lf 963856090620674076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 1053954471447314508) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 7969732111551181389844) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457381)) (node (node (lf 1237015) (lf 6715425585324827770924) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 5682272789415183171592) (lf 105015911276715) (lf 105015911276715)) (node (lf 61030076604459) (lf 84667764310042) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352424)) (node (node (lf 11208532131) (lf 8633995059783214399540) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 7453313342881852227592) (lf 116561924366468) (lf 116561924366468)) (node (lf 3318163) (lf 8191102056431446442020) (lf 3318163) (lf 3318163)) (lf 11543756844))) (node (node (node (lf 13221798021) (lf 835684) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 8634085138372831739968) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 7010555458514021908492) (lf 48933972369429) (lf 48933972369429)) (node (lf 3309887) (lf 96762392526896) (lf 3309887) (lf 3309887))) (node (node (lf 1187857) (lf 864785690750451752) (lf 1187857) (lf 1187857)) (node (lf 101167217803412) (lf 1008923970986836054) (lf 101167217803412) (lf 101167217803412)) (node (lf 1745101) (lf 7453367392674450538516) (lf 1745101) (lf 1745101)) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 864785694911365164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705583) (lf 6789095448238279049224) (lf 69823216705583) (lf 69823216705583)) (node (lf 1957999) (lf 828752495148040224) (lf 1957999) (lf 1957999)) (lf 117656804573256)) (node (node (lf 99517413499013) (lf 8634085131775761973300) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095364) (lf 972852292208869384) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 3162383) (lf 7969822192339821985828) (lf 3162383) (lf 3162383)) (lf 12214403126))) (node (node (node (lf 79174032212100) (lf 8264952078723155656732) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 117654455763016) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1071933684510752780) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244363) (lf 101160439038008) (lf 3244363) (lf 3244363))) (node (node (lf 1543675923) (lf 918834384642424872) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1053962168028708954) (lf 105015642841255) (lf 105015642841255)) (node (lf 1004422578034032798) (lf 6493992586751244533782) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 10470088732)) (node (node (lf 1279039888305586188) (lf 8634085127377715462188) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356228145) (lf 6493992579054663139336) (lf 35738356228145) (lf 35738356228145)) (node (lf 2023635) (lf 972868784883023904) (lf 2023635) (lf 2023635)) (lf 112160655638556)) (node (node (lf 100066766635142) (lf 918834384642572342) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921925) (lf 6789068428839538032652) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244315) (lf 8781650068370359042084) (lf 3244315) (lf 3244315)) (lf 12483084346))))) (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 100064014434358) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104460) (lf 666609716033650700) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3490077) (lf 7969786164642314584102) (lf 3490077) (lf 3490077))) (node (node (lf 221195) (lf 7084369465202851627036) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1053962166686400584) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 6272586620770541846548) (lf 52232641372183) (lf 52232641372183)) (node (lf 3539277) (lf 972878680488017976) (lf 3539277) (lf 3539277))) (node (node (lf 10134659219) (lf 105557948629032) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 123153758863456) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338129) (lf 6789149499130388987926) (lf 6510338129) (lf 6510338129)) (lf 12080701492)) (node (node (lf 86321998758028) (lf 1053936879261270060) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 738665111048454152) (lf 106115624272048) (lf 106115624272048)) (node (lf 135255098540210) (lf 972874282441244704) (lf 135255098540210) (lf 135255098540210)) (lf 10469802012))) (node (node (node (lf 1335431) (lf 116561923440716) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 7822284280641524072506) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7453178237092054122508) (lf 6375989319) (lf 6375989319)) (node (lf 3195179) (lf 8191237165519779430438) (lf 3195179) (lf 3195179))) (node (node (lf 6346382602072256233604) (lf 85770363273244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 963882478899740748) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 81369229426708) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490135) (lf 972885277557784644) (lf 3490135) (lf 3490135))) (node (node (lf 99516339626131) (lf 116556688949288) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405158271937314856) (lf 5534689829625983565832) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 195719848542276) (lf 882787995034877974) (lf 195719848542276) (lf 195719848542276)) (lf 15033171979)) (node (node (lf 14966579351) (lf 954862082686779444) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7231889363602151653384) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604031) (lf 118753161953312) (lf 8523604031) (lf 8523604031)) (lf 835624))) (node (node (node (lf 4630618117) (lf 14362116182) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 8634031095177303195712) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107619411) (lf 7969732107153134878732) (lf 6107619411) (lf 6107619411)) (node (lf 3408183) (lf 93463857643562) (lf 3408183) (lf 3408183))) (node (node (lf 1695889) (lf 1008892085283848220) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869908) (lf 1008922871609426004) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245066955) (lf 747678906701889556) (lf 122610245066955) (lf 122610245066955)) (lf 3424615)) (node (node (lf 118208171532435) (lf 8043591158634331406380) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454618) (lf 6493929528659879837704) (lf 104466155454618) (lf 104466155454618)) (node (lf 1630361895557480490) (lf 6789149501329412243482) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864791188308672519)) (node (node (lf 12013854883) (lf 954862083894837300) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 855758700689211400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3211529) (lf 7969759141945038684196) (lf 3211529) (lf 3211529)) (lf 112162266251316))) (node (node (node (lf 581639) (lf 774704900767809564) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1053947873035337792) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 7969849200743446724620) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3342661) (lf 7231979461982978293816) (lf 3342661) (lf 3342661))) (node (node (lf 2214731785) (lf 819754091852234792) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 117656200708182) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 972858889278636052) (lf 53332690034775) (lf 53332690034775)) (lf 3506547)) (node (node (lf 120409073868947) (lf 918828890439909420) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 792708304429383688) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040943823) (lf 90165322481696) (lf 16040943823) (lf 16040943823)) (lf 963886877550231636)) (node (node (lf 810742502000967812) (lf 1053941275965571124) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 999873890375827464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3326223) (lf 7453367401470543560740) (lf 3326223) (lf 3326223)) (lf 123157516910646)))) (node (node (node (node (lf 286731) (lf 12885737536) (lf 286731) (lf 286731)) (node (lf 31339370061861) (lf 7896161326730020814902) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 5682272791614206427148) (lf 112713566560397) (lf 112713566560397)) (node (lf 3277089) (lf 7453313359374526644262) (lf 3277089) (lf 3277089))) (node (node (lf 1269899) (lf 8264961085922410414108) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 123153758814280) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 693635711173345300) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260753) (lf 882809985267433534) (lf 3260753) (lf 3260753))) (node (node (lf 10403111059) (lf 116553870278696) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 128651317035110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287299617) (lf 8191147084731138834454) (lf 53332287299617) (lf 53332287299617)) (lf 12483354682)) (node (node (lf 4228128799) (lf 7896026217641687826484) (lf 4228128799) (lf 4228128799)) (node (lf 12953518256) (lf 6494001586253917896712) (lf 12953518256) (lf 12953518256)) (node (lf 8523800631) (lf 909828284765110304) (lf 8523800631) (lf 8523800631)) (lf 11543085096))) (node (node (node (lf 1597579) (lf 13691043916) (lf 1597579) (lf 1597579)) (node (lf 129205167022243) (lf 954865384040333370) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 747674506507845644) (lf 16040714443) (lf 16040714443)) (node (lf 3440941) (lf 8191264187117543702566) (lf 3440941) (lf 3440941))) (node (node (lf 7527046286980775231620) (lf 918820094346887196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170915) (lf 1008918473428697164) (lf 12148170915) (lf 12148170915)) (node (lf 14564384981) (lf 6125057704176870785044) (lf 14564384981) (lf 14564384981)) (node (lf 3473755) (lf 118753162035270) (lf 3473755) (lf 3473755))) (node (node (lf 117110136283269) (lf 119853613269032) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 6124985639985762959368) (lf 12953526453) (lf 12953526453)) (node (lf 195719848296484) (lf 738675003700281370) (lf 195719848296484) (lf 195719848296484)) (lf 1106046)) (node (node (lf 10625756950164884652048) (lf 98962757976116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 6789194527430081380360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1040449) (lf 6494001601647080685604) (lf 1040449) (lf 1040449)) (lf 11543314476))) (node (node (node (lf 11074084997) (lf 14630551642) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 963875881829974080) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 6789167508031340363788) (lf 14295916739) (lf 14295916739)) (node (lf 3227961) (lf 828759093828583472) (lf 3227961) (lf 3227961))) (node (node (lf 1302663) (lf 1053928081826021404) (lf 1302663) (lf 1302663)) (node (lf 101716973740181) (lf 1053958868151599188) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843419) (lf 6789194534027151147028) (lf 1843419) (lf 1843419)) (lf 3441003)) (node (node (lf 963857191810515078) (lf 810742499382820908) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 675614715594063880) (lf 1564735) (lf 1564735)) (node (lf 131407411765419) (lf 8191183115727181119514) (lf 131407411765419) (lf 131407411765419)) (lf 918839882200645639)) (node (node (lf 1351717) (lf 963869283149594676) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 882780298453483528) (lf 48933703852103) (lf 48933703852103)) (node (lf 3326217) (lf 7231916400593078714404) (lf 3326217) (lf 3326217)) (lf 123157382692916))) (node (node (node (lf 1122313) (lf 1008892084880736284) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1053954470104891464) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 8781532961585907662860) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260743) (lf 7969849224932702535736) (lf 3260743) (lf 3260743))) (node (node (lf 5436088337) (lf 1008905279020367912) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 8634085152666482901082) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025162959) (lf 693636808134836246) (lf 123710025162959) (lf 123710025162959)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 954857687458938924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7084410014100092207262) (lf 74771488571400) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1949872) (lf 765703198936973344) (lf 1949872) (lf 1949872)) (lf 10469310492)) (node (node (lf 56628540153895) (lf 837769591081353270) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 5534689831825006821388) (lf 129207314768067) (lf 129207314768067)) (node (lf 3277077) (lf 8781532974780047196196) (lf 3277077) (lf 3277077)) (lf 105565599039546)))) (node (node (node (node (lf 548899) (lf 14227767368) (lf 548899) (lf 548899)) (node (lf 10920724719606218145828) (lf 963870384271835190) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 8191029985643268849676) (lf 1695823) (lf 1695823)) (node (lf 3211559) (lf 8781478932684030279718) (lf 3211559) (lf 3211559))) (node (node (lf 42334217805837) (lf 7084387479601361141788) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 128651317035080) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068439) (lf 8781343814799604269076) (lf 135804653068439) (lf 135804653068439)) (node (lf 3391829) (lf 972881979022819390) (lf 3391829) (lf 3391829))) (node (node (lf 14161240211) (lf 128649974579240) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 630578716770140168) (lf 35737953558581) (lf 35737953558581)) (node (lf 1859683) (lf 828744800177422358) (lf 1859683) (lf 1859683)) (lf 1138760)) (node (node (lf 6375596059) (lf 819754096684089396) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 747672309632122888) (lf 5033746499) (lf 5033746499)) (node (lf 2023639) (lf 104458302767136) (lf 2023639) (lf 2023639)) (lf 12885426216))) (node (node (node (lf 7158066364012550996100) (lf 119860995244116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 105559961960512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 882782497342226444) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244337) (lf 8781650069469870669862) (lf 3244337) (lf 3244337))) (node (node (lf 385031) (lf 954848891365916700) (lf 385031) (lf 385031)) (node (lf 12282388627) (lf 1053954470105088076) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7231862348601457147924) (lf 1794139) (lf 1794139)) (node (lf 3375461) (lf 1071967769371213898) (lf 3375461) (lf 3375461))) (node (node (lf 954862087049461892) (lf 123153758814248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 666607516339306504) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219110) (lf 855768595756744730) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100059182333963)) (node (node (lf 2617548835) (lf 8265060178308352278580) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 7010591485112017682440) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 3195139) (lf 747687702794911780) (lf 3195139) (lf 3195139)) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 15033221216) (lf 13221601413) (lf 13221601413)) (node (lf 96768634470540) (lf 981890280339488832) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134419) (lf 765688907835981836) (lf 14430134419) (lf 14430134419)) (node (lf 3162431) (lf 7969849220534656024624) (lf 3162431) (lf 3162431))) (node (node (lf 1695903) (lf 810742494416699432) (lf 1695903) (lf 1695903)) (node (lf 101167217918100) (lf 1053958869493825620) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843413) (lf 828743699994705940) (lf 1843413) (lf 1843413)) (lf 3285391)) (node (node (lf 1269787) (lf 819749696892747820) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 8191029983444245594120) (lf 69823350956087) (lf 69823350956087)) (node (lf 130857655943338) (lf 8781650062872800903194) (lf 130857655943338) (lf 130857655943338)) (lf 1008911876090232843)) (node (node (lf 55528894341157) (lf 981883683269722164) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 8191237149027105013768) (lf 44535120437257) (lf 44535120437257)) (node (lf 3260685) (lf 7231952429390097743908) (lf 3260685) (lf 3260685)) (lf 12080627764))) (node (node (node (lf 79791760605864921497911300) (lf 774704904525938716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 116556688949320) (lf 12819243183) (lf 12819243183)) (node (lf 14295802005) (lf 7969903243938975268876) (lf 14295802005) (lf 14295802005)) (node (lf 3490121) (lf 7969876246530466807864) (lf 3490121) (lf 3490121))) (node (node (lf 11879456905) (lf 98964502642728) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 119855223963738) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708973726) (lf 82468069965846) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473791)) (node (node (lf 18143888236557) (lf 8634058105779951190060) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 1071931485487104008) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 679987) (lf 91264163037216) (lf 679987) (lf 679987)) (lf 102265050841116)) (node (node (lf 88859811120685952352403462) (lf 8265006136212335362102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 6124985642184786214924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3293463) (lf 972867685371740196) (lf 3293463) (lf 3293463)) (lf 117660227125306)))) (node (node (node (node (lf 1204357) (lf 819272) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 1008906380545622070) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 6789095450437302304780) (lf 7449747535) (lf 7449747535)) (node (lf 3326247) (lf 7969849215037097885734) (lf 3326247) (lf 3326247))) (node (node (lf 81000834017453136398098442) (lf 8265006121918684200988) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460881) (lf 954875279644983372) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568621101206) (lf 828743699054985236) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3539285) (lf 8191327250706466537534) (lf 3539285) (lf 3539285))) (node (node (lf 10182836931262867980292) (lf 963886874261880872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511056563710617616424) (lf 7231754255613330292744) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6913024035) (lf 855766397270605846) (lf 6913024035) (lf 6913024035)) (lf 14228217940)) (node (node (lf 10671579287) (lf 864790091213045812) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8191102041038283653128) (lf 14161633475) (lf 14161633475)) (node (lf 2023609) (lf 107756837699616) (lf 2023609) (lf 2023609)) (lf 14362001448))) (node (node (node (lf 2483101701) (lf 128657088397396) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 7896161332227578953792) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 6125057699778824273932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3473717) (lf 7969786166841337839658) (lf 3473717) (lf 3473717))) (node (node (lf 1187979) (lf 8265123215508996046876) (lf 1187979) (lf 1187979)) (node (lf 31339638579237) (lf 963886875335639124) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558295504352788506) (lf 8191093040436098662420) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506533)) (node (node (lf 10256632915856606773254) (lf 7084360466799689891884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 675614713043927048) (lf 105015911276699) (lf 105015911276699)) (node (lf 58830516477995) (lf 972862187813208090) (lf 58830516477995) (lf 58830516477995)) (lf 117656804573224)) (node (node (lf 11476967587) (lf 918833288486420532) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 828737103596027912) (lf 56630687899719) (lf 56630687899719)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935)) (lf 100067638165556))) (node (node (node (lf 1105927) (lf 15704342628) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1008911878103760960) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 7969786150348663422988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 972874282441424944) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 981879282806915112) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1008923971121053782) (lf 1499191) (lf 1499191)) (node (lf 1745053) (lf 882786896194338836) (lf 1745053) (lf 1745053)) (lf 3359091)) (node (node (lf 85232590831888008332066826) (lf 963864884029227052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705567) (lf 693629114103578632) (lf 69823216705567) (lf 69823216705567)) (node (lf 69826438324327) (lf 855774093314916384) (lf 69826438324327) (lf 69826438324327)) (lf 117657073008712)) (node (node (lf 810742502000967812) (lf 1008905281033994292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101460469257547055112) (lf 999873890375745544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3211535) (lf 8191183121224739258404) (lf 3211535) (lf 3211535)) (lf 112162400469046))) (node (node (node (lf 9195012228) (lf 810733701544968220) (lf 9195012228) (lf 9195012228)) (node (lf 16040452267) (lf 117654589980744) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 5682272796012252938260) (lf 52232775720983) (lf 52232775720983)) (node (lf 3342667) (lf 972878680487936056) (lf 3342667) (lf 3342667))) (node (node (lf 1812111379) (lf 100062269456424) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 123152148234336) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 6789140491931134230550) (lf 1843297) (lf 1843297)) (lf 10469212171)) (node (node (lf 86322065875085) (lf 1008900882987483180) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356228129) (lf 6789140484234552836104) (lf 35738356228129) (lf 35738356228129)) (node (lf 2023603) (lf 1071947978161569824) (lf 2023603) (lf 2023603)) (lf 116558702215196)) (node (node (lf 100067236438150) (lf 963870381587365942) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535388921869) (lf 7010429357724455305228) (lf 44535388921869) (lf 44535388921869)) (node (lf 3277083) (lf 6789167522324991524902) (lf 3277083) (lf 3277083)) (lf 12483280954))))) (node (node (node (node (node (lf 286725) (lf 119859653066816) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 8265060179407863906358) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495237412451287052) (lf 7969660049559096819724) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3178785) (lf 7010591501604692099110) (lf 3178785) (lf 3178785))) (node (node (lf 352267) (lf 819740898920677404) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 119855223881800) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 6789095454835348815892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178833) (lf 999900278654894136) (lf 3178833) (lf 3178833))) (node (node (lf 10403094675) (lf 1008911876090232872) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1053965466563592288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332689952801) (lf 7453232285785140805654) (lf 53332689952801) (lf 53332689952801)) (lf 12080734260)) (node (node (lf 1302559) (lf 7084369478396991160372) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 7969732104954111623176) (lf 12953567416) (lf 12953567416)) (node (lf 2023543) (lf 855785088431357984) (lf 2023543) (lf 2023543)) (lf 10469818396))) (node (node (node (lf 1597575) (lf 119860458373196) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 864793389747929146) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 693631313797922828) (lf 7449731143) (lf 7449731143)) (node (lf 3244331) (lf 91264834388006) (lf 3244331) (lf 3244331))) (node (node (lf 7526974222789667537028) (lf 8265060165114212745244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 981896875798642764) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 972858889278324756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277145) (lf 999906875724660804) (lf 3277145) (lf 3277145))) (node (node (lf 117110136283283) (lf 981902372551442472) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 5682263782215928414216) (lf 106115288719541) (lf 106115288719541)) (node (lf 195719848542244) (lf 882787995705966614) (lf 195719848542244) (lf 195719848542244)) (lf 1106020)) (node (node (lf 14966841503) (lf 963869282075738164) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 765686708141637640) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438225983) (lf 972888576092618784) (lf 69826438225983) (lf 69826438225983)) (lf 15704342568))) (node (node (node (lf 4630683653) (lf 14362132566) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 954868682575216704) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839151123) (lf 6789149493632830849036) (lf 5839151123) (lf 5839151123)) (node (lf 3473719) (lf 1071950177185087530) (lf 3473719) (lf 3473719))) (node (node (lf 1302667) (lf 8634085118581622439964) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 8634085149367948017748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 747678907372978196) (lf 122610245066907) (lf 122610245066907)) (lf 3457383)) (node (node (lf 118209782145171) (lf 8264952087519248678956) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155389082) (lf 6789077433839769534472) (lf 104466155389082) (lf 104466155389082)) (node (lf 13355938164155175485482) (lf 8191120065332397817882) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 864791188308672523)) (node (node (lf 15235080355) (lf 8634031088580233429044) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 855758701360300040) (lf 44535120453701) (lf 44535120453701)) (node (lf 3227913) (lf 8191120070829955956772) (lf 3227913) (lf 3227913)) (lf 116560312827956))) (node (node (node (lf 1122439) (lf 810733698323644444) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 1053947874377547840) (lf 4228243499) (lf 4228243499)) (node (lf 14564368595) (lf 882782497476739084) (lf 14564368595) (lf 14564368595)) (node (lf 3162439) (lf 855785088968278072) (lf 3162439) (lf 3162439))) (node (node (lf 3288473609) (lf 864790088797028392) (lf 3288473609) (lf 3288473609)) (node (lf 93694038668630720082395158) (lf 117656200724566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 69825498701915) (lf 909808493958610964) (lf 69825498701915) (lf 69825498701915)) (lf 3539315)) (node (node (lf 6862900449933387776138) (lf 8265096202707324796972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 828737101985218568) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040943791) (lf 972867685371379744) (lf 16040943791) (lf 16040943791)) (lf 1008923973335646294)) (node (node (lf 98967590576260) (lf 98964503052340) (lf 98967590576260) (lf 98967590576260)) (node (lf 99740291233317385788735498) (lf 1071931485487497224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178773) (lf 882795692287361060) (lf 3178773) (lf 3178773)) (lf 12214632502)))) (node (node (node (node (lf 548875) (lf 128655746220096) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 8634031089679745056822) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980237) (lf 6124994649384040972300) (lf 13758980237) (lf 13758980237)) (node (lf 3326241) (lf 828753596270444582) (lf 3326241) (lf 3326241))) (node (node (lf 1400971) (lf 819740900799725596) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 128649974808648) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881943) (lf 693635711844433940) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293521) (lf 882809985938522174) (lf 3293521) (lf 3293521))) (node (node (lf 12013723795) (lf 117653516124200) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 5460866824533992112136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223393) (lf 7231952421693516349462) (lf 6510223393) (lf 6510223393)) (lf 12483387450)) (node (node (lf 6375612447) (lf 8264961099116549947444) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 6789149491433807593480) (lf 1597507) (lf 1597507)) (node (lf 7986798679) (lf 101160438923296) (lf 7986798679) (lf 7986798679)) (lf 12080021544))) (node (node (node (lf 1335443) (lf 128656551526476) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 981886980193992762) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 765688905285763084) (lf 16040845519) (lf 16040845519)) (node (lf 3522861) (lf 972868784883367974) (lf 3522861) (lf 3522861))) (node (node (lf 385041) (lf 7896161312436369653788) (lf 385041) (lf 385041)) (node (lf 12148170899) (lf 1008918473562914892) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 6272631656766815633428) (lf 15101272279) (lf 15101272279)) (node (lf 3490139) (lf 1071978764487606342) (lf 3490139) (lf 3490139))) (node (node (lf 810733704834072708) (lf 123152013983784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 6493920521460625080328) (lf 105565532897460) (lf 105565532897460)) (node (lf 61029808365639) (lf 747682203089240090) (lf 61029808365639) (lf 61029808365639)) (lf 1032203)) (node (node (lf 87046201075363972919820304) (lf 1053941275965325364) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 7010555456314998652936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794689) (lf 6789149506826970382372) (lf 794689) (lf 794689)) (lf 112161729380396))) (node (node (node (lf 13221568645) (lf 128657491050586) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 8265123235300205346880) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 7010528436916257636364) (lf 14295916691) (lf 14295916691)) (node (lf 3277113) (lf 7969822198936891752496) (lf 3277113) (lf 3277113))) (node (node (lf 1433735) (lf 85770363502620) (lf 1433735) (lf 1433735)) (node (lf 99517816152213) (lf 116556689080404) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794261) (lf 7969786154746709934100) (lf 1794261) (lf 1794261)) (lf 3457387)) (node (node (lf 963870385950048390) (lf 819749695013699628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244535) (lf 7453160220494521352200) (lf 35738356244535) (lf 35738356244535)) (node (lf 129207851638955) (lf 7969849208440028119066) (lf 129207851638955) (lf 129207851638955)) (lf 918839882200645643)) (node (node (lf 29140078370853) (lf 8265123228703135580212) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 7453367386077380771848) (lf 44535120453641) (lf 44535120453641)) (node (lf 3178765) (lf 792723699068698660) (lf 3178765) (lf 3178765)) (lf 12080414772))) (node (node (node (lf 40134925950981) (lf 85768618180636) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449600047) (lf 112158642372680) (lf 7449600047) (lf 7449600047)) (node (lf 14564368581) (lf 76971183226892) (lf 14564368581) (lf 14564368581)) (node (lf 3293511) (lf 8191210153817619808312) (lf 3293511) (lf 3293511))) (node (node (lf 5436219409) (lf 98962757812264) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1008926171754922074) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025162911) (lf 6125012669280108625942) (lf 123710025162911) (lf 123710025162911)) (lf 3219847)) (node (node (lf 8043618172539877081226) (lf 963864886713696300) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327662) (lf 909801896485847048) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 974931) (lf 792724797103849504) (lf 974931) (lf 974931)) (lf 94568469331996)) (node (node (lf 88858040197222780681601030) (lf 7822257256844736544822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 5682263784414951669772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3162391) (lf 90165322760228) (lf 3162391) (lf 3162391)) (lf 12482838586)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 8265123229802647207990) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436465227) (lf 6051225687487578062860) (lf 5436465227) (lf 5436465227)) (node (lf 3227943) (lf 7231979452087373643814) (lf 3227943) (lf 3227943))) (node (node (lf 80999653353768227677749252) (lf 837755301054070812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 8265096220299510841420) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621101266) (lf 738671705165398036) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3424597) (lf 999903577189695550) (lf 3424597) (lf 3424597))) (node (node (lf 7748434236364146507923) (lf 954875276826345512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 6051162634893771505672) (lf 31339772813353) (lf 31339772813353)) (node (lf 6913040483) (lf 7969822184643240591382) (lf 6913040483) (lf 6913040483)) (lf 13691314252)) (node (node (lf 4228112407) (lf 7084387492795500675124) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 7453232278088559411208) (lf 13624713411) (lf 13624713411)) (node (lf 2023607) (lf 104458973855776) (lf 2023607) (lf 2023607)) (lf 589864))) (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1053947873035092032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553310987325458780586000) (lf 76970511826956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3309873) (lf 6789194546121779052586) (lf 3309873) (lf 3309873))) (node (node (lf 647199) (lf 8043744272225569259548) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 112158642569292) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 738671707447132180) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391845) (lf 8191327257303536304202) (lf 3391845) (lf 3391845))) (node (node (lf 7822230220957683957892) (lf 8456536104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 666607517010395144) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400238163494748198) (lf 882790193923620890) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9060286504)) (node (node (lf 2885984291) (lf 918833286741590068) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 7231952413996934955016) (lf 112163408068740) (lf 112163408068740)) (node (lf 3227907) (lf 747687703466000420) (lf 3227907) (lf 3227907)) (lf 11543543852))) (node (node (node (lf 11074183301) (lf 128657893703776) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 1008911876358930496) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 7969759128750899150860) (lf 14698569875) (lf 14698569875)) (node (lf 3244351) (lf 882802288686039088) (lf 3244351) (lf 3244351))) (node (node (lf 1695919) (lf 819749693805658152) (lf 1695919) (lf 1695919)) (node (lf 828761849185206420) (lf 981902373222563926) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1843405) (lf 828743700665794580) (lf 1843405) (lf 1843405)) (lf 3309935)) (node (node (lf 50031738724379) (lf 819749698637578284) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 8781325793804024987656) (lf 34638576148527) (lf 34638576148527)) (node (lf 129207784521898) (lf 747687700647411744) (lf 129207784521898) (lf 129207784521898)) (lf 105559827677195)) (node (node (lf 88253503491431971867082756) (lf 1008905279289163828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 8781532959386884407304) (lf 48933166948361) (lf 48933166948361)) (node (lf 3293453) (lf 828752496087728164) (lf 3293453) (lf 3293453)) (lf 102266795671606))) (node (node (node (lf 9740205152083120300038) (lf 8633850931400998748188) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040468655) (lf 981902372551442504) (lf 16040468655) (lf 16040468655)) (node (lf 972894631594852500) (lf 8781559983183671934988) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162443) (lf 8191237175415384080440) (lf 3162443) (lf 3162443))) (node (node (lf 96766755176584) (lf 837769590141796392) (lf 96766755176584) (lf 96766755176584)) (node (lf 101717107859607) (lf 1053962166686498906) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708908190) (lf 999881586956828694) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1105931)) (node (node (lf 15944730714125) (lf 981879285223211052) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 6125057697579801018376) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1666396739890462770) (lf 909818389160312864) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105563585773596)) (node (node (lf 819750800901554310) (lf 864791190724673590) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 6272559594774731063308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3162395) (lf 999889283538616356) (lf 3162395) (lf 3162395)) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 835656) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 100064014663734) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7010456379322219577356) (lf 5302214727) (lf 5302214727)) (node (lf 3408169) (lf 882796791127900198) (lf 3408169) (lf 3408169))) (node (node (lf 95117487743109) (lf 864776897073512476) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 8043744298613848326220) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 855765297221861396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3359063) (lf 107757508804676) (lf 3359063) (lf 3359063))) (node (node (lf 10182981046450943836164) (lf 1008922871206674472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331252) (lf 630578719320277000) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15772442819) (lf 7453340372176197894166) (lf 15772442819) (lf 15772442819)) (lf 14362402902)) (node (node (lf 12819095707) (lf 864790091347263540) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8781397851398063046664) (lf 15235375299) (lf 15235375299)) (node (lf 1777849) (lf 107757508788256) (lf 1777849) (lf 1777849)) (lf 14630469672))) (node (node (node (lf 4630585349) (lf 14228111444) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8043735284817523802176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 6789140486433576091660) (lf 1728595) (lf 1728595)) (node (lf 3506485) (lf 828755795293700138) (lf 3506485) (lf 3506485))) (node (node (lf 1187975) (lf 981870487385358364) (lf 1187975) (lf 1187975)) (node (lf 31339638579221) (lf 963886876946251860) (lf 31339638579221) (lf 31339638579221)) (node (lf 14967070923) (lf 6494001592850987663380) (lf 14967070923) (lf 14967070923)) (lf 3539301)) (node (node (lf 10256777031044682629126) (lf 810742495758942252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 6051207670890045292552) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630363545429098570) (lf 6125057707475405668378) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 123154362794024)) (node (node (lf 12013838499) (lf 7896161325630509187124) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 7969822176946659196936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3547567) (lf 6789167521225479897124) (lf 3547567) (lf 3547567)) (lf 102266661453876))) (node (node (node (lf 73735) (lf 1032292) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 105559962189888) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 7231952416195958210572) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3547567) (lf 999895880608301104) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 1008900880973791272) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 8634085150467459645526) (lf 34638441930791) (lf 34638441930791)) (node (lf 1679517) (lf 7969876226739257507860) (lf 1679517) (lf 1679517)) (lf 3391859)) (node (node (lf 85232590957989897410068490) (lf 1053936877918814252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 693629114774667272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13503516619794991923246) (lf 882795691481792544) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154362794056)) (node (node (lf 98967590576290) (lf 98962892423220) (lf 98967590576290) (lf 98967590576290)) (node (lf 1663051) (lf 1071931485487415304) (lf 1663051) (lf 1663051)) (node (lf 3244303) (lf 7969849213937586257956) (lf 3244303) (lf 3244303)) (lf 116560447045686))) (node (node (node (lf 9664798854) (lf 8633886960198017777692) (lf 9664798854) (lf 9664798854)) (node (lf 12819226791) (lf 1053959967663112264) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 6051207677487115059220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440973) (lf 999900278654812216) (lf 3440973) (lf 3440973))) (node (node (lf 3422724115) (lf 100064014286888) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1053965465221365856) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 7010501420816051503126) (lf 53332690018385) (lf 53332690018385)) (lf 10470121500)) (node (node (lf 10537361557) (lf 1053936877919043628) (lf 10537361557) (lf 10537361557)) (node (lf 35738356162593) (lf 7010501413119470108680) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859795) (lf 93463186325536) (lf 1859795) (lf 1859795)) (lf 117658213859356)) (node (node (lf 819750800901554310) (lf 1008906378532159542) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293467) (lf 8191120071929467584550) (lf 3293467) (lf 3293467)) (lf 12885491776))))))
set_option maxRecDepth 524288 in
private def p25282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x532227c08d089d05a6046816882cf02340b3416d811a05b275fc06b1d7d3e667cc80709e5301a47944feb810a03f40b9815a8c6b147c01a45c78b8e1ba431a82909e73039c79c4fe984c203ac1bf828a88771a1c21d428f84c20a3a7f3c5f10cad196e358865a9a270b8c30d4d079a26341c1708e0c9a270b9416f8d128cfb197433e45f78dda17da7f2c2e3040e23e209ec0fb02793f8e14081f980d607e27f0c1bb03c1189631282229fbf09f42b445e18b56228a05dc5e101753cae02480671e553f76026807a912b121454f4079804a007c03c45bd8b7a026a441c88306aa2252040c04f010117b636a85ec9fb70dfc0d54fd9810e3da27ebc6670b8516ee02f80890b763ef27eac47909f51b7e36f86c29fa71a1c282843c9f133e240d84fb7872a3eda7a5cf4b01753c461328f109fa319a433cc6ef0cf10fce04883f29e9b0a6c06c466b80be3f422efc0bb1e9a04fa2edc0bb0bb6177c37686e90b8619ac7e8c07300120efa1fbc09107ed3f3e035827301b13f361ea84369f973db40d84fc7832602147e3489986fe22627e4c2e50c353f1e08182e51ed13f161fc84389f8700e404d45618d621b5c2b04fc19ed6189a7dec41700be0e547de4fbf80be3ef61e783c09f773eec05d4f179e2e02ea7ddc5df1ed601d22f2c5e501753ee602f813e9f6f14ec1f3449d8a0e12727dacf6b0d1516e602f85b89f67176c05d4fb184720a32378c1e703e11b7e37886df0aed23de1a888f69f5f13f421e4fad80be081401e80709f570a641c44fa99ed618d2785cf0b00ed3e9e072820904be186a7d2c5af03593d5e1bf82909e4f141c21e461b80be3d5c358861b03de00440038f269eaf017c2e585f51ead3d2e7a581f28cb31b5432c4f2f81763cbc0d84fa384720a7a799c01701763ccc2da46298d6218a27cdc5071f353e8603481a5091e0532331c6e90cc53e7e0de82549f3b041478946718cba19c22dec5bd017517762ee80ba9e6b0cd405d8f3502b53e6e20d849d817610f424e85da8bd300ec02f80e502e601cc2f4811c9f333db40d54f97820a3c160348f049f2b017c06e809700e63e4e7b585d2843f0cd410f4f9189ca2c02783c06b1e0d3e3e13a83729f1b021c10f4f8b833e0c42329c6f10ca53e262f8860a9ef3019c7bc4f878d2219742ec4f858c521ac42eb4f61811603cc1278f609f071f4c41e811b0f1107de13981f68c4318f436d86209f0303040668f529e0f09cc7834f7f8b56276a7bec5af160d178e2f180ba8d2b1bc434a4f7b854a0b127bcc0f51ea53dde15282c28bd317a437785c49eeb10bc27b4f1380d2068c78946e1854a1b827b9c2210c4b02ec79986248c471bb43114f71809a01f27b7c1b90a6207d230bc6e90c2d3db63058f6b8dd2171a79cc06304123ce27b4c06101763d340a146e185861b8419b46518de619427b3c0d506ed174637785d09ecb3c341464f638a4e3c662bb8f190d693d8602980a49eb71bbc3124f4b9e96185a7a2c0631eb5184e0c48175017602642dec5db0dda173a2ddc671017616f42f245b38c26186c2d985bb0b8619bc7a24f5f8bbe02ea2dcc0bb0bb6177c2d985b90b8619ac7a2cf4500e93d76374866a9eb706e40f84f4980c23d227acc1031e913d5e038800502793d5604b828b0ba21bbc3194f53809601e27a8c06102793d3e7a680ba9e933d2405d45f18dd217c27a6c5f11e971ba42ef4f498bc23b4c09e4f478176178c14786378b7618da7a2c00907813d0e2ae89488bdf1bb42f74f4180c200f40728f3f80e23c2e05d8f0b0b8517f636a85fc85830b043c74f239e46184a79ec19102793cee13f830c9e7300ec0384f378dda184a2fcc6ef0bf1199e37686669e6b17e4799c6ef0bb93cc630381ac9e2f3c5c2f14f2f9e16181a0b5c08d02d53cb6060829e9e5703c403c4f29820a052a2f9c5f30daa1862793c13d00e23c962f78f238dda170a790c1ab023a3c7e3048f1d8dde17a278dc0bb0bb616cc325831e9e331bcc36e4ecd81223b3278bc1ef1e2b16ec30d4f1385ea052a0f3c61b017616ec2f141df83be007c0f3416f811a05ba788c1b903dd05be086816e9e1f0a2c786c0bb0c623c2e37685da9e1301ac13f8f07837607da782c1a302951926035827f037607e21b8c08d02dd0dbe1b880d306dd16fe2df86488dc31b843284f03895a1682780c1c5038e1612243c58f077a121a77fc2a905a93bf606b84f89df7165c19585a09df33b3c01a46438de6190a370c6f30c711aa637085768d2f1bac34b45c18b821aa425c4ef7870615b277ac6931de71bcc3544ef18aee1aac37586e08d3f1bcc34f4eef868a0d1c15b82308c771bac31d4eed853a0a5406c4eeb805e00c42914ee984f608ba773c27904613b962528ee38882117a770c1bf037a0d2276fc3450692023c0de827b046101f6033807c9dbb0b3c084812e9db704bc01781e29db3184c37686309daf030406284f68cab1bb432a4ed58cda3b4e36a85f29da30aac16940d18196034401a4ecf837e07042c24ecd88560fda765c59509e13b2621780d89d8f105c21d4ec5820a04c203dc06701ea01ea761c06700f513d6333849d8dda1a1a24cc49d0af61262278c4f501aa13c2760c1c3045d1ade37886b6889f04540b4444d889a113c01a4ebf838609e40ff4ebd89ca3aee22284b887b7129c21a83bd07b5) (q (ReplayFast.packedGroup 6 0x75e10281b503ad369e6d48eb70a0e369a6d4c4ff0a1a36a2858c0f3049602a2857c19f067e059a856c271049242ae0de822ea15301a424c452b8a3214aa82bc05b200139661fe83fb17fd31ee2d687d898ef39641df42eb88320f3c82b83c285cf0b9c2b882ea98e731dc63d842318e5429e01c83fd0131429625b83e29f0b08f47c24c77882e31da7c2c0971f0a3e32851c5fd0baa02627e3c0471f8d428607d810317dd427e089837096af2d5c29d8b4e8bbf01842ef4fc19f823e3284ec23d213706e47c6509980b600d284bc297014609520dbc25d036e08ec1105095833a04340a94f4f83163d3c0a05093833e0cfc13d836ca1230cfc774508f8b2e0ca42d0508d86c20ac41a1508b84ea0dda844c1ed0632381a684ce1105c23422843c5170a4d421622084a308c1420e36086b49ec7145c7b14139820e059a099c139003a04ca840c27b06e90eee35986cc87670ecc01083baa0ff01542068397076941f632082c2a0f71ab483cc681080d41de1558348a0eb1a5435b85250ae6117a839c2ab05b141c62cc830aa0df112423b506d84560d22835c085011212f4834c4430d561a5c230506784f60dca7a6c2931e99419611585529cd308ac1a14e19853215b268fc1bd0461341e68f8d071cd23862831c5190a8912f622184bc8c0710143408602a0c3018c3378f5d1e2a3d7c00681f08dbf1b7c29a505f80aa029a82ec2d100ae078a82dc5d10cd141661e090579fae01d282ac179012d414e130837f06bd4146130837f0bc6196c1af504f807e0f2c1e08e599fae01ca72bce591cba0f5c72b4e5987960f4472c504d899a135c0b4801d014d412e02480a69a3f341c68f4e6985ca0b8c7345049833a04340b35003812e400c0d6504782260aac0b3504581ea0202821c19d02953e661bf818d1f3141060cb82e51ea140fe0ef81e1055a0b5281ec0e3008a100404d4f17809a3b0a755c08500c609ac0c98f168c6b148431a4ea99d56106c2128ea89d573acc20c8eaaa077148c2c2503989be02a281bc671077d3cd604382671e6918960438267066a1892791c1b51f5a3c8c0f7503585520b4a819c2f506e940c616e902f86620dda63bc41d18ed40b620d8676a05700a40a5502980d2068c06c5027805e04ba812c03907aa10040398f939f260262811c3d900e640862e686910879407e0d2814aa03b100421c501b803a3b0a80cc1a304ea0e0c17a836ca02f404c1b9501584d23d7a809c37505620d22808c36501b13b260d38ec8a01f04c409c810905a540362868436a0170e441df50098aca0362803c4790299401608281528cbb19742af50038ba21822800c39b07713ffe18282fd0b093b261418ec89ffb3db40d646198c323c427fdc03900e13fe620080989fef00cc0f14ff58a1a06b27f9c2cb03c53fc63568ebc9fdf00cc1db4fed8cee17942e1867100ea00241df4fcd890a050a798c6771e613f1e22e811e9f8711e42794fbf871a0db27dccf6b00e910ee33b843a9f6f0e441e046198c32193c18e4fb38d0e10da7d3c28306e91a9635286e29f2b040c0c485d30b9e17542f885f70c1a3d440ad81ab05ba0cc41bc836c9ea7025c7a985d287370e6c1cc85849e7b01c47928f3c9edf190c31c4f5780963b0a7a5c25f04023d2a7aac4dd02693d2e070804304823d2a187c14d0b320c22183c3070afa0c3a7a9cf6b00e13d2e0418f548b7b020c2de46f180c61bc27a0c0631e95184e06f86128b77107c2dd45b380ca16ca793c18b1e81087e043821e9db703a47e646f388363c9a377c2611ead1bb60448fb68dd709ac7e346e980ca3dba2f4c0fd0bd11b9e0418f948dcb015c76d413d831604f236dc18b1f711b660c58fa68daf10647df46d581063f0a03ac05f00e901c602f807080e7017c039407780be01da0adc08502b507be03181ee8137020c04d4221810e08820aec08502b9057e042815e878301941e040978106025a1f2c08907c90efe03283be878b01941e243c380ca0f0a0fac06303e907c603181f083e7018c0f9414380c2050a09fc061027d0506030814087c702241f140998106026204ec0830139088e043822287cf02241f346c580d23d4a354c6eb0d511ae637586c48d471bac35146b38dd61ae200bc6e9002d1936374864c8bd71ba42f546778dda3eca2d8c6ed0b61197e37686768c83197c320462f8cbe18ba357c6b30d5d1a9635986a48d371acc34d46838d661a0a33ac6b30ce9181635986048d9f1b6c36746c78db61b1a340c6db0d0119ce36d86728d771b6c35d45b78de616da365c6f30d951b0637986c08cbb197436c46918cba1a42332c65d0cc91ac635886d68c231ac430846a78daa1a9a327c6d50c9d183636a860c8b6b1bbc2da45778dce15da371c6e50aed1b7637185768b6f1b742bb40178b6e005a2dac5b5002d16c62d880169f33039402f8f989e23018c7884f3d8206018479e4feb83123faa0fbc06b03ed3c0e2ca8f029dcf023c7734ee9811e3ba276ec0571db90fbe04883ee815b022c05640a9811602a21f8c09107e10fd604883f483ff01ac0ff41fb80d607ea0fec06b03f908de0478236845f023c1174231811e08c2119c08f04653b060478ec0846b023c11a414b80d2052a0a8c06902a1054e034815280ff019c03f40a78116029a052c08b014902ae04580aa829f01a40a7414d80d2) (ReplayFast.packedGroup 6 0x39ec6718d2b22891b6617286d89a57008c00c82d108e204d2674c24101352cd6592875f0e7a167c7384b25879e0f2c3af873d0b3e39ca3b3c46f07691d962cf873c8ebf1cf43adc46f1a711cf659284e3215200948ac8b3519d21cf46d4875f0eb63ab46d2850722a51d6e034875b07ae0f6474f8d2908ea11f43b2473d89c633a485480670e7a1d6c1e883cd08f60f243b2847517a11cf627190a900d601a40128767079e38bc695905d090a37d4102873c99d3008c00c84d909aa04c2672c0e70412097c33b85df0b8600140384b35966a33a467283d919c533a61e883cf19d12cd6033914f166945668ac915f07a245861e78e84a2bf39f47fec3d91cf51d9e27190a900d2019c5b98be316a6141c24287669b53138c854806900ce2db45ed8da9169a11f43b34b25964a445c7fe916122c60f3c1e583d122be3a928b3c1b90de14596862852ca2c72c9488b8ffd22c200943af916307b239ec82e9145a28a37ba8b1cead07aa457c7504f4584ca3d12791c2051e4545867fe9117164a019c8b08bdb17b20f4c8af8bcca2c3019c8b08be3078e457c5e9516180ce0f341e48bd122bf009c00c847522bb135c1da515980ce2ee45df83cd1779452610091029ffb3ff45928067004e00648ac915d17ca0f1c8a48bd4a2bb144488b515b97c20ffc591515980ce3ff48aac59f17713ff688b8b25222a455425883cb07aa0e8403580690046006489e8e271a5204d40988da305a205c4072818b1ffa37ba8aacb25222e14448aa51579b3a0f3c6cf5155804e00648aa83cf22923a9a8aac02700323a8c8a4c47322913ff67fe8faca29345241da5153a0ba454c8aa475f80d638a43af8e26a2ab37c41ec8dee964b2c940338b3519c60f64672859f19a9454e102873e964b2c941e883cf22a3335c2cf8ce8964b019c5929117095e453a592c06700d22c9459891510b3e2ce28a8c47f0e3d453e59c83cd166d45363368f5d1da63d7c005813ea29715fc2bc849aa293008c00c84df0261451e26484f6a28b08143804613810a184a8a1c26b1f9145066fa82051c5d44fe0c58d2ea27b39ec89dc3cb1ce544e670482091c9534e601380190771308e6118d3902ee30da611c17902e6308a89bc39507c542d60c890b4a26b137c0b44b2983a63dda593d13516522c3c0ba8b26a26b44d458a817716b144d60bc8173162544ce0ea852ca263449c5dc46a18d6e1a82897c517220d44b618c8700a0b300540039058a257145c292512985320e32893c3cf07aa39c2892c3cf07aa3362884cb35078e2cca827c59706524422701c47f19f11a9e1c8904e8957172435384aa9b6b36d41078e028ebf01ac03383cd07b22e523adc75f094612a43ad475f8ebe12943b35123875236ca890c2c5218a149288fc201040a2eca83ed07d210d447615181d30a2e421c2c88f18a2371c8c38984a70e3d444e38091130e11050e0fa85f3028544660e98deaa22f1c8c88ac5ab0e59444e0f6872aa223092414f510f8d3a3dea886c72b0e260ef438f510b841208146e4510980d601a4154830ca20f163c3528486a20b130c1f7466b8b9219b41e7866aa0a70634829510384be1bc2880c5b303e143fe11b82b1068943f61c883c9077d43ee13681f0a1f304d426e812e9f7310dc7dc868aa1ef013c03e444d8042009c0168033089a11da87ac0c5018615a2879c40d1f0b0e5c1f744c7898e0dc22ffcf0103fd056e19a823d0bfe056c00280111f0917fe2ff85fd0c52175410f8007012d40e681c80a4a1e312dc0af4f8584ba3e12877c453073e1612876c109003e0ab4097465d84ca07d2315c2210cba18aa875c6cb0c7132de3e78785023620e263fccb7197611fc63f50e980d2053401480d8a1cf01ac0fc802b01b1439622490e38b321612870c04b00f9437e1d485718a3214922b7c56f0ae233b286ec3a70a4941d61d49074a1b7145c292840321b31a0c35e50d789ce12e286ac0550159434e28c852720fb41f435f4db185c236c2868c091011e15e42ab50cf83a214b2625c1ed0dbd30566318c1505c6312a866c02b03fd432e21a83a51d4d43262578c88990f1cc406480c706ee0e1a371c6e30d36117a619c69b0dc530be64e8c8702ea2fea606cc2f18660cd460650c78a4e431635d863c9b97022c047829904a9326e15182c4990b325c0ba8bf298fb0a142b64c0d811602346068c3298b708fc11d8c5a9883310411e8dca985f023c6428c2f02ea05dc64d4c2f990a022c0478bf702e630ba398c731065a31f2860c3e109713d5625684490b2a126a398c7310e1534d637f870702361c72398c6ff0e1e00a400d832d025e032406383770e620d646194ced88c20b1434ec6410d3931f60458029003602347aa8184981b34d41728c7d19da05e4606502b818e40aa69ac08b011a34bc6418179183134c60e89086990b022c047808d183634c40bc8c84993f14642934c338116023460fcc1f2182327c0bb8c328ca7194c3224c1f983e34d2861c1b90b61353e6a78d9902ea3192644c5950b41309e0bc8173184d307e6448179183d43060b9817517f930ee0bb8c3aa17f09e4792c1c303f124867928f50922f09cc85c490d9242245c1d3890ca17b07240e58584a177021c12e85e2a17306ec0fc50b78a620f0a85ac1030bbd42ce1f884d107ed3ade04484210ced36a6281850d17c9))) (q (q (ReplayFast.packedGroup 6 0x1e2a85bc39d0062165424f90ef0562052a854c44321ad427601a82b908aa1612819c5950b42126424b8583089e40cc1a243bb8a320eec86f48ef91de426e28c83bb0a493df608d877691df23bc4e889e313be2644772c4430a36312e2c4855d18952b2614c8abf07ee00842078259044e078a55fc42d0ad9295e4e485ab1381293652685ad0b5e2c02526ca630b56295a1ddc3bb0a89292682a8546948329042d685af1591290652085ab148d28f651e85ad157d291656a85ad1489151e28d855d0a8d268652685ab1491266e4d089dd0b5a266a533c3a91dc9296e52d85ad1ef9296e5338a5aa0bb0c5464d4a678b56299a82ac6a90d993d3e0308f4ea09b046c3c149a18b5e16ac4d0504b838609e411b5043820e04da81cc4a90946205a801c27d0ad93ee60748fb882b709840ad4f3581be400a689c1931e6918960c9862498e303a4638466b81d219aa62dc20b1a25310662d8c40a04b0e9c86d4ff981de0a427f4c0e503590bae07482ea8b7703a42dd4ce9808633a27e4c20b22153f060ca90f083af00f40eb4fb1884e42da7d6c0e31ff13e9e02090549f1b038c812421f84ce087a379c0ed0de51bbe07586ee8ddb107c37646e984d21ba2373c0390dcd0bbe0e282ee97cb016c5f24b47882e2d1a3b3c1a10ecd3d4e0d086228ecb01043b24f33834e3e9a773c10d20853b061558342898f06842634e8b84f23b0272dce410152394e00f80211c8f08c406b83f09c8b14c46954e4181860314118803307e11a1612284070c5e1a1271dc1d5048936d60dd81fe9b531acc2934da384e607f26cec1d11b2b085c8438d838d6e187a6bfc02f003a078a2edc5db0006003c63b4d75803a00c46b0c3b909b60eda177c2ef03f5354e0dd81fa9aa3160c1864d3d85560d1269cc23b1fd134ae82c910099eb10bc0d384f68cbb06e432e4c3b875614aa0eec1dd187634f255cc34904923b7a485c3ab0752242a549ca93074e2ae2438c03910e1131e08a84c698e30f64286843c98cf03c48254c2980963b125f2c249174706f40f04b5d81c610742de4b4787260fec1f1487d86920dda43ac1c31dcd21c606e8f5290cf36d41048b5c90cb039403847678856451a3afc75f0ece21c40e988748ecf073c0e8887c8ebf219443781d510cd1d6e11582528e7f15e42bf8f010e7b09cc0fc473b80aa0292391c08502060644799470181ea01fa37dc53121f502fe1e38be480bb02fc2cf805c8def110c22f46d5836a452232dc4b509e5188e26481688beb062c07585de83d73e3431490ba827b0b7484940bfa22e02fc09e83cf07a20f2c6d48ea483bb05e40b98c28827b445c05f813d07920f340338da917a104f603380bf17c60f1c88a8bd31b521c8a02ec1dd00ce2ef405f84190e7a01a45a380fb00d62e3c06780cd00ba2d9c37b818b01da44542fa85f1208204f45da82dd03d602ec30681b106f20dd20f5c06700d62e3c0f587008beb019c0348b47031601ac5c7805d0046182c7af81ad04d609940b88173176a34ac5d141dd83ba1d6c8ac45b59d163a0c29d8e4087470664242813e83bb02fc1e583cf1ce502fe3af873d00d61bec6c58d750c46360c0ee83a30b6a093c6b08205017e0064053873b09b21cfc21a8da28b6b104432d43a3817e006481c41dd80d233d407d806b1aea00ec02e8027003230dc04180dd0bea1b542e98097013208e41fc81dd1ac23eb40da85c50b6a3c741d1811f1b3a11641da41dd80d233d40358d75019e02fc00c802503ba0a7c19383830e120b946ca46d58bea01a467a80fb007617ac08f84591a72196e6ce83d51b4517d661b80dd00d233d407d806b1aea00ec06780cd017e008c0b88c2302ce0cc43b38d95032e09ac17290411f9217d4102865b1ac20d7c1bc829f0472092436a8d7e8ecf008c06681670662033c05f8383215e35fc7d186d580d635d40dc826501ba020c02e802700323e343138629002e175c36a83f907460edc6ce46238e7a01a437d8cf501f601ac6ba875f019a008c79c825f0b86188c2f790411b2a1d9c0b88c67186e308c85781671afe0cc484e4c678e7a1d7c37d876702e201ac6ba8f390b9618dc12f820901ce02fc00c8fb101491d9e0348cf501f601ac6ba8f390b8a3c742e8803b023e11646d180e7004e00641ea9157076a0fe404c8411186d1bee37d84d9222d1bee37d875f0e7a039406680bf00d601a4011801902e205e40b987671c4e34a46378d53031602940b382390662319c7b0824b1bde39147d681b504ca3f02633c023019a059c19880691a5201ac7138e5b1c763ce41048fc90b863a4c31190af213639123b3c73d019a05c4011875f07aa35440b483d902f2391c6338c71004e006426887669c8f02fc00c80a7019a008c26881689c77008c12f826b04ca394c8578e3a9aa305cc0b880bf0032308c6a88411014d2db613682651c8d2d761028dce8ebf019c39e875f16da445c5ec84fd00ce01a45a6818b01f604fc2f8860b019a02fc07681ad02e205e40b98b1f209a2d723b2c17901be02623afc0670ebe2f643b28bdb07a62f346d4c027003213548ae476580ce45523afc067177211e4033911b0b3e2f6a39ec73d0ebe019c3b28bb9176e0f1c5de4b6b96d62dc41e38b6c9a5742bc5ad4b35878e2d42592cb9517260f1c5cc473d80d62c9459a83d51c4e2cd41ea8b250e7a) (ReplayFast.packedGroup 6 0x2a744b68acf012a075453a83a7098214aa0bdc4d302f609144634405915a27044544245844e0914269817b0a160f7c20285090b4a1814439851903aa0eac61d86b50d9614fc2d181df076637aa439c4cd0d09181684688cf112607541518c3b0d7e190485d82c68b4b133443d450987be101c28485ad113e14640ea83ab195630ec1f886b5006600841cb86cb03ca37ac2d1853e8a13101c46788a3195607541d585af07e230ec464803300420e741cb86bd03ca446c6f18deb0d3622ec220847b08bd101e45685ad1135101643c85ab099a21ca0bdc227048a05ec7bf811b07be1014284809512c616ac302908d130a07541d58407099a19fc50d863b0b4926162668afe92c7046c58583ab15624234302c4cd14b514264c285ab099a25ea202c4cd144505ee284811b048a089c1ef896302f616ac26684c306920a841588405012a391c50c8605058a18f436789c115f9181618b892e880b16ac5568a0703aa18f435d852b075229a20bdc96307be089c122850902361334261834905420ac453780951c8e2c0450f9079058a18f431f86810c0a1014287817aa0f30c5c49b4a6f956e1da40ea863d0d7614ac1d48a6e92c70f7c11382450a12046c4b184cd09860d2415082b120f216ac4bc895321360b1431e86bb1876237e0e988dea1370c5c46f5079930225f44ab83ab20060b1431e863f0d021a6c84d5003862e238a72dc18b0bbd258e4b285ab099a258a723c1d513370eac4cd4cab81ae03148ac49c18a36157429f4509844e0f7c266916b136a14641d5916d012a14224ccc9bd0b5a266245ac99d0b5a278a284c407195619fa122c509048a134c459c8b50b56133445942458a12089c4e08245158f2b5426686d38b562b1a122c21b07be391c83186d30c5e133472981d5048a025454e85ab152d394e4b685ab12cd391e56785ab1c83133456149c18a1222064e485ab099a2702284c22704360f7c28484d31102231e46984cd114f16ac463488189a6133434290630d9a1acc43d875f187521ee45685ab114d1a1646785ab1185142e44084cd0b5621ea284d003044e391c7298e5b1c82086c1ef8171026e45bc08d850b099a130c284916914460eac55885ab12f6075404a868495632614301809520f218f2511cab10b562aea301c9850c06288a34bc641058d142e08d821b07be133426191690a12418c36686d10c761acc34b8683140e0eac61d840308ca074c0ea850b11bd281e3b485ab140e180c4b1476992ca282c301c1d50b4b0a8c163450981220f7c55685090b561da44bc8095181216942d18bfd18160d8c1b2842d01b114268b18981012a302428485050c0605ea556caad0b562ada8b7d16f1eff27a42668f7ea2df0f7c266916b20c61b4434189b50756101c04a916d929a16ac4a349b5937a16ac4da516b93c616ac4eb516985620d841a25163899a2c02801c2271c82458c1f88033046209c4801516381ae456614f8abe9c8f00bc0188e46a203014c053422789a2134c11384c3068e0d2415b82b122c645648808374a2c7030406a83f10042029c0f182569edf0ba47b78c9aa2bf1af435f86410d36436416351598186035c14983f104aa0084053510185322afc129825500a6029c06185691c3143662ba8462943b1a6c232499b9876130686c8406844f089c266899b1481089e26884d3099a1304261899b044e296a4cdc299157e3f7c70c422784360f7c4cd8a4d20c61b3436886970d06440411388c90b5a2272113c11b07be086c52690630d9a18ec113915922ba28744fa8c9b062e241a50ec5ad20ba28728aec227044a0ac487f836b21e145661cf8522a20316bc2d588a31476046c1d5909b88ca142c2014cab8d66149264acc95195605d4605506b83a6421a812c43520493b8e1d58ee2a0ab0eac84d49a19d323a541e38e908a87150c26890551342103c12a8257052635fc83549a1881e268412b506ba02603540cf83f71dc2451a809c169202526861a18347056e26840f150558532103c12a454389a2150a3acc5af0b561d62819c11b20d53abe0d4885295af164c82a4ac98aba3aba52cc0d506e929562748ad693430074010816901aa0fda356c6cd0d6615c22a1c4df0a862684356821b07be268426b8a4f949a266c52d851920c60eec36686b30a4e074c48885af120926868808e188a87150c56486ad89ae29022a3c5951df6125c24c845308aa0fdc2a2c0d50295150e112821b1592454c26b8a5b07be150c2a385ad0b5e2bbc57088c90886046c582851b0a8a1b3434b8461094a2a322a3c9a10882295452e8a4f09d612e435686cf0a8e296252ac5ab1146295408d8ef48a8740cc25085430b5a16bc42c4543a2aa2974527904d0886150c2305033a06612622a1c6990d261b3c779854322af168c25c50338b2a40cc2d08149065d45562d58810a2a7135c4cd514f84f6067c1b951498062008409a51478042078a8a2c4530069446e25791158b2a125a524c51b0b122922885c69b0d794406216827d046e00cc1fb50fb8886146c2c485470d9a1b4435486af054243ec25e5085833a04340b44ef59d7a3bd484250fb82aa0d12834c4a920d242a286bc59f16cd3abe2758eae9273234c56a8939161a435c511811b03da32b2878c585068a165c1ba4eaf877a3aba86dce4d1b02141c72850d79272074c58550bb8236)) (q (ReplayFast.packedGroup 6 0x16941f983f5018a03540198021072e078c7618247080b101420385090b1a18ec27584e7216e2b7a31dcdeb1d4e3a8c5ea81d3079e24522c6c3ab075229b2284caff156a2a3c27390ca880f27844ed89bb13ca40944d7440595e62bb45548af7204a2a12123cb0b160e2aec5869025152906060c084d702f60604113809107be0fcc1fa80d701aa10b40198031073a446c20384c1046221d426c81690ebe3bbc1a48ef7054215f42d084a10a12146429386b50d9610141238543888611044204509911e233c45f88cb1dca21ba203ce1909b2238c203821b20aa233c2d6889e8303089c0bd83df0302137c2a185088a7f0c5c16145098d0a14643af85270d7a1a6c28485ab0c75142646488c1114a110c25483a908bd06060bd83df07e60fd406b80d5085a00cc01083970b1a07e40f18181195621d427085090a321abc2d5856f03aa149c35a86cb0a7e27042d18aaf075637aa357c3f500420fcc06280a90066035c11883df0cfe075429386b50d7e3bcc3208603097a05541a482a1030a0464163460395de2aac543902515f1142655686030b5615bc4978afd1512073c2ae83a51bd9060670c84e1149e086c12b81810a1119fe4be8961130640944b2460396022a4455b89371612287c1d2843503da38822d2c4df0a8516362ba858d0b4a1ad42b890df0756268a2d2cef30d96258a2c6c9d7136e27444d689df09ce10d42ae8eb88aeb27744f189bd13ce40944d8454780b60ee2284d017068d141633f84028a033af455242478756091434c845e844f091c113817102f6141443a85010b56151c2ba811b0a12135c1f983f5018a03542168033006200841cb80ab02d2079409b8c950b4632f467081d3121514262848a1b03aa0a8c49982c70c7a1aec6988b028aeb05c44a589db09ae0fcc1fa89bb018a00cc01083970756025405581e51886074447945478b5605c40bd89e112fe2bfc08d84d707e60fd455a80c5085a00c40108095015604dc60585a3181114061ef8afb161627a4221811b0c0618e431f8ef30d3612e423084630a020eac58384d7157514261ef897512f641a44af4505848e089c0bd8a5b098332ac26b83f2848f05ec0b8854307ea00c41f980d701aa10b470c88e3004204dc0b4839f073a089c55f90f1216e457412482a10afa17fc12385ad14a6298451b8a4b14ca110c25284eb225d091e49c89e8844f05ec28482470a0a135c26085470b56046c1ef88750ade089c28c81d5118e0ea4541844313fe244454582a31895089e49781cf044d15be2d5897112a625e422182a30b1a146436e86a90d9e1aac8ab853e8a8f05ec28482470a0a135c260811b07be21d42b785470a32075446383a9151a15d4543454787be2c0457a8a1f1dea110c1518ae50a8e128483c8cec8adf0f7c4bb897d1302255c2218ef50a320a8c4b785470942400c230856f186515d629384430d6a1af4779869b0972140423045058a12091c260811b0a0a16b42d584d7149a256428c81d50c0a0b1c2ba82a30b2e27d2282c509048e13040bd817119560fdc01980310042079409b84d70236293435781d5197a32e428285a514b91abe4ad85af12f9142612384c1023605c40bd83df07e60fd406280d5085a00c4010839d072e02ac0b481371956325427085090b4632a460481751925142608d911b0a1214643dd81d5118e149c1d587688777031406b829e848f13040b8817b07be150c1f983f501ae0354216803100420e741cf8e1902d204dc471821b048e16b487890b705420cec35783bb146628d42208a488d5f294487d8a5e848f05c41f980d707ea00c406a88e3043605a41cb839f073a046c1ef90b722ba142483183bb0d9a28141238a388a132adc5728b0915220ef41d28cd8898305c40bd85090a86454c260915307be156c21683f7073a0e7c45a85190a7e1b3436886af09ae21d43ea85ab131e273c2c6844309721aa427582a1139616542c244c18ada22d40ef887509ae102c6d1916d130a16ac47689d90982263c0e881ed1b79261647a89e7132a26c40e881ed224522d626b916a8a1305c40bd809107be0fcc1fa80d7018a03542168abf006600c4010839d073e05a40538137116a32ac4c291691dde07fc1c184e12236054c2848c9518461f243e183bd0fa114262d185090aba26e44c988ef812a305245ac1691c32266447190f122ba086c15088b5075623ba4c2c3df07e626f42168e19129a23d404a89e303a2266a471c16911c5258e4e089d321522762471d013068d089e50c8afd0546089c4e048c78236457c29547698d6a1afc365864120c61da410d908c9177287435e48b383a6238a43ac2b1211a0d842cb832b10ea0c22456c01f03ed22a62cb832b0611226e1d5852491031b3435c853290f718f435d90868b6f0a8c2c885b68c5b1464293862d158921e615182c282f713440bd45e18bc22272439c5ad0b5e232231dc5190a4e2314316c6b50d9627022bac2c9058e0c4c2ba85a10942118488585268c0b146486345a583aa24d418d82c90c7a1aec6988b048a1716b442f45099e862532260c9dd0aba2762123c63b20b9091635d8570844f1b3431d82c682f7134c0bd88b302f62b1c0bd822707be220412285ab1c82146426081d50a1202546d4862d0d9a091c29f82850ab615b2284c4cd152d13062668e52848b05ec1ef82271102) (ReplayFast.packedGroup 6 0x14ec110439d873a0fba4bec30d0612068c0a6497b977e393c1048e1091670304459497784fe07e24bac2830ad125c624290b492df0aa418749038552438a187c30f060d240601d807291ff23fc481834f121123de48088f711f124964928b7d1f9236ba4b6ce551bbe08ec721496b839e3dda4b4c30d12cf04442c24965824a00d24b1c2ad055e00d24b0c2b312c123ce03580cf11e5255e2468584924b255c4924961856a00d2480c35506b224024afc06319c9256e26e907e92b3052c24c46d99a32384c7288bc11cde1b646c94957841e08045c749538b32115415a8584929711142758486927339b4727837f1b2124de1bd837d1b0924ce1a787fc915722ac42584eb10851b3681c86cc92632144493c4e5109124967008fc91759176e03285da924728941ac89f2923f04240858584923b0c6c4084911821e126a312c1b90c4923ce03480cd06e60c1a471c98706b2265a1b1c3632021237e40187ff094a2012161d165058523766938b4b079e3492469c49b203e125a468c4d902f5233e06180c106e923362208926919709d41ba48c7865a0e1a459c0c509f521be2cf8d0e8a8b1bd42a248539dda0e32414c03303c11b461d588bb187518e67c3843683d709740f5456f81de098c7b2452b84123e62201c40310a505ee0bd885302f6100e2d5885e82f71374201817b10ad141634e846282f7231c36884df09a6100c43a83b310961f3441b882907c205ec0ea856f12f912ee25d86388807137420144b983aa22ca201c5ab118e1b4426984df0972214428285ab0806218a282c5ab1ca62b5454e8a7503aa14641f08435074e36a428244b98b56272443789d482f7110c1d583e10a561ad477984b909c605ec1d583e103be3792463c8c70b5a230442c48c7901223062d585af102117062e086b4917f0ea4371440783a6101a33ac6750d791b46155832d0da205fc16a48b39166253245ac3a9153922ae27384e9108119fe33f831506361e42453c5190a8122960e8878e914307b429a489f885613ca2b8c463221615c2440c1d510f121fe1d586f710ef442c29646d185560cb436844039062100c411486f8b5626d44f4840313611b3636688148d9f1b3c40d47bb818a13e23b4c111029d1bd621583f28da73c7433446d19dbe0b4a25dcef309751b3e25288428d9b129c419453f8546073c29f4681869242041a2463b88560fc2254c1bd0c75100e22183e109520e9421a845f08061a0434c46b980ba1c4a359c345068e023c35146af811a023c1a346ad818a13ca355c6ab1d3614346cd46ab8a0613fc6cb46a99b323a642838e9c8d470adc15c80348cff1f6418b87948a8b0fcc2a2849e8c7709c41184603865e16822d4c11f1e3e06b22bac0611eb114067418e7707fe318a1cfc1cf0585091622485a8842b1a8c355417b82f6135410a88570b56218a113c3bd1be108560bd84d502f60f7c11384db07e60fd4216803300420e741cf83970b5214240f186a9048a16ac31d82150a022bac56e8a8b126213ac1d391188a0314644e086cd0d66421c29281d3074e2442122c6a90a32180c2ba86ad0b5e14045498ae7048a3fc2280c6af1c3219fc0ea8da910461aac81285008d5b2acc5828ae1151a24d41de83a703a6378a354c6ad15ca2a442ba8b01094e1aa2357ca39204a28ea356c5ab15122b6c57e8ac915d11aa657a8ae516122a4450f8b0109ca111428d82a3220d1a162738a54842b26ac4ec8215139518ee5508aaf042a29a2316c1d511bd16a625691148b4b00c4010812e8b47014407980a48b1b0d241a2827b046114ce0e988e0898308245de440783aa2372202c4eb15b5091e2c08342844f133c0bd42158b1614642ae89c1077a22020f2d0c70591060636686b90a6905ee0bd8181042a135c3698ad482f7060410a8a9b044e25ac4e3817b07ea0e5c1cf839d004200cc1f980d7159a07940ea8509141e2b440ff8a7312460e9c31d422782f6060410a83f3085a38645224215880e089c0c0817b048e130426b887507be0854216856907ee00c420242158ada0a1472982150b562b0c0ea862c842b2b3c5088ad3124a0754843831703da360c10a44c1880e06040bd84c11481101e2d28226848f089c0c084d714ad089e0c0817b07be0fcc1fa80d7085a00cc0188021073a0e7c1cb850903fe163470c823103ca101c2168e1901aa0f7c34285ab048e2b2c4b48a71153207541d38226848f146c2ae858913821b3436786b30d721bd42d185350a66136488d824702d20a841a386a9069a16a42408a0d03da2472342cacf153a25b45088a7515a624941d381d50c7707b46d945a39586259c698891e8b1b05ec1f983f5073a0e7c01881810a12035406b83df1482136488d88e302d2086c8788a3d054216342d68a3f14861114524458d95822b3c50884450a322b5c83145098562165c2c244079392270c4d989c5134a27041d386ac880b034c1b1827d226a0d1a123c4d902d20d22113cded0b4637aa0c0c17b048e060411384050982135c43a84d907e60fd443f8877119a22ac2168abf006600841cb81d5075607dc0f28de31bda36cc29888d0880b05ec1238181044e169426c83f311a610b470c85ad1141091e0bd8181044e101c12388a709be0f7c1f983f5018a03540198021072e07947618404848f0f7c46984df048d101e0bd818107be)))) (q (q (ReplayFast.packedGroup 6 0x2fda6dec15317d901e603c81f89b5303a403a4d9b8476080414648ad915a3b0a315c2690c55365e04391669b270b746c1cbf721262fba69bc2011a672fcc6028d279a1e34967b88b0e9a1f03bc136820915af0f3c56b4cf98832301251dc18b03122fb45f784df147533de5f78ced83122fc2674d0bf17ed339e0d18151091e301c1e68c0499cb0a0c627897499c32fc40c48ee717dd30be2988391084e0f125e9cc2f17a60f3c7524c2f878e0f2c5f14a638a1a13fc6b44a3185a63bfc513c057026125564aa8c2e93ef287c531834f146127c64f889f706b2289a4f8c35506a227c2499c9cb126620424e5c9cb0fd5336628b8536997303047614c5798ae20fa655c96120e132a63d8876f02361eaa49cc9371271329e72c8cdc9933326467383ff1809326620083fb1805325e20c901c992b106428683cd087915c61d584410ae104de028813699270fec532853b0d1219e41f246e985ba1ba2532c3fb14c932463c7879b02361db2646c0e9204532167c38438990742fc48b82569903177c4f38c7780260efa62ec349033e0d0a4e5c9cb0fb1315e85d87d4989f16042a5887c989b1e843ca81a90ed9312e0898166926b16b449a4a47942228b41a78a469883208c61dc5ad0ffd30d618b8796897f102c25f8ab69867007c01983b895a31e542d687a883bb07745684c319b9626e40bd8581173d308e045808f04ad308600d802b03c5307611f823d1961102604a8408983732146404c19985634b40bb8c969637022c0468184963305dc6164acb98462b2a58bcb1918322c5c11d8b1a983308f411f8b7a96af133427c4b4396ae2d0a5cfc091011e155a5c5cb8b0a762e7a60ac17503592e8623983b896f3023c046907696332c645bc824117413046115875b181f095c5a5c0f3014d2c36768899900ae08b2585d0bf0e7e154a4ebc7bd12f31f7c08d8772928f016c0f1492f8532077a160c211058123b647689d703a2251a364c05b1fee0ee2316c62d12f2073c49745bf8b7e1b22584c1d112812c1e7eb8a3c8a4b3c6429246618cce1982582c0e913c928de3e4877f023620ca498c047146d22ae455893110b128360778a0c86730a9410e8338845b08ac11681e09143164445040a181420962581cb8507a237ba57fc01f1fdd2bf602880ac95f70ab41694af988a20e72153c1ed054e0ba257bc1910312065467b4af380be01840328b4c95db06440c48b3c95d7141c0d74adf80be039c12e80ba85172ac4107828a8b5303ec0c585a893b301244ec45c1888614641d5852507c2170256ec4452181255656e895502ee34ca56ec17912a92b6e0bc817318312b5e2138e4495ab09f411b4a1b8b2207b450d4ad395a605dc0b98c3495a730840bc8d3695972b2c6004ac995922fd2568cc07192205d46534acd991605d46504acb994605d46464ac9990605d464c4955986205cc60e493b927626440e789549277074c0e8893a958f433406c4ab1807a2ac2562c03d00e50be60fe81f905f23c02561c02d076d2b06081813e957f42f41174abb885613247c24ab788563e1255ac4b502d10a2e7d4828a956709847974ab1841e01c2557c03900e52a8600e8aa0866f0a9c19b4aad834a0542554c087010a306a506c2631e1a2832550c031076d2a760c58f891ea12a6e043825d04763c3a54cccfd05be33e254bcc0f05be3042332c6650bb11aae0768ff48d531aac354488d911a21b40f688c4952b04147c0814a9527034c0a549ab821a26aa193c2a9064e015c16a4a91a0c20f04547c00f002a1bc2545c4e9151320140d4877e950b0f34806463b872e18ea539c4290ac529c6082814e94df0a040fe4a6983460542532c4170871298621583ee94bf15942a94a5d88aa126a52dc3271dfd295e193903494ab016c4c24a5380d21acc086803494a3108420d84291d69293e07784389497017c7dd4a499e0207ea399c08f0116094439949d5807603f40b980e502ba27540394a45884a43f2521c41908fe43f251fc08f04f2036251ec41f072a0efa119c0fd031205720e5c233045e072c2a84a3b821a3d4a51cc1991f9928de1c883c908ba0eb251ac2e51cd912260738074888f03ec2238488944b15341f841ab81ca06ac7b68072944701ac03485810af20c3250ed0830a6d286e153834f05d1283e832822b048d19ae20c866a941b098c7fc497f89c625fa503c0e119d127d606f8fa693e70adc1a149e9831a41424f3c0612299260e0c5898293cb0f5401f80728db719ac1e78ed30db6004c0028c7693c7013477c452d8d6e14b21dac0590769278615782d493bf051c24d49dd828e0c324edc57b0afa045a4ecc0f1015124de49b8e55070236620adc0e102b527562fc85c4939f110c23149cb86a21f5a4e3c0590269270e7038205176926f610288708527095c12c8293046d26ee2d587a0935f159c4d7856c8487087412145418a36157410e896b21d615024dcc08d011e0d224dbce371b7e090462649b5988238e462782411b81261604889848ecf13dc3b381a7068926ce4d98e3d18ba08fc6e849b3936608ec1208c569367311411e8dc4853f02f4064829e936309c411949af84e209dc2a949ad84e208ba4d5c19d0299268e0698f2c933701147d64235837a08d24ccc2ab05a9263e0cf8370930b0e5c01a498381f604fa4c0c29904b125fe2108ea88443) (q (ReplayFast.packedGroup 6 0x30245398e538a623002539c5a7069a02cc5fa810f021a02bc017807914e614e454e8bf70cba0b740a84ab99cde2ae46004dc59fba2c3a55ccaad01662fd42988063021a2fbc04280af0326178c78a834d003a00bc16e865d03ea3d045fb81b51a6e43fc5f98bf9045a42b254ec345046d17ee1be8c04852f0f9c1988e5284633f0460140b9879e371458740af815e096c059c02f03f102be12d8023005200bc03c8bf504be09945fc8bf7015e02cc7a6823081672fd41328bf704d62ff4059833f006200a4011801d0d4602bc1368c0b005e152c05c8c0916ae115484e8495022d02e65fa826517ee09b4605854d180614e41358bfd01660cfc5f78331017203e425b8fc10c0219f405ac3e7072a3002059cbf504be2fe403c802904b602bc1358bfd004603641328bf7005e3ba414b9066815f2fd4602826517ee097c5fc826b17fa09b460580af04b603e40178079085e3024059837706e608dc16e82b517e20de41c1854b0a0e25a41828a9d17d902ce1368c0b085a300c6008395085e30240118c0504ca2fdc12f8bf904d62ff405c80b5016603e4018801d00520cc4351833f17de12dc7e085fb0c0219f41f38b470a722ffc55c8bf3036a005c01e9045161d3e668178fc09f1313fc20d8c8c9f0301e40a64f7f831e3e6a7a2c19700c20df47a28f6d1ed6300420c8ce99c8233a27b6c37d1eb301cc1e78c009e8b00f47a1c91717e53cf636b8c009deb2ff40c68bf0891308242444ef386fa018c5f890f717fe3bcc1e38c090e723e6a63bc0790dd30e0c1ba45b981ca01ca1e1ce77079e0df4213806504d2021c05d86770bca3b4c2e18671078614c45fa89171b462fcc16e803d00ea3bd45f6848518ee28e21e1c08704d2109c032837d0bc63c542f28671079e01e42dc8f5907862fb423c8ef517ea1ba40a8422184d20882779cbf1093a300c215809100f23bcc5fc80f51f9e15ac5fa853118153bce2b78f7117e608045fa8e3780fe01f40618ef28adf2fc471b8f331bca2fc424e8c0308320df403280670ade3cf45fb8a3f181614c454dd0bf17e928fe2a690f48adf10ac048841906fa019403c80d90ade2fd42988c0b1d9209f45fe8bf706fe2a6a2b7c079147e0a045fb8c0b010e08ec2b74f3d810e08ec7b249e793ce0efa799cf7117e501e603c8c009e4f1a443794ef78d2210da745cbf9124315ac605437d81da2fc203ccc0500f22fd4031818712422fb40d1819d034a2ff45f78c0917e209ac04280ed06fa2c3c1e78f9a9a730f1c8054921980a106403c8bf5030e2fc40768921090a30240d381a117fa2fbc850826b05ca3d12490cc0517e2106407686db161e0df6060807e864742f411b428b81d62fc209fc0e706f60984145835f047208ec5fb83311d1501e6060813f00f22c3a09fcf27027e2fc4072805f034a30240d18bfd1e86061c03885c91ed6193c1918ebf17ee390420d8c04864704fc5f881a317fa3d0c16e82f717f60df4191413f9dde030400f8ec317e204fc5f648d997ee2fcc5fc82510476236209fcb0f1e8603944908c0b1dde06ec0e18bf317ee00f403885c30b9617bc31b813f1a722ff209fc187033e3bdc850813e92432c3c73789211e4f00f47998bf292433d0c79380e5030e3cf4038800b12413cf602f8f43030e03947938f3d1e7e2fbc137819f17f93d0e7a180c100f3034c03c4f4381a62c3c85c81fd17e638f41088bed17f60bcc7a18bf09ddf034c0fc4d399a723bba7acc48507853c9e16e8ebf17ee09a404380d303fe06ec5f9801f01823b0c5878e6f1e4d3d0e0698f4305ba07f27a1cb0f01ca2ff47998bf3041e2fe42b58c0b1802061c13784271e86121460481a117de42847a2c0851e913d0e7a7808719d13cce06990b89e5b3afc0438bf69e4b0b740ff4f1d81d2292a786cec3161d3bde0dd8bf300560094600848518123b2475380f682a7068c0a94ef584e6245c0fe8e3d17e50f9620b839307c93bce00f81f89ddf15ac5fc4ee586fe06c276fc33502bd3b660cb806105ca050c7af8f690c2e00440fa4143801600340a14d9b81de096c13f827b17ea2fdc6938d3717e63d1476c8d9a9d7b062c0c68eb997da3ad61808bfc92cf043c4b34ea99d4a3012753cc051d4a30045f880f5161e301406d80c501820f3c36d8485158a11e460485cd0d223ebc27c4ea588323002751c3831e653a0e23c84851b7939de0c78bf09cdf10746024b57834e2d5c27d4e538a7208da728c06701ea0362723c3cf180939160c682610ced390e5f7833102cd390604382671ebd38f6108820517f60bdc5fa4e3987364262558c06b156201c45f98037037600fc01a839b17fd12766e2849c9c6f061c0c5818917da2fbc247810d029912760768065082e02243808bf91bca12743458f5f031e062c0c48c0917da2fbc0868c951f42301a6f6c1a50299127620b80ed00ca02246f28ded1812063c24e4ded9eba28f423c8ded031606245f689ab17dd37b66f280650112105c07685dd0cf219dc7ae8c011bda13f487b807f17fe030406283c7168e28f425a8fc29bdb105c34390f717fe39641e384369bcb096c12e825f17ee3c945fa4dc5878e370687b8bfe9b7f097c20c806501de0314217842d1812300c0448bf1031e141c33b86871b7e0f1c0408bfe9b7f106421b80811cb10a365fc820f01de098c85f828d0476) (ReplayFast.packedGroup 6 0x15a60148023006200740178ce506ee42745ab4563816a2fb405d8bf5052e0b945fe82dd17f2115c1488c0b02aa3004018801d004600a403c8415083e036460190f50a9a157e1bb86a310f90a5e6008cf917f20a5c5fe828b0522302c05a8bed0322021460080af01f23da423c8485181215262178b56852f115c1458291181602ec5fa80b517da06440428c0100c202bc0118029005e01e475485dd0dd6157c2a485f90cf211e42428bf70662302414b823701b214e42a68c03072a0f9c25a88b288af0a2c1488c0b01762fd405a8bed18020a0c13e8bfd17ee0b9467c855e852302ec5fa80b517da06440428c01084e0a4422b80bb17ea02d45f6827517fa0b942fd856288af17ec600842701762fd405a8bed0322021422b829185222fe222bc0b517da02ec5fa856305c62fec1728bfd08ae31da2b1cc01084e158a22bcc01084e02d45f68191010a02bc07c82dd0bf63d2205dc02f01760a2c39e8bf88177055422b802f016609e413f827317ee2ff45fc80bb0abd115e60080b5004600a40178079082a109c2128c0b18120a040ff80d9056a045c22b84551165158e05a8bed0322021405780f91e91152605a8bed010a01842a4455f816a2fb40428061066a15264f48bf086f71ba45fc407580ea001c0f7434b83162fc210fc5f30cb904467b480bb85ba07ea05acc01016a0444605828117ea09dc5fc80af00c60a2c05d810d17de021410f8cf90bb9087e05a8111181609dc141810f021a09f41a58bef17fa2fdc19a801d01862fe41408bf502be23640dc802f1eb6087c11c81e082bf08247864111816a04445fc827317ea018c05d810d17de0214057815f1cde17ec2ee415f821a2fbc05a811117f209d45fe827117ee0cd41398bf5037202ec06b80af01f200c47ad85f90446057c29c853b096a0fdc6014111980204345f780b502222fd413f8bfd017602142a48b0f00be109c01785630abe2fec1bd8a0d1809157e017855e8ac7084c5fd855f85ee07ea2a4c0b50186406a088c1111a6e3002148c28b0a621b5469941119cde018c14580bb016a04345f78085015e178c31b8f1502222ff43778bf0822309ec5fb81b90df6300205dc10d19ed02d66008111180602d460585690052008c03c855f01b2036c3128bfd01662fd4031810d17de021405780f9006214c42138bf1031202ec2f18a911e82418437885fd0d62302485982dd002a14e41e2856309d640bc0af4111980202d460580b317ea14c455c40b58ad200a401180790abe036406d862517fa02cc5fa8063021a2fbc0428111021e02bc61785390a92300c1488ea90b0a152c6278bf705ba06e478886150c2e3d6c33c8f5f0446056405a42918abe01e4086810f022218945fe8c2f0a92300c2b480290046036406d8bef015e03e4182837706ea0cc41bc8eed17f20a4431985f91f82302424a8b568a9315242a686d70b0930be2af862512ea2ff255cc5690052008c03c855f01b2036c3128bfd01662fd40868bef015e03e420f8ab9181233b4548c0851e822a4416e8ce69573018c04281951e8202ec16e85fd1f3115a66008029004601e42af80d90c4a2ff40598bf50ad2302c69b8bf91ca22c3c1058bfb05ea0e0c467456981662fd42af8ab917ee15a42b5854d17f230146018209161e12745f84ab9821a043c0598bf50c4a2ff410d807910fa15ac17a8bf9040e2fea36bc30510f9157e3128bfd01662fd4031810d17de043c05784150bf6157c36b8c011572302c217842d180a3024601819501723adc7e94ab99a6e2fe43808b0f04162fec1a490188daf300460280b317ea17ec2af8bf7082a18945fe8063021a2fbc04280af01f201e436b8c0b085e10b46048c03032a02ec2f185fd1e2a3f048188f108daf06e420a810d17de02bc00e86fb0a6218746cb8671032a1b5c6048395153b10ac601455f821a2fbc676855e94e70bd4670455f882a02cc5fa8063021a2fbc04280af003a02ec2f18f5f0bca17f43588f5d0cfa0a5c6058a731802301429886d707222ffc54e85390abd2a7607c8031005e08dc198815f096a102c1fa46d7818a1b5c7864a73821a2fbc04280af082a02cc5fa8063017617f42f2867d052e302c7af8f5d018a00746018c01180a14c47de8f0c852f105407c802f085e10b46008c09180612dc7e08395052d18960598bf500c604345f78085021e02bc07c802f069a064c53985fb185e17f43128415085e10b42f28c011812300c33e84b71f820e5419a8ab907cd189661785fd14e617ec0868bef03260d340598bf5021e03e4018802f1d523e9c3128c031f362a747668bf7096a3b7a312ca731f4e30042fd810d17de0214057819301662fd4031810f02223aa42f2867d072a15a403180790a720f9c25a8fa90b0a152c3124fa9892a13ea7d3ca730bf604345f78085015e064c0598bf500c600c40878ea90bca19f461785fd069a03e40178c091f4e300c25b8fc1066a2fdc54e80b58a7202d27d3cbef21663e6e03185390a9a18963128bf6985f17ec0868bef032602cc5fa8063010a02bc75480ba94e717ec5394ab98a722a745fb4a73981604345f7819301662fd40318085015e39bc2f18f5f1e2a3d745398479180214c46178fb1078a2ffc00a81f505be43dc5fd8b0f07a2167c6034a73821a2fbc04280af032602cc5fa80631cde178c3588f151572))) (q (q (ReplayFast.packedGroup 6 0xe0c5f88bfd031a16ec601842b18121bcc2d385610d1d07d63158c090a762a72059c48501662fb20f9c3cf1b51070e0e18bf50ad6394c60541e78c22172a0e1cc05217e2fdc03c856b181609a413990e71802003c58784150e7e0df41e783c3181210ac2ab8c03072a14ec0e18c830775070e0078b0f122e2fcc01e827303f206cc6d190bf00be423448a8e3d04222fb45fd872305f2131c5f741af9e0207e2030c2631ebd003e600870117f23794602837d17e206bc5f6818b00c210640078c0721ee3dc45ff8bf3078e070c7af8f5d1c6e02e45fa82011de5070e043873917ee080454d400f8832062c1e6847f0386003c64041c3879a070a0d7cc05036e2fc40118079035e063c0c6818918122ff45f7849518021274601842b147613241f78371067a43ba0d7c1af0e022fe20dbc0231f0106be6008dc1083201946f28bf106fa008c03c83c7072206dc7b88fa1029a2fcc60484790a0e0efc0d78f5d17f63d7c1068738836f0e441e38bf1083237941be8c070a1a06bc0db8bfa835f01945f8802300f205340a58f1308f20b745fe83bf06fe19b47ae860d0cb23d7c0d79053010a05c472141b7878e06da0e1c18b08fe279a0dbcbf107020c4c14281b7041a3cca0dbc38d120902e620c83c71f6d01d660080c517ea01d45f981b71816343c03f8b0e80eb097c032837d082a031401180791a4e302c216842f180630240448395017239dc2f186771ebe3c542e18f5d077e3a0c16e80751e2e2c3a0dbc25f085a300c2178c09017202241be84151b7e2c3c01e8e7714950596605842d180610bc60480b9072a02240d9806506fa1054011807903d206ec0e18bf317ee097411d8e770bc63d7c0f586291eba06dc1df83c10a7a3a0c2418481090a1b7c5f683331d69057e6d1891717e600f45f88c0500be036c75e815517f608440388f6b217e3a945fb8e411d4e3ae20aac2f705e62fb47a28bfc822b08241458f6b00ed044616e814a8177063477240b58502439a059c02300f2401a057c18f1d6d008e6008cf917e202ec0598c0b02ca17ec01180b517da02bc07c8e5a816717ec0118c01016a2fb400e80b317f230145f886db00f62c3a059cc0101662fd429885fb004602d45f680af1a6e0d2c0aa40bb804602cc5fa8c01016a2fb405785fb0176302c2988ed917fa09d45fc8d9b180902ee01180b317ea02d45f680af01f20a0c13e8bfd17ee065c1728fd8804717ec05a8bed069602cc5fa8c0102be2ff4011827504f60a0c5fc8bf71816021c0dc85311a6e440a011c479004602d45f680b317ea04441718bfb05ba057c5fe8c0108fe301c08a8c0900c202bc03c8f5f1ed607cc05d837b0daa08240f340bb81662fd405d8bef016a2fb403080af005e365c3788bf7036a0cfc848909317e642b411c83791e1e2fe20f9c2dd0a6207b41de8c0b00ee3a8c5878c050ade2fe2088c0b517da11e405780f90221057e05a8bed08f202cc5fa80af01f20b94088c11102be302c0b28f4883cf34945f9415f822202cc5fa8c01016a2fb403080af0a62008c7af8f411eba185c69b81f517f200540da83c117e630141e78dc48047045460480bb17de008c01480790112300c21584c911660362088c115181202ec5f7807901ae04440448c030287132427d411182222fe406180b317ea02d45f68061015e00747af86170286302c13e8bf702be3c420a1cc01015e14c469b81f2822302cc5fa8c01016a2fb403080af04ee09c46058bf70a62021c0f3865c8167045460480b304f22fdc1408c0b010e02bc1398bf9051602d45f6806104fe2ff40cb85e50cfa050c06b80f9005e01e47ea8110828702ec5f78c01096a13243768c02822b00bc0a18bf5043e09fc792814317ea087c13f80b517da0664600848501762fbc08a8113015e03e401785fb1ed2021c0448bf718060cfc82581ff0a9e0c0c2c2421f97fa300407c80b517da087c51c85f102862fd40cc80610bf633a210fc14317ea0b7401781fa828702d45f6814305ca087c5fe4143980208c46058531016a2fb40cc8485015e03e42fd81431ed1087e1488bf9180208c46058531043e02d45f6807905ba0b8c3748bfa843f300405a8bed01f209c413a8bf717fa0b9410f8a3884630a445fc82770462059605d8bef006200bc043808917ee059460142318bf608c2148c0b517da06646008485015e03e41458bf1052e302c2ef802f010e02245fb8c0305220f162a68ad4852f0a2c05a8bed0332300424280af0a6234dc0aa429181762fbc60080b517da03e4198833f17fa0b9451c8fe720a50596216854d046e05941fb4231816a2fb405781991802121407c85de82ab418454783c4817705541488c0b01762fd405a8bed0322021460080af01f200a403c82770bf608c47288b0f180a316c20c8bfb12e23d2460482dd05ca3a8c5fe42318522302c05a8bed032202146008061015e1054216842f0bca300c6048c050ce208c20aac291181602d45f68191010a300403080af17f20a2c2b185e50ce20554216842f180630246028231872a121405c83be82ab2fe405a8bed01762fd414b82e517fa0b7422b815500620074011802900f2157c05a8bed00f205544ed829118162fe422b829705ba02ec5fa82e517fa15a46048029004603641458191015e021403085630bba17e407c807921ea0ddc2a683310461) (ReplayFast.packedGroup 6 0x2c5fa81150049002e005825f04da3a2a005c00f001603dc012400b801639bc490400b801e2c3c006800b17ea005401182f317f6084c1088f4317f1008e01280c303f9005600a8bed069600340058bf5004600545f6802501b6003c587805f1e7e001401e8f4917e60b740ac4023804601e40438089010a2fdc6018bef067e130c1b8400b8016009406d80b317f202c41bc85c70016009406d800f161e01c409e8003022102c6005800d002a2fb4058834b022104f600a834b17d904460598bf9001600545f6802501b6003c587805f0cee3d7c79f895f0b86185c003807703e20ef460040b1802a2fb401280db001e2c3c043808501622fdc5f7813d0c3502ce005800d002a2fb401280db001e2c3c5f8818b18b6186c5fd82dd070602cc04380851b0502ce00a8bed004a2fc40c58c0501b6003c587805f0cee170c059400b801a00545f6802501b6003c587805f041208141058bf917e62fec1c18c0517e2062c00586771ebe170c7ae8111001200147a481ed1e79002e00a8bed17e2062c04380851b26002a088c02501b6003c7ac8b0e801b00545f6802501b6003c587805f17fa065c0068bf9180a04fc5fa82e51e4604445f9413f801a2fe409f8bfd001e2c3c7838bf3007a009400a8bed180a065c06d805f1d7e2fdc7208f6b1ed9003609f800f161e0034107820902ca2fcc0dd8bf4801b009406d800f161e00545f68bfd032e00348a18bf4801b04fc0078b0f001a00f45f981598376009406181fe801b00545f68bfd032e003c587805f004a036c79f813f17fa00545f680250186021c001800d17ee05645f981bd02ca057c2e18f37036e36d45fa41b785ca07ba0b2c0250186003c587820903fe2fd20afc02501b6003c0388b0e82b304fc00a8bed17fa003c587820f02b22fd4172873482b33cb409fcbfd027e2fd4602800f004a03dc0078b0f002a3d145f6413f85ba00545f68bfd032e009406d800f161e017c8a18f2304122fcc5fc8c050223002c33b8f490b8600147ac400b804a301400a8bed01b6003c587808700162fdc7a88be51da62ffc2e489e4802b005409f8bf4802b30040888667002a30140db8479001e2c3c1e78fb1124104fe0128015022b003c0af8b0e8223009400a800f161e04440af8bf482231a1c2e18025002a30140db847901b6003c5878111040a082c5f98bfb022a301c1ec89e517fe2f945fb8265180210642ed8a731de904565f88c05036e003c587848f180230241e786f28223009460280db001e2c3c059cc01079e01da00acc01036e11e408a85c30cce04fc5fc80b317ea097c0078b0f04123cdc0118079180a10641df8015022207ba09fc00f1c8e2c3a08ac00f161e2fe40598bf5041206dc23c802501b60454604848f180e0f4403b411584be003c5878209084a39dc01280db001e2c3c02f8c05079e0452059cbf9036e009406d80bd001e2c3c01180790296166417b82ff17f6084c05985c3156104567f6800303e502ce5fc865500f2008c0a582f717f60c045fe8025018642e45f9800f161e0b7409f8ebd17e100960128c0080eb00fc1ea8da8804b301401280b317ea097c0078b0f04120a2c03c8d0f00ea0f3c20c8c0b022a2fdc047827d01b201a45f6834b0df2070a08ac0b317ea003c58780250412097c20c83cf1a1e302c03a81b902ca2ff4141821f06962fb4814808d01222fbc601839512ea045429c86270cf6088c0ac83e6843f02cc5fa80870832003c58783cf004a097c104828b0387017c785416581662fd40dc80870832003c58783cf004a097c104828b00be008c03c81651ebe3fb430b8479046207ba0b2c419001e2c3c1e7802501662fd412f8209004601e40cb8bed02ca07bc30e8f370b861224004814d08f240da0b2c19704e102ce01280b3050231f20aac2a906520b5205ac05b1fe638e2059cc0518020094142800f161e01e485c8bf3007a083c0f985cb0c6e0a340fc816521cd00965fc80b31802070c0078b0f00f230141be83cf083200946018fbd1eba1a2c05a8bf7011e3f3c5fa856b0872302c72c826d02aa2f941028bf2816b30040e1800f161e30140128c031f7a19bc78a8221016a2fd4132865d043e16ec138c2dd19c22fb205ac221043630040e1800f161e30140128c031f7a19a433c80b300f201ac39f8273158e02d47e78559211a302c04682690a761bb45f785bb02b21d22110c0251806300460280b300f208845fa827321cd08860e1800f161e3ef43348f5b037209942dd856b18163bd411082751f4508c616e82e51b79087e20c800f161e0f3c1be805f04ca34ac1058bfb07062ff477a82e51c82185c32e4025816601e40488fcf17ea3014600800f161e15ac605826d02aa08145f9821f05323bb4012801903c1087e2b58c0b180a003c587826d02aa08145f981f517ee0f0c604841906fa070c25f86a717fd07d61389110816730040e180b30ad6302c60281f519062fd20fac239082a003c587826d02aa08145f9824917ee0f0c0dc81f482ab003c587837d15ad02ce0e18415001e2c3c2b58c0b180a0df41e781550b66416437d8bf5122e2fcc01e82eb03e6170c3338fbd180610ac0598c0882ab003c5878c05079e0df41dd841500be087c5fa891717e608445fd838317e22ff40aa818d1d7e2fdc5628f6b1c81087e0078b0f079e1054136820b17f6)) (q (ReplayFast.packedGroup 6 0x39c8248d4b0576335c0ed8011029603047618d8f0bd22ef208ec06f00a6065c05240e799ae34546c7806f13320aec77f82db05aa039c6308053032e3d840538e4d024603ac6a581731e562ef401d876d052208240908e6a81cf062c07d804102f2037c08e8f210bd6182c7d2406f93320aec66b81711dfe0b6c16a8d8f055e01bc68a80e718c2109c02080df052239aa073cf2b01cd01be07389991e5601bc0c240e785b6363c77f81710576335c5de803b01ca093c735829101ce3452148c18d01f6047479085e706fe17bc72690411e0e383a127c2d5055e0b6c4cc8427049e0a42213c18509a6263a148c9991dfe0dba127c0b10719065e4cc8cd70186030407980f11c9a363c5de803b032e05c477f82d50b0615f42ff8e0f0a563efc73541979b1e335c0788bbd007603cc72680db13320aec0cb8d152092352c07e81730312047479085ed06f20dfc2e48e6b1e720a4470741978186030406d80f31c9a363c66b80f1177a00ec0c58cd701f6266415d8eff05aa411c6a581731e420de41bf836d1cd5048e268862681cf3b9c07341219e12383a073ceff133240ac0348cd71a9603f4042803b00be0b5415782db037e05c415d811d0bce048406e80e718c239340298917215a00d47078e3f071e430a090ccd7057600ec0b88d4b01fa04742f685c905aa0b6c0398011227a06fc02d81e080df134c0b7401185b6076c008807d1779004602e82d505b6076c77f89992056258c1c782af05760764008845919ae00ec73d83cb1ce626141d98e8107f2137c8248d4b1b1e335c07e8173203e047474385e70cbe0a2a008ccd700fa2ef401d8011024604840b880fb01fa34548248d4a8023363c2f685c90bd6174c11c807d177a00ec07289f500e23184126824f1c7e393402e806f0412383c7848a6f1cd63a2473d83d10796109c7428e73130a3a0429d80110326066c0cb8d4b1d0e345424790948023039c02f825d0c2e157c2f6801102411b5e043825d1ebd18863088fd11479086631082188dab0eac45d889a8d9f11ec23e8d1c8d9b145c86e465386362ca230dc517117d0cde19b86530c351ac600d8ac28d53376c72782011c210d3e071834e8d3b03244b0869c8d1f220c33ac6750d1e228a34ec5991e7632aa347c359110919f606e8ffa8cf720d408d87ca869f0ff420b85bc866f0d3c19b467586a20d3c44945e190e61782338c58109f519be2d588088ccb16b442c465d854a434a32cc2f10935047e1d4811e8c6718cc405426784d6099c6fe46558d3a0b1a319c7a306361f3a315c9f113ed18a61a886a8864715f42c1832282a7043c0a94627822605b2274c4e9155610d457744e989d210d454f45c78312171a29ac5890a6918960c489d48c3b03b464a461b8632286a30bc08715bd185620e8a4e82b7064c0ad4611883e44da1f2c3fb07c90c0620c8d3885230c0414845fd81ea22b22fdc4d9186117ce06e8aae8be30a6412945e588f62912119c1730465178e0418aa882df06740b7406780ce278a2efc42b0ecd177615a896889730aec25c45db94ee2a1c2748a82830313240c045cb80ae3be22e3c0df182916fe0c88ac08163093c05845bb89923b322d9c27d0a9a347a2d3c57b1aa105660ac8bd307a20f341e48bd082b305642d383d707a62f622d3ce9f07b22f320acc1591d41164e8988e7a8aef09fc0fe43db8cea0f6a243c4872216226a2b7c593077a145c0f68536854f164415345698532120c4c0415982b23ab22b3c30f029514d628d855d0a69158e2ca8af90b09158636686cf106d0cce23983328abf021c7b9455980b22e8229ec49b020a234a29cc1fd04fe0d0a27dc30b061a09fc0d744f9876e16741cd44c7865a130e16984a38afa168224ec517113512461098b98891301141d686650131121e2518ee28907077c7cf81e2890318d42ab44579b5e374c1728cfc87ef0c643e043e788321b6a1e1c18b03590e0626984d919e90df62478aac86f716942918eeb003e04ba1a5c5170b1e15da161c2a505850ce65e883fd179d0c0e175830312350cce02c91490771024e049823d136d0c9e00f802f02610c0e48682eb074a244a17fc05920010bce120823d1b850bae485890c852f1e1c41d811b0fa10a460d1827f06d90a363558f1f1f8d0a2e21090a48503042c8a24279854e16fc45042779fbe25d41a14271820e05a212fc051014d085626784db10c6085412f827107c212b456c427189b6085412f84d5095a2b845408ae5204a2b9a12fc4ad1549085626d88311046218c26784d5094211e442888ab10c2111456e8215090d07960e981e4836f074c0db82c8846308c412f8b65040a35ba12fc20f04022d8a118cd5916c208246ab4223808a037c0ba90a302b90886017801d03c1087e115825683ff274447589451a62274a0f8c567201107be4b182d883870c9c52b41bb85520b4c83881db028e00d20dbd0c50a5106060d0889e82cb15ec2c1830a82bf270428d818082b32f4c1ea8bda827f165c77d88a906160e1439f8957135504f615281d50672087471d8177058d047e08d910f08c904562f5811e8223069c27c40f78456155a059c1db025a0b62058c0f300a602a426f8f6080c303ac0304079939624cc1aa83590fd9009625b88948047067c0c2401581da40b2007c48d09223c02006c0551309002e007802501ee) (ReplayFast.packedGroup 6 0x2192091c7410bb6048c54647f18fe220ac12187ae92a72bcc4b0833d12ae257c4a98339078e01145b68b5d17bd258e105845788ae0f541e78e1e88af115c7134961963a2c8c1e38b1e92bf2e2c5cb41b181ca06c24abcba517ae14ec5e7402597b22f845af802516a101c6192864f0b9201c433e80e918de0f2c635491b87aa0f2c6944865864a193c2e488650cfa246a4a9cbe717c214ec5d4491b98720f3c61b45938b26246c89d8bbc929b25345de83cd177125361e88ffc928b43847b882da92670b642c1847683ef3c1c0fb82d321da0b6a490c74905a922ee1d488bb21bd246e89383c7176d245606b8f6692270b4c16a80571d8921de1d4887714cd22f645e82da9223435c5b948a19166144a2b9c3fb080231d2231c57308c5146e28d855d114102866118717014203620f7c1d903dd21e60e98878921b3df4401490b83f6241600f807c91eb07b44cf48f384123602453c2091c91087610e855d114d16a607685a891db1e14757880a91b303b446c48c981da23221f3c0e507cd042e236810a8a5700f42954575810a15d213dc33b04f5054e17e8152827f0cac09f42798b2209e2475c4171925057e2ae815e85070a0c62742f9855228c2049c285012503ae0758e44802b063c00a427384e60be246cc419150923260c78aea917f1abc52948bd80b2403a45cca7113c2053a456c3a9074e2092454c3a9074e28aa2f6c0c90bd9228e0d3908a913f24442c2468590be1f9c1aa880a82b71a140ad41638e2e092462e4117857211540a28163022d226e5648adb163234ba24fc0ed0875047608e8387034e127a229c03108a6234a44bc389034e068c24c489585a60b54442c221144d1cd61568734910716b45404873820a37b2429d0bf10a51eee22a87ba8217042c4e3485383f209cc1294831a17e3f8c2a947bb8b32277a3b3c14d061502563c2882b012a1eda3b1ceeb12a506be019802103c102a600e80a882cb05940d7415b82b62ba20e5c1cb0aa91d8652b81c303c112e606087ba86d712e447a436986d20dac06c4749825a1d2239ec2530e7a095225dc4bb1ef51d2609380348cab041418645dd8bba25f2230c441023619542304505888614147bd47418bb6139c2758a788e7f0954767873d80a6078a39cc31b0f85146628c813d0a4d12ee0ab84ba8e6f1ad436588a686730ce48ad83fb08022c82191c2cb06451c3638687788e6b0c9c16c472d81e602aa2e5d0c5032d006600c85ca8d3b006434e4481803212020f7c01903dd06ee00c81ba8503006414041f1803207c2006c01900191cae00c8e38816b006405a472780322952391c01921390d8e00c83628e3f00644b147198032214a351c0190d451ace00c86b28e2f00647a6471380323b22388c0191dd9036600c80d8806b006401a470d82361f0a384c3ab10251c1605580f30ad9090e64f82430d7d091e0878f1281ef08ac12380f68df318d42c246f185720aac09746ed8352206a31ac0190c691bae00c812912c91ba6082814c8d73259c0a6433986722c7222bc3cb1c41048622b8121153233fa1d6c3910759186e152907c80d737e45f482051c6501a66ad8ddd0a0e376202ec211041636ea013ccbf165e08146584019a22e1c4c35c805d05ba0c4c03580270032432426b83b70e4e1c5c1d3910d2226387a02ec7090e261ae4189805d00d601a41838361209e1c14396870d21923bec25882a50e3e128439387190b16110430d872a8dbf0814681405d80ba0c4c35c45e7820612d40ae42c5a1b20b12067c5e71a4503360c781ac80bb01ac034805d0b4e288c28488f280bb1c4406780cd06ea1c2402e83550dbd0176374912d00b91ba6035876121121cda36fc7630e820c6402e46db840e2dea328c20f173518be2f38d20827b1ad435f86510c5e190409e444b8896113a34bc58506822afa191c05b207d09f62a8855704fa2afa13dc27b06451a3e6e4859f1ba10f7628b83dc8c5b18b447644298852306a0bbc68f02ee05d4652468f801605cc61c4675917a22e427588c8885330640bc8173182d03860708c6101de3162070c0e101c63932121c62f04850dc620e842908463aca0bdc18502f60dc211dc23b187d19ce2008045078e0e4405c8661075d15d60418089184913160428574873b1314215839c8bff021c0428d46815f141c05745ed818e2de41b9409b882e0ff421b8f87013517ae04380830112314a23ec47f08fa397a2f3c5e7090a11f474a45e79d2e11fc74e455f86fe3d1a295c21110c90d2e34b834a87bb1aec33986c70a520f74102853689cb104482f442d81ee10b48324405877a2b2a1c7c38f03120644679438fa27e33ba19ecaed16b2062c59d42298a4208a42a942af84560952148c42d1449093e180905b207902be20b80ed015e3eca0cfc19f067a312a0dcc68f0cea225a0cbc51703a614a20adc4051601048e27384e5150104861718db081cf12e447a806f83a2074c4a64017983a002a008ccd700de266407390491a9603f40428eff05b60b5481582af002239347b090ad1e0e318471f8e0f0372018c00b814b023b068c1c389a2802f0104034823903b6258c1c780170ba627d46c7401185aa0abc0738eff00223c14735401185aa0abc16d8eff19ae01bc4cc80e72092352c008811d18c205dc0ad8e3f152642aa008c2d5055e0b6c77f806f1332))))) (q (q (q (ReplayFast.packedGroup 6 0x96254832d225201c452d80250b320aa40e18a57065a32247f08393091a0c32038c32d225214ec06f882f035e0474196824305aa1bac0e081b30da204a44148ba302320a540128f07039a0de42b5838709be154c0588f9702fe21f40d380711042322425082f880e3178c23c82bb08ae164c0c3807105c602fc325424381be0884196811d105e0b3c0d7871f00a61bec06a814b004a0aac48a83230b060a542be8abf0b021b4478381cd050a0de415d856b09be154c26983f50c6a208440982431a0e0f8440c463588ae164c41e80710c6a1e4237dc71100460e1a368c4dd0239037e417832d004a3b4416985830afa037c48a8386898f33d42b6426584ca08441058db685f3205440e86d1102509965c282031731047619680250b2a3c0c08e82a905f2244c22a84fa823b0cb401285951e0614ec14c8895105e160c15580df122a231a06fc299023a1c4205fc4570b26061c10582e316d602fc132896101be131c7a7463586721f740f6882c8bd71fc437d4545a13e06121fac54500620fd2277c1a1093113b627784ed0e21176e1ac878a83cf079c59345b59d320f54748457187ae2c9a280c1ed0f0d109e5658b2707962b4c005842702ea322a274d12519ba0f2c67144c7884a106c5ec44a3a2122cda233cc99194e336a213cca10796328a13ecb2b04022cb2012c27d004a3dc4870807d00fe3cac839801d01ea109c1c4427d84fa00941b8c4dd05b7137c1d9427d804a137426c84b3065a08d419684c7004a137c26e8119024a04a41c691290ad62e8c2b8815906e10096196802483cf10a4102889a804b251401240b7929a079a012c0b7004a0b6c23884c6804b02dc012847508de08d625182d4804b02dc01284db09aa133c2748d53117244a40d7827d0b42056411a8ecb0246140213ec4cf09b6166c233847113320b542c089af04fa2afc52f83ee8a031eb43ed881311de1de2274ca5b08e23bea234c635171d009605b84d50049061e46e891b030d10ee3248917070908d67b0838c804b009426380b708e20b6a0c3cb351699009689480b7004a168477d857d1aa606bc26d82d5025a0edc0568ba3099e3b2c1fa8159024610ea012d129016e176c2cd84cf004a13c40918187035e136c1fa81e10ec204b40298d53133208d421dc797087615ac29d443b88d210ec2da850114d911a65ce833917ba2fac2988a6a8877082c7158e251c6238b471a8dff072203a447540258b3600940c3c01f1d9e11a481f4025899e06bc2ed84db07ea164c1108379057607843b0801b025a014c45c8d531332115c11a816d00e214ec2b584f1042a10c401281870e2101c622b896300e1009627885eb15e602fc4b0833904ca25fc01280e30876139c274482f96f2321a40bc5ab1045176e02d8473207d0c964b18740863b1c7c4904071864a193c2e4831d00e219f42ed47f18fe22e641eb8e208fe30f641e98b928ca338a471183c71c5d02de3f88735016e0cb4894838d05a63b442b589ad0ca11fc605b832d22520e342b5888513320b5485686518b02154a0f3ce7d22c22efa0ebc1e703ad18d670583cf1c1d18661018b9c817f2f5405f8bdc8bb700fc1718c128ae3154c2aa80910c6914ee196838c816f02dc254c32d128902de19680b68843108488f8b8704123742210ce050ca236e21bbcb871bea0f3c6f8433da28208141ea8de883ef01641dc40b786ee02dc52b8379057612a41c6838705a63b4416d88bd0ad626c40fb819f0232403c010803700a2131c259851109fa135c26683f506e2164c22b85db16d60ce419e4377865a44a205bcf71016d0dc6410881d102e20542b8881284f7207440a881310fe206205bc32d08420b542be8a5b13320e1c0cf838d1ec212a424f80b71146144a05bc2d5071a133426b84fd0ad60e1c13d8295050a296c4b48999225207341bc82bb094214441bb903f064620bc48a818700421fc485983390a760dc405b8796893f12cc2d0442185a20b3c89488948727015c76781e0816f082c05b8d8f1b1a03a420b849e816f039421080b715ee127c6a5437186e235dc6b98d7d185a35e46b6839301ba23aa24fc43d0d163dac2f98b0518bd108607281b10c16183c7b586910be601cc03b8c73007e082c21e8e7286e303940d8860b1ed617cc039803f18910cf6132833d00c617ac1b882e3169e2d445aa8421093d0dc62f58619111231cc1b88a5102ea355230cc063067a099430c8975167a2d645b880e30989186619e8b1516262c4459180ed09890c761058619063a193c2e4867d18a20f5462a497581be3cba132c26504da2eaa4abc95717320f345ca495787a20f64713495392f622a6454820704162eca454cb9b0426381237dc6fb1735217642e88a9146a345a454c2e305be348242ecd091c39213e5cd8e29079e38ba41ec2e305be346c5a4820b0605090e4a78a01048627b229dc4570b2614ec4ab8953107a090c454453b8bb600e401f853a907b2d0c19c82e31411115e22b8b24905f20f442e884f10fe20ba4b8c1d1170120a641483b892d33c1c784838492cf00c4010813092cb395c10486fb9c460f2c714464b863a18643258bab174e3cdc37d453b98a231a429d8c6c895322e4154891284930924254495f842608441058dac90cb08441058d57187a36dc6d98d3f02ea3e323a0cb83170a0f1c5c045db92c6) (q (ReplayFast.packedGroup 6 0x1aec86781ff032e25ca110c0e70f8607663d6881f10461fbc28b8d310b120a9478c413d83a6074449f40e78752117c34c86930d761a7c86780e70a52145c3dc40e781ce074c110894b128501be1898597001e43242d084b102520af42508281106a04fc894826900de04f44d2406f80de1114419413d928226fc4e289c91a621a844a5406f90761fcc41f82a500de3d8a094c2a902523bfc09e81d920690af6189800f2192165c18e86eb0b42128419381db0f2e1e9418483a90a2e0c2c22f82bd0d2623a434f894a864f165c2d09129096212843cb84d90752119434c86bb225623c489988e0863b0c4c2cb85a109621e6a140c7c70636200a134c1d31611076e3cf87cb0636201a0cac1d310ed003e18e831304d2003c77f903503b20c9c41b81db02320aa42cb813d0502065409285a10df2128440d88bb10ad0c9e189800f063a09a477f903503b200940ed82a90b2e0c9c14085a1032a128409286f9148204642d588231176218a193c3130b2e127a18ec00f062609a41548eff063a00cc15485971e0604f2134c00f110a09a2185c5890b1624a2184c7a9060724743ea42218a6625220afca6707ba1a62094c2a90252057c16b822105f725f432490b90616034c0a64129855240d477f8129024a3f844be400f801e0bec332880885f716bc007915484d323043d0880906361f32132c77706361dc20afc327027b04f44bb865512f904f618583091dde1ba2037c5890b162af2007c0251df60c4c2ee800f071a1c0409e8f0302be137c037415f86263bec1c6870109a604f478181df09420dac26f827a827b1374259406f894201bc0ef84d304f501be03781d10406074c4a487d3127e250429a90750d85003e77d85dd11360c4c19a84b30e02077c43a856b060606ec3b18133053a0a544d88597027a003c0b283670e22059c0af848b09f60bec132850f115d057e007847905ba1cdc105826906c207e400f80a5086210a41ef87870f12057c3c541658b2e059418342699ad2371c6fb8dfb1a0217fc0728269083a3d3a007c48f001e22d41b0c2650a0e22ba09ec7830f9a21543da87f7027a215a007c00f03f10cd643a856b052a26c40ef85190c5a1c041898f0305ba0cd426784f1115622d46b48b891b8e37dc6fd8d0103f20394134841d005e13140b68d42866b165c8248361099e0d9c0d288ab1a862e246e38df71be6378419a83cf0fdd146643a83038eda1e3c3c9878d0a321e9a179c3b3060637341798c42858304cc16088b98016005c1208cca8e8332c41098b2a8c5b18b42d5806e8bbb077c77d84a10626177426f84d309ba0ecc1c6856b0e022c2c3a0827b116f074410181d308ae24fa3a0c1df094209ec1b5c62d0b560daa2eec313027e1774781889b052a15ac58581cb0e821c441f483eb09c11d061b38149060d19d61068211165d1776189813f03be3bec2cb84b311360a542b587011616177455f8553099e136c338847109e21cb4824874104ca079c3af88af116a141c33a48b580ba2e223a0c4f10e81226e189838c8e83077c45581bb0eda35a465e81731a851b6e44d86da84f70ecc254874104f522be6ab820b16c11b6e4af86db16ed226e106820304222e320ddc1bb115d21fe1d9875f0bc621fc44d48b1891a3ffa457c78d03a61eaa160cca905822c5a274c2b513b9128e27484a28d7316ac62b43618d723bac0a6413f85620d8409f916880e301c442a48a589623bea371c367070d17762cb857f0b061772221c6b7210d0af622186e30dee0af434c86bb0a510f6e1d383db0d99228e26d83b708ed14660ea85188e83378c6f383cf0e8120f641e88b485f342f417c476794c637da0ddc1d5114906661548029018e17b43b341958b320aa416981d91dfe259c48981bb0c920c320c8c19119e206646a641918322065468c489580322226019914686c708ac734842d212e0d8a09ec13d210d08de11b82928a4b0a8c2924839874e0b0a1d2c82b10720e9440e44a9915a12a2442c313225121fe10183028df7145c37d4879862e21e243ec0ed1efd13160c884c484470624111415f8b12057a41ec3ab074e29d204dc0e3013508de028823688cb119437b867b0f0120be433870b170519c62bf8670902703d412c421f9822015410f423785f2097c0618236827341247c581388fe303544ac4705815643d438247859386374a3b0c08b03091cde5c28b890a0e2d82399c08b084226cc399470f805600b429146ad81821ab2385c867172a08045d847098e6e327a37fcecf207507be0f780348df716440f68a1d1a611bb632286b722551a0634088af088a22c2375c44311991b460fd8d5315f51a062218441116d0c7605982d303b20c72325c78510b6101442246358e161bfc606870e8bc72b4c566800a83e700f40f945b5802e32ba213c4270dfd068e773868103460d121bac34318ba0dd229dcda11b560f545b944a9902a1c2440e43f592ce07da05fc4a907ea02fa254ce8d17860f4474843f587ae0f245e2432391560c8a1f0c9a107c23a3c1e68e8c87c30f241e98e928727035c52c43519eea1262191cbcb1d2e0f3c74d42f9981e094a171ca4712460d441aa89ee84873a645e483cf1d29070e3c181af8b561e2a0c3c6ed0ffd05fe2da8bc8823b129c3f240df9dce3e5c1a240bf97920f2c74a40b19f222bd2038c5ab10c1) (ReplayFast.packedGroup 6 0x383c20d841101b601d421e42778822383c20d842c80eb35c40788b8f1c1e104406d844d01e63804062826304ba38546fe854d00ea0fc40198277078901d60798e0104ba37f41318e1501e22e3c70780a3081a16cc704828100e9115e707841b0822036c810845688bf05d46a24457882217ca226c05f0d161a1c7b58015000601ca218c4111c1e10b606d843c884f0f34705441d9982104e1f58e0c8823383c2348e0b078e43dc7044405872e0eda1dcc04f07ee0ff4706839707710fde5038f711b5d0fae0b881751a8a041c31143e18dd234121dcc3b70ab20fe43b28cc0835320dc0d4877c86ef1a1c6384375a18a3dda1b6c69b08c50c8e12e887c84870394798402b84860c8c01541ff855607fa1b5cf6b0be50d9e386881482ef05dc21040cf819e18ba1b1c4c914c10d8623989c6866b22e42da4327803e409a192c08720290c8e1ec83d11d250c764ab884e863712d4278430d986a003c3ed42c782361814163421b8436269c01288831465005e1948016856f0d64153421b94f6086c0e9890e84370c3410d8a290c3629f210dc30d150229f428b82b714fe157448781d30a4e1c2435a821b0d82146c4fe908d06350ade540831b121e0aec53e875d0382257469886bf0c82220409f89fc838308ac14c85f1055e1cf46bf888900a6070415b8ee1090210b41b19104861b0c34487431b8b5a28ca186c00f062e27f2185c37716060f641e68b8286131ef41fb878e8607003c33f42fb8fd60bce2d587e485c32a5c17082e5188d0b362c28ecf02261c9a165c0e500ed0b06082839b003107667b881d8857b01fc03e80c1003a052a14fc201175d0a0636d892484ff016c02a829284f7308444a415b97762f0425b8b5a816302c40ad8ae484d3399470b820b178509962e58652816b1ac45508aff0169080e20b83fb1db502e605c86690ba240f40e8867283c300fc0398b0501ca35e2058c15b016105460a78151003a32e20dcce6308fa343423d8d0a82ef05dc0dc81e104021c2c23f8b4083c32e0c23f8b3e8373219c10782091c0505fe42c87e506aa20220bbc17708fe33ec36f8b44819f1b3c067412d9512210a065c8f711fd02fe2d7890880572f141e68bc680533afc1ba827f1d81005e2cf8017004a00a458d82d109ba031c064801b00fa00ac0fd80cb011e028414f873309b21582014c017018e2de401280c906da00a40a7802b03f618d42cf8025002e2de401581fb003601f405f812d0e2902fe06380c906da00a40a7801b026218d200bc59f002e0b2c0dc84db017e05fa0dcc017059605fc02d859d200105fe00b8f7102b2078205fcaa115fe16743954017802e02fc87090f70b3e24ca05fc59f004a02fc00b81e1025a41cc26784f106de01e4191412d859a04b40ac84db09f102fe26a8017802e137c1d981d903c2167c0ac401783c200941019073002e01fc79590f700fa0074060816701860db42cf816503720f8200bc20303c202fc2598561004a41cc39a82d903f605fc268862702b210440ee8017109e08862808772817f167c10181e1004a41cc26b83b3017d05fe259856107660dbc03c817e8407167c0f083f521c205620ffc37504ea3b020f0c0251881076e75f8da304a107668708f2b00fe41cc16c80c109a615120cccf2b102601fa05fc36f00f202fa0bbc70b1b9d005e3cb879d0f4a10143b6400f802e003c394401782ee005c0078313004a43245264177802e0c4c094c2a90b2e04a477f812705f640d200bc017001e0c4c894863282cb178c56583c701cf05dc69d8177184e323a056c5e303ba0f24565408d811a0c92016c147005a1a740fc40958b4a1132016c59909d1005e07383132192005c0078632802f059407384d901ce22940078cb70266005c38280950015005e18986e301ce04fc452800f0266005c14a87110ad61cb409a816b0059005e18980e7114a003c65b81330f6e04fc2cb81df071615b40568167029a19c40cc807d1e56007c00b88311dd221fc657419980de1e8a056c1df005e00747f18ee900fa02b436d82c105e5059626b80e6826b0fac0e540e7801e100a046c20308ad017645a805d0c3101be33a8740805b192c40e400f801e0c4c0168029003600ac81a81e10552031c048808b011e165c12a85a100de15ac48b855512de0c3438788b080df00942cb8198805b003c05e801b1d86022c0168029011a165c189806f02ca168425883b9026a039c0ed8185084d039e007806f02ca0c4c2cb85a109621c746e584cd01cd0596037800f184202f400d8ec3011600a40468165026a07643b082650852084459341d9801e00a400d8165026a01bc61080bd1d860324045802d0056023477d84a10772372c0fc88b703b2134c69a886516550766048801b005a0ee4045841304f505961898f03001e076405e80cb0192031c0158597062643a40fc867102ca169c284837283b301bc0078c21017a006c76180cb0192031c015859706263c0c8748dcb03f219c436d8b9f09ba0cd2037c703001f003c26683130b2e003c2d084b1219204a415e806f01ce0764189912903b71ce43ff41d98a86128418983a908be1a6434986bb0d3e44a40ed830303b21f244a587d083b30c6c0cb880c81cf0c4c86485970b4212c409485430942076409f81db0606039c61d41d98a8608840ff83a903b226a20ffc45f0d32))) (q (q (ReplayFast.packedGroup 6 0x345c780f1188e03d47008005000635c40df84111c1e036c060850d00ce05c40ba80f91a8a38341118c4b082e026c19883410002001c0f58dfc80cf00345c780f1188e00140018d71037e383c355860f0d2207cc03383971c1638341fe88d883e7383c6b88005000606fc35586090ba214340068b8f01e2311c07a8e0101b63cd404c828b07fa0e5c70641bf831a062c703814182a63412033c0f1188e00142be8583017a010c0208daf1982042403340f982f203e2006cd71058234140c5806d00be001470780db1c16106414880f300aa38040a08f6b0dae37f40e481bf011202147068d45022600320dfc06d1ae2382c14880f31c02017c1608d050316383c20c805502823dac00182fd1c0e01842a48e14828301b400284111c1e036c03981f3007606fc0a042fd80da35c4705829101e638047078419058234140c5805f00060dfc0758607036213f425c42c1800600140878dec8517001406180bd0472090411e8daf1bfa06fc02d86a3045d097625a828a844700142c0857d0b06030c11c823d04b9000e7078479000638241118b8f160a170c33383011c150a2e5a38e0c8447382c0018e0901e2311c0228e0f080211e418086690cf2174411140039c1e01d4001425d8d2e37f2001ce0f0006384487b8b8f017635c2001c003094200142be8583093600142be858305fa043c4694003800635c20a0c1e3059e3302001ce070006044687b8b8e800706340018c47010611e400284111c1e036c02f80390176384428680a30b72170c2e485ef0cee183413383530b8e3fa40a08d4502e234141a090488007104470780db01e203cc5c78e011ae20dfc0c680bb1c22028c001837681770a2c70540a38a1a3f2c2dc40059c1e001403ac4191c1500160028e1101462e3c6b88e0f0a1a323405d8479071e38246b880a3171e01d470780bd007600f46608daf1c160f9c682849509260b0205dce0f1c16106412e8c47000a38440518b8f1ae203cc7008075082202ec2dc800306ee0444703437780be03ac1bb40bb9c1e097462380051c2235c428680f31c0201d406d85c90c1a044405d8e068223031445984cd02210e3e12e8c47015e01d2138c4171c1909766b880a3171e00e40028e1100ea1044707850d0b7217142e485cd0ba2183434885c71a8a0974704827107f20ff41d742718822383c06d80c10eca026421b8cc1082e104a12ec0a3171e00147088039082216e42e686910b8a1744707850d00ea0304200899b04061d9420e40f987d63302051ce0b01e2311c6b880051c2201d470780bd01463824027825d07f20ff47068397073a18ec55b8363096a35140ba818904e2057407c81030df2341424a8dec84e31804348861c84bb383c20c8d7101e2311c0028e1100ea104406088d90d161a247ae86790ba21d94660822300120efc23c847f07c1088e0788c471ae21d9466080db0182026412e817102ea12d4098c2711a89028e6b880f1188e104470780db0802011446c868b0d123d7433185d114860eb449880991a0a116466081711851001603a8e0b0146311c1f1838f1c12383c20080f51c0210440028e150c2a1a242e883f6800b01947078419080204c4703841101b6001467a88b309fa11e421b84f5060104c66b880f51c02020c07585cf07ed00167078401072210640328411096a04c46a284c91c1a188423c80048263011470784011ae203d4700841101b605d430982230912098407c80fd08b2381c6608381009604c21c7d0f707c500166b88e0f0832104406d80c1097222cc27e84b5086e1a242fc86790ba209743088765000a383466084c907d621cc6a2838f02b90f8e0518e0b00ea35c4148cc47171e383c20c841101b609dc305868b192e382414884370b8e0fe41fe83c59a8a0ebe55d8e0c8523143c707425d81b603043b280990c221072051ce0b00ea104470780db01e203cc5c780af1c12015412e81f300e600ec66084730766028c414425d9c1e01d470580af1c12106420880db0b8617343488439087a0fe412e428b88f2123c1f38d0484bb13f433380550822101470684b908f228f20dec34d06fe03ac1c5874a815f03c45c78e0b0822036c01f80730b8617347b586911c1e199c18084791ae203cc700841900ca104406d8a65087a383427e81811a8a02140c480610dae385451f8dfc80eb01d47078e130a0e35c203ace131c1601d46238d7101060194707841b0822036c0c780af002a3d7c3438277086e2e3c1fc83fd08023834704804f080902be0578e0f0836104422b8b8f01ea3804130825d1c0e37f4218868b0d123d7433c85d1037a38341ca83fd147a0a2c1f184851a8a12d4682833f02dd06f670780db018615341488a071b5e06f468f83c504720cfc22f809c85230fe42008291072e3822057ce15015e380407a8b8f1ae2104470786f304ee1a2a1b5c4b51f0909de208836a815f020c0328e0f0822098c43e8d7080eb382c0328e130822383c0798e011ae201d47068089015e3854131887c815f38341ca8d7101e638040788b8f00ca383c70984110ab602bc13b8e08815f106c01f820307f63ee43458689015e083c331867904ba0ebc38483e484ef38340448d7101e638040328e0f082209dc1918dfc84ef015407980f11c1e09dc0f9824d174507ce5c7828103e636ba03ac07504ef1734348827680eb) (ReplayFast.packedGroup 6 0x1de20c80768073382c707800d1982010420c80391c1201de20083c7000d00e604c8e0f01c600346608041171e3e3470484690be601dc2e185cd07f20ff42fb86911c1a00e47058419087a13f404d8e1303022adc6a284b5046635c204dc6f31ae1025e000809a8073383c08880e3012e382c20c800d198201041cb847900e6170c2e686670d220efc009809d1a0a123c7098d71001a33040bc8507007102763358ed3083216fc1d18d451c263f141b1409b881a256c82f40998002020204bd0f708d1021e2f286d31f8d01d60068cc1034a06846828d711a8a05cc1e14043960a3ed4101400d9c16002426b8001010e097c6238e0f013638440218e090792021c00484fd0002106400680e3013210dc5c7868b0d8a3d745218d048087026c0048e0b00ea010c70684bf0a2501d6705809b1c220f3470740438002010c20f80870002139462385f30b9a1a44707800909fa03a404b8075086d025e0438e0f0002097c04d8e11001213f407483d9012d026e00080091eae2e3c7058e0f08d2106404c8e0908e6135c04c8e0901d2021c00484fd0002417c1da8c47072e17cc70685cd07fa3bda04cc087001213f40068b051f6a3b6a04bc3f9081a09c421b403981ba17cc01c85c91c261834066408789b2002203bc5f301ba3e4a03ac3fd188d00e607680390be617142e485d10c1a026485385c707f20f12033c18f01da1a2c346844d1ed618342f98077158a06c462382891b5e3d847004061800201841308e150e26381a006c00107f2100412f8c46801335c40048e09001a0054707400d801a019c01281870ef1019e0068067026500360008f57171e002470481711c1e060c7c68c468013003403380090ac23842006c00900ce12ca004d0e1171e383c0048e0b079e35c405d8e130a0e206a004c4791c16384403a8b8f001a0fe47078d7108320f4446c868b1eba3dac1df80090b71003670583d100ce00041da83971c1a003451e8c470cda417c0be860d1ae205c46a281890d56383a03ac05900023b0a033ce0f08e2384403a881b1c1e11c40338e1080eb00041e983d91c122e3c02c8ec280cf14346b840439eae2e3a00ac3c71c1500361e88b070be5001e0718c85013100162008488800701fc000c001188e03c45c780f31c02000c7098d711c1e10440038dfd000a093414082cb1e4e1732003c05f010e0c8a002c001188e03c45c7805f01e638040018e131ae2063c7078507083600142c0857d0b06036c06181c9045e1a5c19d8d451c0e02141bf8ab28003000c7098d711c1e141c20d841101b6020c03384370d121a1c34685d10c1a001c46480990002010c01c80151b5e2e3c7ee8e01050e0272003c00d198235c400380c102e205d409840679c1e10040338e08801b383c0018e131ae2141c20d841101b601040bc800d1c12019c31c809880cf001c70780c507f20ff47c28e0c800f001c0338d4500ea311c0ba8d7080eb000c002858300ce134426784cb1a8a001c0b880bd1ae205cc660810900a22bf409b82cf05561c7c15683ed046d019e00381711c1e000c709841b000a0304089819f02ce381c1a0819b1bfa019c62380f101e62e3c7008d710c2e141c1bf860d0361019e002800702e2067c70381130182059c1a08dfd0006384c0cd8e0f0836036c0338e0101ea2e3c02f82771c81019e002800702e2044c0608167068237f4043819f1c0e099c0018e1303360a1411e8067171e35c40bc80751981019e70780031c26106c00285810afa160c20880db00da017c01c8f1d069e16f41408e0d08020b347044007800e35c2006c4010c72266a003c0031c26063c707850701b606b40018e131c1e1044793860e800700142088e0f01b6000c6b881bf000e38240338b8f03c200fc2e185c50b9217dc2e8860d001a351404b899b035606b462384fd01e61ab470084b506fe057470381030281025e04b8c47000e02bc704400d800e38242088067171e07842e1865f001a001470780c1022605a47a9825c812f001c704841100ce2e3c0f085c30cbe00346b880051c1e03040ba80f91a8a38340898169096a2d1a033c00d1ae2001406080f1188e019c0ba81791a8a3304625807580961bc2033c0071c12383c0788c47001a00140018d71037e266c2e785f700ce054c0cf88b31a0a179c6a240679c1e03c462380071c12266c2ea860d01ea380400280031ae206fc06d8fdb1c0d00360038e091ae210447078171001a351403380f501e2380462380450802266c26f85d90d22185470a83811c0e0e2c1bf82610e9a01d43094067801a35140b880071c1200140018d71037e104470780db171e078401f8f8d0b8617240d58c470bee183407981ad1c0213f41bf86ad1c0e12d40a9815d02063412006c171000e3824707800d171e3e340578c46801b05c40038e091ae2104470780db01ea03c47008c470802266c11185d70bb218dc34886151c2a0e04703837f051d001e00280031ae206fc2088e0f01b600345c780f501e2013c7008c470106001c7088e0b00ca1064033809b21c233040c280410446025c2e781bd0cee381c13183811c29026e6b8800d171e013c0788c47000e384403380f51c02000c00284111c1e036c06080c30136054c0cf8d051a8a3e541dc409b9c0235c4703838b1131019e00280c102e205d40bc8d451982411c2399042800f)) (q (ReplayFast.packedGroup 6 0x7b43df87d30a6e133426c81c10ee211943d583cd081101d6534838880e71bdc250851280df0d9c14b83bd146d019e40185ad107d01861b2838880af229c5da40499276239446b81d511f900160dd8004808f16ac3f5400d801e0032021c051020e05f409740418b561f3201dc5ab0fa9004e18980470076004c02081250f22015c42e40418076004c1898041008e032c0248bc9152a010a024c03b008e012449b87948093011c1898041019600ec15d80131c3a36640248c650cfa1724327806110ba0c82030c313019600ec63290491a9e21c4644823913464012024cf610b46377c11c81d70a55011e009803b0092011c020807880af32240a74049809601ec02483130076004c54a885d0e8e27e43a2804113d60aec02b835b06ba01847028e2f01de3c6c20c8e2880c31d1c3a282bb040e361473080ed1e36106472e40579c3a081c72a404980760c4c49c8f79008200ec0098079008f38741058bc8808300ec1898ec11da2266402b8041045a0922020c03b008239540098e0504d60b7c19882bb126e36140c6804906bd0106189899906620aec01d8013126e011c0208953040e2a546bd885d20a6012632b864d063d011e1898013007624dc4cc82ab1c3a3f9406f8d20808721743c840418626266401d8d3d002623e442e819d1912401201dc313119e0dbc0068ed10072266402b80131d8622a4568403983ea07fa009c3130072004c00640398626354c2618d531b4600e475f804112da094c01d40418072032c0fd8ebf038a0d0a01dc8d511ae0c5446d40399b4600e410982111aa6374201cc90b176608346a98b8680270dbc7848ed0801b19fc18440079ee20662002c7b70f9e073c3d1400380de32cc666820f166100066b88001000e063c707801301da141c62380391c1200141fc905f02e206b4001860a800b0014001c013188e000c795846880073dac70780ed001a33040018901171d00160038e0f0a0e03b40028e0d0d163b1a01cc013188e001c7078507000a38340218046800f00147068007082e383a003c0071c2200346608e0f0a1a00e45c7803b191900e60098038800f001c009803908d1005637780eb0c61001e0068cc11c2601245c7803b01ca01cc2e686910b8617dc2f78f6b002a00147068e0b083e01940448e0f0026311c02a80071a0a03ec0c58f510cee01040d081a71a8a381c1ab8fea800f384c00a8013188e01540458e0f000e086c70580051c1a107c1ca800d198201245c7803b01ca01cc2e186670782163c2e686911ed601942508089000206940208189037e06346a28e07021a425438983051c2a0e6c2978035036616c407f81010d4a111a020c08b000a383420f80650112000433b825b00c20364700842f1c2a0c946fe80410871012604c8014808f3cac5c74015800a38340038e09008e00543448e0f01da2992023ce09000a3834705841f001a330427e8e0f01da0fec0218437171e1a242e8876500733cac6234015800a3834707867906362d1a003ce0b000a38340068cc108f2123c51e80471a0900160068cc11ae2001c0028c46800f103c6b880391c12383c07680070856019a003ce0f1ae200e47048007001a3304043801508f2123c7058d0508320f1c80580479daa260a00ace0b010e001c2888015171e276411c8c6702e20124707841900ca021c6b880ed001a33040c08d45010a03f40c484d309e60fcc0d38e071a2637f42a690b11c2a3804137855e802b383c20c80391c120e440328015010e138c6b880ed001a330402383df160a1a9c2e186670bee0c042c7807509fa06046a2808501fa06240b985e902ba3fac2d88ebb088a0a9428e8ef080eb383c01c8e09160a1724306841900ca021c6b880ed01220034660800100ea036412d80970286351204bc085031205cc12140879ae2383c07680391c12019e709818f0a0e021c0d6817118ce2e3c1ea80670de5021e01c8e090c163dac5828003171d005601c80151c1101061fc90b08073003466080970072311a003c041188e001c024809d1c2638440068cc10002382c23d8087014e0fe42068e0f1c120c043308930810f02747098e111c160034660809b1a8a03f40208c4702e2021c04b8e08800f02740038e12813b0274020840f188d02760068cc1097e3824215809b1a8a01046238e11013a008402483ef171e12d41eb86251ae1027625f8e090082311c00080a702e235c40068cc11c22026c6a280fd03120a34707409b8082311c048800d0002026c709842b0992068406c809d02e23d4c0b5802f003a00c40898999014a16ec734822504ea1cf204ece0f1c220104623809b1c2610ac26490f31c120034660845d008e02746828d710a1a16a204ec09b1c260684264842b01220004086816f203e0ac41b4830e8137383c70884ff013635c40c780ed035a183c34884270de5026e0208c471c1e001c70884ff083605c463383f9081a38241e9809b086e1a2c7ae85e51c15026e70780ed1ae101060068cc1007300146b84013801a3304002c1790009001e708800d19822e3c01d8f891c1d001670780e3001a330402080391c22001c70483d308ba266c00285d300260452003c0391c22383c0068cc10082382c1e68419000e0ff470683971ae210640068cc100820f3400383fd1c1a0fe4071850d0c3a1a3430681ad0b8e063c6a283631c25) (ReplayFast.packedGroup 6 0x134c26e83b3093201dc44b80a99eea15b204cc4d909a6131c1c4407780060cb41898efb050a0a646d181df015e001407885eb013201dc1eb83d91bcd02367738f29029602a40c24023811a23442fd80870b2a000c77d80db005e00740b080230d661c8c08b8383020b0a0c2b640db89b2134c2ca8efb11a615fc06d85510ad6225c0a5835081b7165446985830afe158c2ef87f0811b17ec26c84d3010e1654001832d1df60a640e08897011a052c24c8f751c310236017801d1dd61c8a043c5951df6114a038c0710436137426c85611df61c0487b8f2b000e02ec870807d1ee215dc00f8651030a07b484889b312a101c610d837102b10176001832d0075008e082914b123d002677d8f2b000e02ec03f90e100fa008c062818509a6007c00e80211dce42440bd83ef2296155a001c0250076017415d85a10af6322477d80d9000601c42b08477099e049426e86e509e204540048123011a02da038c00300e203640e9805d0576021c26c84d52252049409981df196632d459583d70619000e03880d903a60aec00180871df6036c26c84d5225204cc0ef8cba81b7044c17d407383da0c5c000405d80ba01c640e8c891df6000c89488450576077c1de87e70f46001418b8dd680bb44a477d80030a2e017409682bb03be01241d08529010e1afc320830b061a0b2202ec0730546000c28b83a1010e4482001c00300e1002602e8009015737741028bc08007135489484d7024a037c15d84d90266077c0438efb0766036c00180ab0a26133437a84671059000e2d090d1024a021c2bc80030ad6144c2a88387034e10ac38c40038006036206dc0c3053a07f406d41258e020e32043c087024a16842be811905aa0a5c26c8070810f049404385a10afa046416a84db007620b43d2881f012e216a096d045071904962d0857d02320b5401d80871df603640f68317000204562bb8da30709044e0f6831703a600046a98dda810f04542d0857d02320b542c38c891df6021c4c6899311ca26244c883bd022604944c541138b4215f416a84d50081021e6448efb010e135426d87e50fd21f843f380af07b61f72043cefb0fbe16842be811905aa161c6448efb02260ecc3f0811b022a16842c38efb010e224426c82f2810f046c0438887103a27ec26c8517090e27fa043c11b010e223c26c85ab1431021e25283bd0882145c04383a911f60f7473a82bf0db9044e08d84df10d222444458113110e0ef4092c4a50752057a08ac5a10afa046416a8c891df628545108995140a287c08a8a110236021c44984df1415045626a84db0fca0f6c50541139322046c44741119aa60a644b28b5317d212145ed4027804e09f41078209195904368568b0d0491042608482070981042624880008207112429e4101846205dc09640e38a76038c5b840e989b602d483740e387ae367a06ec0dd01d2038c58a40dd96e2037461c40ff8352200a07ec86b086a21b207ccbe321c2454207ac2a31edd03c607887ed0b5a1ff2078c0d90ff21fec3fe85ab0fee02bc012803b01e2074c3f9908710ee1afc3fa8641219221e419587d681e31fe401d87fd0b5616b43fb87ed114a1f5c3fd80d90a2e21e40e990c680e70c5c06c400d815e003415d84d709b2135426688ad0f5e32a43d887b3139e1a6435d86cd0f71003615d8073062644a4006407389aa136406c80af03a6135c1d988ad057604cc0398cd3196a167c7b88cdf16660f6466e407380e60aec48685ad18ad01ce26b80af01ea03640e984cd115a03e407887890ef61e0464f85c10d7a138c34d807281f322b40e988250586025c3f9813f0fbd03d606c81d31b960aec26b81c1115a03bc07882c30fe503c608d80cc81df0b0c3ba40cd83a60b240db836d0c7d02be38a80ef1042207441185ad0b561ffc40d802509b200ec05787ad09aa135c26681c1061a20541b384a9103214143f740af904616b43ff8025007616ac40d881d03aa02bc3ed80f121920c4c066881e81e3208c2d5881b09aa208c40f821b0b5a1ffc012803b015e1f6c15185ab1036136440e881506ce11041a540af904616b43ff85ab103613643bc8025007604fc1958efb114a1fbc86484a1102a0a9405740ef904630ec40e80d9004a00ec0e98817103603bc3f7813f09b213543ed8779102a0a8c16340ef903a0364012803b03a60c3432e40ed83a614b2075c421105e0f445c8829f16fd036e14080d98f4a036425080ed0b420c4c07787a301b60bac3cd879901d600ec28b849d0d6a1af435f869b0c820b1422d85b70f223bec56840ed81de1e8c06d82eb0f3603ac01d85870b2a165c3d2879d0f22145c220852481b31ea406c87a901e203ac0768c9081e303bc3cc87a30f4a145c36a80db0f3503b62d580ec81df1ea42d584d70f4103b626c87a081d7009456840df804a00ea06dc7a901b313544dd40cd90f62202065cd5303b501de0f4833c808b011403b40bb8e020e22057c461043502761958f02813711bc1d9405f80be0d3a04cc2191eed025e1d381d322ca21e2048c3290b2e0aa417f905705ad01ee0e9844280771f5401d84d7008100ee01d87c70faa1f143e787d100f61f243e1808794ce442c366403b807613543e6407b80821f3c3e186cd0d7a1a6c34186b50d82190c2c485170f8e0eac38390c9095e0c4c3c785ad0f823bec3de82b70a36)))) (q (q (ReplayFast.packedGroup 6 0xde487b807d21c23dc42b080af003e07ec328803d130200140298df11bd231140b88044807b1c04795806d01f231e46fa8e611b5605e47a5402b801600f4035400b89ba002c7b8800b00060cb401e807700b622241db400b80060cb403d84cf00c2036400484791df60de400588ab005629c4870805d1a0237e46f58d69171203940c5803f07ae028c6fb402b899e11e445584770ed200ac02ec03b03a6100a015cd011bf211fc6f9400b9df6002c6d190f700f6133c03080d9001211e477d805d115602bc01584a710aa0ef40f68e2a801743dc001807b099e01d404c859d1df6000c004847900c200f406c832d149207f42bb800b0216030c06980cf02d6417c45580f10372021c593820f0851026603a90f701b205dc0044075801211e477d8074811f140c3b3407b80c2002423c84cf09e1018626a806080d70ecc03b4061807a0ecc0048479015e056403f84cd1141014e63f89d7052e32dc0f68d94807b000c196803b09ae014c26f803d09b60364004847900060cb477d856100c201ac03d8cbb052e089c1b3407b839e32a4667820f04022ce44858cc880d7014c004847909b615840308efb1b461c04004847909a213c402e406180060cb40ef405380a6136c7b88003001211e477d832d1afe053c44485470ac2134406c84f1022202ba029c4d109be00f426d800908f213c4029405d81b2002423c88ab00d5014e06c800908f2000c1968efb00a632dc4eb805d223a0a5a02ec479088a19ec340405380a6074c058856119d5014e0048479115632f201ec4db00060cb426f813280570474057400980120362013c4490152234a011c459004600ec0e9882a80470ce4102803d0046009c25585b8804f35cc61683ff1aed008e71185731c5d002e75f82ef0a7100260048003065a3bec015800b0232008c0138f7100a6017402d856903bd014e0138003065a014c03088891ac10186001832d004e3dc401181191df60176837829706ce275c0f685ea804f009c14c806102323bec02e807b20de139406080a9029501ee02e8003065a3bec14b89d70276000c196831303da0e241a6803b00f60b9a02ec003065a165402e82971df600ec4bc8591054607b41898389069a0ba403dc64500f632da013c00300c204641968efb004e41bc26d90d480c31654001832d1df62604047800300c2046438080231df63b9c0f38981065a1d7c0528d75203e091404c40a5823241bc04cc30b06cd01864c0859500060cb477d8061011f0174013cca90076009c31e853f12f1018600180d51df6000c19685950046018404c8ee7011e0464017801d0062043c08b858d117e041439140998232026400e80a900fa32a41b38421105e0f441e48cb71aea25c204ccee702963c4c06080af01e201fc0f3808701d50186001832d06263bec0308ee7013203c406a8119015232a4052803a81531154018801d114502661a48247068d01862ca8003065a0c4c02e8ca9007602940788061054202641cf40618b2a01841a4914b0b0a114422740a592d6026631e80278d76009a02ec4490935009e14b8d31196d008e001832d06263bec5378ebf05de07ec2bb8d5303fa368c00f802f038e0d0c06180d30046052c0658f5518ae0a5c65485531f0600ec2a080f0801700ac2ca800900060cb41898efb00163afc17781fb0aee354c0fe8da3003e00bc19383430186034c0a5849b093210fc22884e30046032c19a803b01e21dbc25d87b28047094c052400b805616540048003065a3bec005805d0152008c05d85950b06112482b8efb00060cb42ca805d0159008e0118efb00061654196805d0152009c07982990e7601da011cefb00060cb42ca805d0152114c04c8383004603a414c82950ad603d4017801d08aa297406d88a3092e22fc0a2852309da26b43888555026a0fa427040f591a603d4228822103ce421427740f591a6114422781e7044103a6001832d125d036e22a889e81333bec001832d0b2a0174054802700060cb42ca8efb00ba114c001832d0b2a3bec0ef8d7f01d209547d58547215e02bc04c822081ab3c4c1c440bb9afe234a056c4a3015d02a687b8f2b00fe01f4060801d11a6114422780af015a088204cc5e30ae20772043c5db0ee5002e0158009010e002a046c3d9015d021e00190f70b2a0cb477d805d165a3324662807187a202ba005c00b0bd602ba02ec1030265002e3808f2b21c23dc465f800b00ba0904656402b9df6000c18987e1108e1644196803b03da00ac07a808d0436021c2f590e100e102361a687e11d7e0bbc42483430119021e0018313065a00ec77d87e10056326c31e86bb108e0e840cb88448057211c77d80030fc207b4004877f065a00ec10d8119023620cc0438efb00061f8410d831d1d7e0bbc2bb8849068600ac046c35901e1021e87b8f2b00fe11dc060844b02c901c66638cc907a6330a004c003065a3bec0048071139a284c26f8aa30436025c571407189be13741d98071017601de0ac80ae80e3000c1c180a90132126202eccc7001633141278cc280471abc398400980ba137c03880870b2a13741d98003065a3bec26984d90012008c03b80a905320a7414a856b011a056406a8145103a0fbc469813d210e072c21f86b5223a1b2c502894f140608744f640a99df613642698595112e052c22a80a9092d01de01184d90012) (q (ReplayFast.packedGroup 6 0x6bc06b4097800615f42ce809700760c0c015405980b201da04ac4db076e2a840a780610b2e025417885a081af227443688c304ca231201ac0350bc1034e0698efc81a31bb406440cb8b3e049204fc0f502b6039473f8d49096e39e202ec05d176e0394738405d815e038c5dc4045808a334a013ca0f0aca1abc0f88717055e08ac1a182b9068e03dc060809f156a032c3514009895a00242ca8103095a1654004802680670774593808d01cd00260308f03095a029426e84d50b320024224803300ba1eec24b849b034a0bd455a834501ae10ac06840d781a2035c2b281ca806712b42248f03006601762c0805c806700cc25684dd0b3211242c28523012b0e6c04a4033895a1374224801f00660c9c45140f581ea3a02029c4a90749011659880e919a9010e02984d9008a135c012808b196e00140ef83b3008612a46ea40f59d0e12dc6a540f38b5a2182057c3c7015d03be21980ae81d70f3405740e9879602ba072c3cf015d038e1ea80ae81bb0f5c05740db879202ba06ac3bd015d034625a84f6819f12d40b64037899600da065c3ed006d032600982a6818f004c6ce40bd8026085a044c399011102ee009827880af004c02b40b780261e12059c0130d5101ee3478dd7196633f46ad8ddd084a03ec242807a816311ac1cd903a815b362c2cf8da4815316bc48640a78b5e2012018c33f229d00be75f81fb0aee27ca016c02f003a00c401640a5899e00da051cda71d61025e05981ee811311b40fb405f9ad234b425b8d6280bb166432c8584808f134401b4041907a02ba01bc08900ba00944288041006e017402380af00be285c57480971255017626c805c808f209c26f805c806f022406f8037011204fc0784037909a017404484df0656003c057803712320e9c16181cd080e17c40238980806f028c00780368147017426f8089027e018400780af15e2274c517892d154e074c41c405d80ba022204ec3a9015d02660e980d880bb017404e80af000612c4250813f001e026401d884d01e220d408f8780813b026401d800300ba12bc420800300ba128404e87810fc60a8c230884d03aa003204ec00300ba12c441a405d80ba214204cc025011302244284093906e41343e6409187a602ba01ec9b7007a08ec62c408b80260362044c5ad100d021e40685af10a902164798b668107239c47a8986806b079c5658b2703ba0f443cb4015806a005203dc0350be901d601a8f6480c302bc1948061001e164c7b8903480c30ca40488f030251011e125838c8027011c01280610632202c1898811015e01d400985a1095e19ba03ac80d100a15bc36186b70d2a1b34533880109b6200a009c06106320c4c023800f015e15f42ca859b05aa201400988df094e1354404403986de233c01c406b9da20434760406180ea01ac27e8061007501d603a8025001e31ea023c047007501ae0358075801e1faa035c5ab001e1f92023c061062e003c023406186060c5c00787e500060c5c0078313219212c43f087df0fb606543f3405f8b56214202ec5ab1095014e021912880a3000c30140458962000a021c59f000500fe2468768807b26dc049823f1b9100de0e9837520d500d63978035007a00dc2d68754807b00f401b804300a216b401b80850112020c3ab803f0089014601b85ad09ae1d3a022c03709aa1d42021c5ad0ea500f60218037099a00f2021c5ad006e13343ac8754807f12f41d5907a807b1d643b54037806e136401b8025007a00ec00184a1099a1bf48198720807b00dc00184b10e3500de39280358b561cba014c2ab005100ae05b80ae80471cfc12940098056008c00485990892136c26e90e50736148c37f801f05f100ae256802300121374837908f06f64392011c4db00560ad415982b105520024256802321f241ba015c4cf09ba135401582b3056a00dc045803507621124053846f0b323b5c24b40378566002415882930552078c015c2b30562002413f402389ba09fc8378edd046d00260048599089212b432c8f0280333cac4098ec28017164c0574009895a027400584d521ca147c2908009001e0b7411c84dd20de133c26d83a10032051c0a4908520da251c6118035006e0154027825904ae152c2a7871710a610547c78023189a23b401d81e703a603ba011c0dd0086008c01581e7007a2c545b18b5916d22dbc031819304d60ff42de403d840a35ec61683d90dcd00ae3cb803d07b2077407e40239af22dc407389bd187100668a590e4801712b4015859900124394290851f0032002c08c8515001e112411c827b10a6308c37c803700b2012c02884d50256095c09c854b0a9e3c0c8a58f9d007e008c47681e50075008e021802316e208146bc402389b611e402285eb004501160318205162a2dd45ac833916d209b40c98b5c808734b46ae8c2b16c2358c6ab8d65032609ac02f403f8aea313401f8d2d1aba359c5b08d631aae357c6b58d65032609ac1eb84231e3900fe06e82dd007a1e5c29d83d901c500f65b18b7516de2d645b481b508463aaa015c0190b320024224827b18461be40288980803343940a384712295002e22489b920da08ac08380430032095a004c1550892240c28f8521055202cc093874901a202f406380c91846372c2f690e705a2159c83840039df6002423c800300560544795806d0016018406c832d0626) (ReplayFast.packedGroup 6 0x6e795804d1fba120a001c0590022000c004808b00363cac870870100fe43dc7b8807d014a038406180c1018a00740298ab50cb607f44aa8191016e0004446804300c603bc86d806904d60804002823900e9006e00880150006022c00d80c303fa00040608059001212e405b804500aa036411081cd03be019414d8027010a015c36c802b0429011600a808b0089006e00a80030116006c022c4730015006e0018009002a022c02c80d9009e0004110805509b60294237910100360c6c022805102f2318a032c011007603c403c80a90dc233440b98d8680ab000c045804f0002016400480550149013e00a800300b20364008803b0116002425085771b4607f46a9803104b6034c07381d300f5000e0458002807b00040f680150242010c17282e110de02e4688400380b200440328003052e275c02781ed000200f4009c5771b46354c018400380ca00440998c9d01ae000c009803a80cb00440998c91019a327202cc08b002a012e258801109b2012c62b803b0b5a037a01ecf2b00223afc7b885fd007a0944654404b8022005425884d902660164008801509621364099804a809f315c4eb835501be00ea021ce65015e399a00ac08b002900ae05f80f4802b0054029802b01d60244738402ba1ee00aa00ac0110b42165c07d8e4f0ada29bc0298e7d0832010c03280af1cea02040278077016e078c6c88e6d0166005207dc0530086411473a80af1cf902ae15880aa808703ec0218e7c81f703ac0728bbe80ef241400c8c3300ed03766fa80711bdd033e0308021006a033c03c8e8e819f018401080a9019e3a6406e8bc6819f032c04e80ce81f3014c2cf8df48007000c07f40838006020a07bc003119503d6001817e81cf000c34240e380060e4a06fc0031219035e00188ec819f000c3154079800601e2066c0031899032e00182e2817f000c54540b78006233a05ac0030e8502c60018804815b000c40140ab80060dca054c00306dd029e001880a8147000c3bb40978006202204ac003101d024e0018810811f000c473408980062672043c003101901be00187d880d7000c1974067800624f202fc003132d00ce001803280a7022c029405b800619ba029c0531d0a39ec03880db177a43dc739405380a6136402990c900be016c66b801100de39ea029c0530006016c66b801100be024c054803a80a7014c02f82da80a7017c73984df00a5017e0018e7b0962017c06a808680bf000c00480a71085016e008833321c2002a028c4a10b3e02b448880e91b11005e00b8010808702345dc40338b5a238a012c0670007000c2cf80330006009423c805b008612ca025c04b19ad00960198051004a20ca028c0d90066037c00180250966010c0098844804b00940198051000612bc02d86b90125016e0018025011601440198133094245440288025006604cc045804b00b343dc6698cd7015e3352009c013013a033202ac31b01b2006c055405189be00cc1d9802500a6036404580511baa44a40024051804a022c7b881df08762edc14c913880972cc40728cd48067000c23780030196000c2cf803280230184008804b004a16ac00980be8023012c00980250022241c0088934809700e401a8e67006a00e40148bb501ca39aa01ac0250069006e00d892710b1006e275801a8023004401cc02500c2008403c4011804a0184008803580420dba008c061006a00e47838fdd009612c40458bb501b20144167801101ca399a028c59b176a415c13480e31cd5012e0458bb51cda01c47334039806a03640098d5300023dc402b403580c200947688079004a00a40308ed106de1b4405b80d88063004c5da8dd3041e3922014c9451e560184012802106de005c7b881d921c201f403f87010b2a007406180c102ce0b642c18259157e01e460f89b50edd008601080290556167c16989990b3600c4019c08b001500a6155802500c2068c014859d002e002424d8033004201da019c2ab0112415c8394029933200a400c82db07e900a6019802500c200a40458001004203644a9803504122edc0488108806b2eb406e8e4a80670aac169802500c200e4035403188e6415a010d0e11ee241ca00dc4e71085006600d80190095006e00c847709ba135426d807718ce01fc060844b003602c200cc0190006137426a80a509b6002486a846b08ea2a8457f80310b3a02d400b80210b02014401990f70a12033c01a402188ea11ac018859d0736228c027801909ba000c00484db016a2bfc86a84d5014a00cc01089ab0069008600b8aa1000a0082019c2731fc615b2010c00301b20c6c86a805913460eec55a836b006600843c14031a1ee016a00cc05508ea00c411a80188037178c0ee80db1595006626d846b15fe006c0f1803108d6006c00c805b811600aa018c4db154211ac00d8aff0012137404a84d50b3a02d4003885301b201645a5803080b3000c0804055800e01da025d0e100ed006e00d847700960162010c05f011e028c6fc84b71a81006e02d805504b2013c00d801d0042007c26d8475012e168413980308163000c2f04031801211d426e84d5006226ac01981c28063000c2d08009002e0cbc26e84d5014a0c6c23a83a1007600c415882ed019e03c401980d70f1618a43bb40318012168400b84750006137426a803b065e095c1d080b10622087c01880f10066))) (q (q (ReplayFast.packedGroup 4 0x29c078809d01a1001e2d680070aba1f4c2ad8089016a0b742c4808f010600540338229002207ec054803300be032400186471c3a1b1c66c80eb1c35005616e8239018e1bec0e881df01aa03a403880b1000600246dc8de9186607ea003c2bb05ba001a008ca0f20ca08ac00880e30afe16042bc8163004500463ad8a0f20ca08ac07b858118b9000617b8000801f022c164400b80c200d2003c06b0001000e2cf80018006003c00a804b0002000c00780071ee2002a003c0010006003c0088007000a375c6ea80af00a5001e001800f000e002a000c01d000600b400080150012003c00890f706c20ecc3648b3116fa007c26f8cb6800300740048003001e004403680d900a6039400586c91866375c102800510a6000200fc0990075007600a84b300060074007846f00150076001859700fe01f406180c1003e00740fc814d12fa02ac18340038116000c00a82bd00a63b9c1be803f00ba009c205809a804f027c01b401b8b5a01ba009c5ad00b5000e02c80030026006c2d580928037016400185af0027006c04b80d90fca022c0098854803703643f280110076218403985771b46354c01780790061004e0f6835500260002001c0d90022000c00d80531e5643dc045807d003e07ec03f80c30182031405b80a1007a01246eb80af1ba9) (ReplayFast.packedGroup 3 0x460028ace801f0014516400d810e0026004885f0b5a029c004c009001e00ec00690bb012616bc26c8858801f003c26c8012801f00ec006811b0b5a028a006c03b01b241ac01d80d903a61afc320800e8013001401240078a2e02ea002c00300310006003801b0006156c0308009001a005c00a81df01b200ec002801d00222e0c0f490bf0002035406d80bd0aa6187c8a580ed1089007603081df0006023406e4017801a0184001855b002a00140ef8b871be2039407c40158e0215b2006c23900c200ec2d685ab014e003404b401196ee14c45c140098aba16b404a40078b5a001c00b802101b20b7403c8009015a)) (q (ReplayFast.packedGroup 2 0x3642d680090042018426f80f10f161fac19b8157008d00060008006800703cc00180d90012008403080170b5a0044009800f00320342001c0090042018403c80150012002c014850b013a2f0c0018e91011a0012004c00d001203ca002c005019d00660028040802f00140654015800a0eca009c0051421) (ReplayFast.packedGroup 1 0x300120084030800501b2029c04380f101260004037400580720022001c00301e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25282 : (runProg 6 (evenMask 217) (s25282,get4 s25282 0) p25282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h99 h104 h110 h116 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s25282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4827 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R (R Z5448 u100 100) u114 114),Z971,Z971⟩,⟨Z1937,(R Z6894 u99 99),Z1937,Z1937⟩,⟨Z3449,Z7578,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4951 u127 127),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R (R Z5679 u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z7054,Z2200,Z2200⟩,⟨Z3675,(R Z7754 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z396 1),(R Z5102 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,(R (R Z5842 u114 114) u127 127),Z1384,Z1384⟩,⟨(R u64 Z2460 64),Z7212,(R u64 Z2460 64),(R u64 Z2460 64)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u110 Z687 110),(R (R Z5302 u114 114) u127 127),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1623,Z6798,Z1623,Z1623⟩,⟨(R u121 Z2962 121),(R Z7434 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5502 u115 115) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6924,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3512,(R Z7607 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z287,Z4987,Z287,Z287⟩,⟨Z1235,Z5718,Z1235,Z1235⟩,⟨Z2242,(R Z7074 u80 80),Z2242,Z2242⟩,⟨Z3718,(R Z7799 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5151 u84 84) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1418 u12 12) u60 60),Z6725,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u121 Z2551 121),Z7261,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5351 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7464 u80 80),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4868 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5610,Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6950,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3570,Z7649,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z320 71),(R Z5035 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1302,(R Z5767 u127 127),Z1302,Z1302⟩,⟨(R u110 Z2326 110),Z7097,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3784⟩,⟨⟨(R Z518 u12 12),Z5198,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1490,Z6751,Z1490,Z1490⟩,⟨(R (R Z2741 u54 54) u61 61),Z7316,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6845,Z1788,Z1788⟩,⟨Z3341,Z7503,Z3341,Z3341⟩,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4897 u12 12) u76 76) u115 115) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5639 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6996 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3632,(R Z7723 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5068 u84 84) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1347,(R Z5801 u127 127),Z1347,Z1347⟩,⟨(R u110 Z2396 110),Z7149,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3837⟩,⟨⟨Z631,(R (R Z5257 u100 100) u127 127),Z631,Z631⟩,⟨Z1580,(R Z6779 u80 80),Z1580,Z1580⟩,⟨(R Z2850 u56 56),(R (R Z7404 u80 80) u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5404 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1879,(R Z6869 u104 104),Z1879,Z1879⟩,⟨Z3386,Z7536,Z3386,Z3386⟩,(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4831 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,(R Z5458 u114 114),Z976,Z976⟩,⟨(R (R Z1950 u46 46) u54 54),Z6898,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3470,Z7589,Z3470,Z3470⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R (R Z5687 u100 100) u114 114),Z1187,Z1187⟩,⟨Z2212,Z7059,Z2212,Z2212⟩,⟨Z3690,(R Z7762 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5126 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R (R Z5856 u114 114) u115 115) u127 127),Z1389,Z1389⟩,⟨(R u64 Z2464 64),Z7223,(R u64 Z2464 64),(R u64 Z2464 64)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5315 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6803,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z3029 57),(R Z7445 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4852 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1056,(R Z5523 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6928,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3524,(R Z7614 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z296,(R Z5007 u115 115),Z296,Z296⟩,⟨(R u121 Z1265 121),Z5728,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2253,(R Z7079 u80 80),Z2253,Z2253⟩,⟨Z3733,(R (R Z7818 u99 99) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z483,(R (R Z5160 u84 84) u115 115),Z483,Z483⟩,⟨(R u124 Z1424 124),(R Z6733 u80 80),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7273 u99 99) u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨Z774,(R Z5355 u100 100),Z774,Z774⟩,⟨Z1726,(R Z6824 u104 104),Z1726,Z1726⟩,⟨(R Z3237 u61 61),(R Z7476 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5618,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6963,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3579,Z7688,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z325 71),(R Z5041 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5773 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2336,Z7103,Z2336,Z2336⟩,Z3792⟩,⟨⟨Z538,(R Z5203 u115 115),Z538,Z538⟩,⟨(R (R Z1498 u94 94) u125 125),Z6755,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2757,(R Z7355 u99 99),Z2757,Z2757⟩,Z4408⟩,⟨⟨(R u65 Z854 65),(R Z5381 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6852,Z1820,Z1820⟩,⟨Z3355,Z7512,Z3355,Z3355⟩,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5656 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z7010,Z2166,Z2166⟩,⟨Z3644,Z7735,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z341 7),(R Z5079 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1363,(R Z5817 u114 114),Z1363,Z1363⟩,⟨Z2407,(R Z7163 u104 104),Z2407,Z2407⟩,Z3854⟩,⟨⟨Z647,(R Z5272 u115 115),Z647,Z647⟩,⟨Z1590,(R Z6784 u80 80),Z1590,Z1590⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7408 u80 80),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R Z4650 u114 114)⟩,⟨⟨Z917,(R Z5414 u127 127),Z917,Z917⟩,⟨Z1900,Z6878,Z1900,Z1900⟩,⟨Z3413,Z7542,Z3413,Z3413⟩,(R (R (R Z4808 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z5472 u127 127),Z984,Z984⟩,⟨(R u110 Z1968 110),Z6907,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3495,Z7593,Z3495,Z3495⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4961 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2225,Z7064,Z2225,Z2225⟩,⟨Z3696,Z7772,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5131 u84 84) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z6714,Z1393,Z1393⟩,⟨(R u110 Z2481 110),(R Z7250 u99 99),(R u110 Z2481 110),(R u110 Z2481 110)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5321 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3033 57),(R Z7449 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,(R (R Z5576 u114 114) u127 127),Z1072,Z1072⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6936 u80 80),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3545,(R Z7624 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z308 7),Z5013,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),Z5734,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2280 124),Z7084,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3756,(R Z7833 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5173 u84 84) u115 115),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z6738,Z1447,Z1447⟩,⟨Z2632,(R Z7295 u80 80),Z2632,Z2632⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z783 u12 12),(R (R Z5362 u100 100) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1743,(R Z6832 u99 99),Z1743,Z1743⟩,⟨Z3317,Z7492,Z3317,Z3317⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R Z5626 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z6974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3589,Z7694,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z329 71),(R Z5047 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,(R Z5779 u115 115),Z1328,Z1328⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7128,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3808⟩,⟨⟨(R Z544 u76 76),Z5213,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1557,(R Z6759 u104 104),Z1557,Z1557⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7370 u99 99),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4431⟩,⟨⟨Z877,(R Z5391 u114 114),Z877,Z877⟩,⟨Z1827,(R Z6858 u104 104),Z1827,Z1827⟩,⟨Z3373,Z7518,Z3373,Z3373⟩,(R (R (R Z4794 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4921,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1158 71),(R (R Z5667 u100 100) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z2175 110),(R Z7018 u99 99),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3651,(R Z7741 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5083 u84 84) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R (R Z5823 u114 114) u115 115),Z1370,Z1370⟩,⟨(R Z2448 u127 127),Z7178,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3875⟩,⟨⟨Z652,Z5285,Z652,Z652⟩,⟨(R Z1602 u127 127),(R (R Z6788 u80 80) u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2941 57),(R Z7413 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5425 u114 114),Z940,Z940⟩,⟨Z1920,(R Z6886 u80 80),Z1920,Z1920⟩,⟨Z3425,(R Z7548 u99 99),Z3425,Z3425⟩,(R (R Z4815 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z996 u52 52),(R Z5488 u114 114),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1984 7),Z6919,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3503,Z7599,Z3503,Z3503⟩⟩,⟨⟨Z269,(R Z4979 u100 100),Z269,Z269⟩,⟨(R u120 Z1223 120),(R Z5712 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2237 u99 99),(R Z7069 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3712,(R Z7787 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z440,(R Z5140 u84 84),Z440,Z440⟩,⟨Z1399,Z6719,Z1399,Z1399⟩,⟨(R u57 Z2512 57),Z7254,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z5341,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z6813 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z3060 121),(R Z7457 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5597 u100 100) u127 127),Z1076,Z1076⟩,⟨(R Z2053 u56 56),(R (R Z6941 u80 80) u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3563,Z7634,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z316 7),Z5022,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R (R Z5746 u115 115) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7090 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3778,(R Z7847 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5189 u84 84) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6744,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2719,(R (R Z7300 u80 80) u99 99),Z2719,Z2719⟩,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5368 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6841 u99 99),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z3322,Z7497,Z3322,Z3322⟩,(R (R (R Z4779 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5633 u115 115),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,Z6982,Z2136,Z2136⟩,⟨Z3610,Z7708,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z333 71),(R Z5059 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5795 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7145 u99 99),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3825⟩,⟨⟨Z615,Z5240,Z615,Z615⟩,⟨Z1566,(R Z6764 u80 80),Z1566,Z1566⟩,⟨(R Z2771 u125 125),(R Z7400 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4467 u127 127)⟩,⟨⟨Z895,(R Z5398 u115 115),Z895,Z895⟩,⟨Z1836,(R (R Z6864 u99 99) u104 104),Z1836,Z1836⟩,⟨Z3380,(R Z7526 u104 104),Z3380,Z3380⟩,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4936 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5673 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z7027 u104 104),Z2189,Z2189⟩,⟨Z3663,(R Z7748 u99 99),Z3663,Z3663⟩⟩,⟨⟨Z387,(R Z5089 u84 84),Z387,Z387⟩,⟨Z1376,(R (R Z5831 u115 115) u127 127),Z1376,Z1376⟩,⟨(R Z2452 u127 127),Z7202,(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R Z3903 u84 84)⟩,⟨⟨Z663,(R Z5292 u114 114),Z663,Z663⟩,⟨Z1606,Z6794,Z1606,Z1606⟩,⟨(R u121 Z2955 121),(R (R Z7418 u80 80) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5442 u127 127),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1924,Z6890,Z1924,Z1924⟩,⟨Z3443,Z7561,Z3443,Z3443⟩,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4828 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,(R Z5450 u100 100),Z972,Z972⟩,⟨(R (R Z1945 u46 46) u54 54),Z6895,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3455,(R Z7581 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4952,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5680 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2206,Z7055,Z2206,Z2206⟩,⟨Z3677,Z7756,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5114 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R Z5843 u115 115),Z1385,Z1385⟩,⟨Z2461,Z7216,Z2461,Z2461⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u110 Z696 110),(R (R Z5306 u115 115) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1637,(R Z6799 u99 99),Z1637,Z1637⟩,⟨(R u121 Z2963 121),(R (R Z7437 u80 80) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R Z5505 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z6925 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩,⟨⟨Z289,(R Z4990 u127 127),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z5720 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R (R Z7075 u80 80) u99 99),Z2243,Z2243⟩,⟨Z3719,(R Z7800 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R Z466 u12 12),(R Z5153 u84 84),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1419 u12 12) u60 60),(R Z6726 u104 104),(R (R Z1419 u12 12) u60 60),(R (R Z1419 u12 12) u60 60)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7262,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5352 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1713,Z6819,Z1713,Z1713⟩,⟨(R u64 Z3219 64),(R (R (R Z7469 u80 80) u99 99) u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4869 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5612 u115 115),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6951,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3572,Z7656,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z321 71),(R Z5036 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5768 u114 114),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u110 Z2330 110),Z7099,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3786⟩,⟨⟨Z519,Z5199,Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),Z6752,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7317,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4264⟩,⟨⟨(R u65 Z849 65),(R Z5376 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z6848,Z1790,Z1790⟩,⟨Z3351,Z7504,Z3351,Z3351⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5642 u114 114) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6998,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3635,Z7727,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5072 u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1349,(R (R Z5802 u114 114) u115 115),Z1349,Z1349⟩,⟨Z2401,(R (R Z7153 u99 99) u104 104),Z2401,Z2401⟩,Z3839⟩,⟨⟨Z637,Z5261,Z637,Z637⟩,⟨Z1581,(R Z6780 u80 80),Z1581,Z1581⟩,⟨Z2851,(R Z7405 u80 80),Z2851,Z2851⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z5407 u114 114) u127 127),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1893,(R Z6874 u104 104),Z1893,Z1893⟩,⟨Z3388,(R Z7539 u99 99),Z3388,Z3388⟩,(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R Z5463 u127 127),Z978,Z978⟩,⟨(R u110 Z1955 110),Z6900,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3471,(R Z7590 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4957,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R (R Z5688 u100 100) u115 115),Z1203,Z1203⟩,⟨Z2216,Z7060,Z2216,Z2216⟩,⟨Z3691,Z7767,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5127 u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R (R Z5859 u114 114) u127 127),Z1390,Z1390⟩,⟨(R u64 Z2471 64),(R Z7241 u99 99),(R u64 Z2471 64),(R u64 Z2471 64)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5317,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6806,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z3030 57),(R (R Z7446 u80 80) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1058,Z5532,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z6932 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3525,(R Z7615 u99 99),Z3525,Z3525⟩⟩,⟨⟨Z297,Z5008,Z297,Z297⟩,⟨(R u121 Z1268 121),(R Z5731 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7081 u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3737,(R Z7820 u99 99),Z3737,Z3737⟩⟩,⟨⟨Z484,(R Z5165 u84 84),Z484,Z484⟩,⟨(R u124 Z1427 124),Z6734,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7283 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R (R Z4030 u12 12) u76 76) u115 115)⟩,⟨⟨(R Z779 u12 12),(R Z5356 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,Z6828,Z1729,Z1729⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7479 u80 80) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4876 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5621,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6968,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3581,Z7689,Z3581,Z3581⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5042 u114 114) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1316,(R (R Z5774 u114 114) u115 115),Z1316,Z1316⟩,⟨(R Z2347 u125 125),Z7107,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3801⟩,⟨⟨(R Z540 u76 76),Z5204,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1499 u125 125),Z6756,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2758,(R Z7357 u104 104),Z2758,Z2758⟩,(R Z4423 u100 100)⟩,⟨⟨(R u65 Z856 65),Z5383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z6853,Z1822,Z1822⟩,⟨Z3357,Z7513,Z3357,Z3357⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4910 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5658 u100 100) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z2167 110),(R Z7011 u104 104),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3645,(R Z7736 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z342 7),(R Z5080 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1366,(R Z5818 u115 115),Z1366,Z1366⟩,⟨Z2413,Z7167,Z2413,Z2413⟩,Z3861⟩,⟨⟨Z649,Z5273,Z649,Z649⟩,⟨Z1591,(R Z6785 u80 80),Z1591,Z1591⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7410 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4671 u127 127)⟩,⟨⟨Z922,Z5418,Z922,Z922⟩,⟨Z1911,Z6882,Z1911,Z1911⟩,⟨Z3415,Z7543,Z3415,Z3415⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,(R Z5476 u115 115),Z987,Z987⟩,⟨(R (R Z1973 u104 104) u118 118),Z6909,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3498,Z7594,Z3498,Z3498⟩⟩,⟨⟨Z247,(R Z4965 u127 127),Z247,Z247⟩,⟨(R u120 Z1212 120),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2228,Z7065,Z2228,Z2228⟩,⟨Z3707,(R (R Z7777 u99 99) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z6715,Z1394,Z1394⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7251,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5322 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6810,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3034 57),(R Z7450 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4859 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1073,(R Z5589 u100 100),Z1073,Z1073⟩,⟨Z2035,(R Z6937 u80 80),Z2035,Z2035⟩,⟨Z3546,Z7627,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z309 7),Z5014,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5737 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7085,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3763,(R Z7834 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z489 u76 76),(R Z5174 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1458,Z6740,Z1458,Z1458⟩,⟨(R Z2634 u52 52),(R Z7297 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4124 u84 84)⟩,⟨⟨Z811,Z5363,Z811,Z811⟩,⟨(R (R Z1759 u100 100) u114 114),Z6835,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z3318,Z7493,Z3318,Z3318⟩,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5628,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3591,(R Z7698 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z330 71),(R Z5053 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5782 u115 115) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7129,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3809⟩,⟨⟨Z545,Z5215,Z545,Z545⟩,⟨Z1558,Z6760,Z1558,Z1558⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7378 u99 99) u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4439⟩,⟨⟨Z879,(R Z5392 u115 115),Z879,Z879⟩,⟨Z1829,Z6859,Z1829,Z1829⟩,⟨Z3375,Z7522,Z3375,Z3375⟩,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4930,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5668 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z7022 u104 104),Z2177,Z2177⟩,⟨Z3656,(R Z7743 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z363 71),(R Z5084 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5824 u114 114),Z1372,Z1372⟩,⟨Z2449,(R Z7189 u80 80),Z2449,Z2449⟩,Z3881⟩,⟨⟨Z653,(R Z5287 u115 115),Z653,Z653⟩,⟨(R Z1603 u127 127),(R Z6789 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2945 57),(R Z7415 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z942,Z5433,Z942,Z942⟩,⟨Z1921,Z6887,Z1921,Z1921⟩,⟨Z3427,(R Z7549 u99 99),Z3427,Z3427⟩,(R (R Z4816 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5490,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3505,(R Z7600 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z270,Z4980,Z270,Z270⟩,⟨(R u120 Z1224 120),Z5713,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2239 u99 99),(R Z7070 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3713,(R Z7788 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z459,(R (R Z5142 u84 84) u114 114),Z459,Z459⟩,⟨Z1405,Z6720,Z1405,Z1405⟩,⟨(R u57 Z2518 57),Z7257,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z5345,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6814,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7458 u80 80),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5607 u127 127),Z1077,Z1077⟩,⟨(R Z2054 u56 56),(R Z6942 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3566,(R Z7636 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z317 7),(R Z5028 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,(R Z5749 u127 127),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),Z7091,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3780⟩,⟨⟨Z493,Z5193,Z493,Z493⟩,⟨Z1484,Z6748,Z1484,Z1484⟩,⟨Z2735,(R (R Z7302 u80 80) u104 104),Z2735,Z2735⟩,(R Z4146 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5369,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6842,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z3326,Z7498,Z3326,Z3326⟩,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5634,Z1129,Z1129⟩,⟨Z2140,Z6983,Z2140,Z2140⟩,⟨Z3611,(R (R Z7713 u99 99) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z334,(R Z5060 u84 84),Z334,Z334⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5796 u114 114),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7146,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3830⟩,⟨⟨Z620,(R Z5246 u127 127),Z620,Z620⟩,⟨Z1568,Z6769,Z1568,Z1568⟩,⟨Z2825,(R Z7401 u80 80),Z2825,Z2825⟩,(R Z4478 u100 100)⟩,⟨⟨Z907,Z5399,Z907,Z907⟩,⟨(R Z1839 u52 52),(R Z6865 u99 99),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3382,Z7527,Z3382,Z3382⟩,(R (R (R Z4801 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4945,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5674 u100 100) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z7030 u104 104),Z2194,Z2194⟩,⟨Z3665,(R (R Z7749 u99 99) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z389 1),(R Z5091 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5834 u127 127),Z1378,Z1378⟩,⟨(R Z2453 u127 127),Z7204,(R Z2453 u127 127),(R Z2453 u127 127)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5294,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1611,Z6795,Z1611,Z1611⟩,⟨(R u121 Z2956 121),(R Z7419 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5443 u100 100),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1925,Z6891,Z1925,Z1925⟩,⟨Z3445,Z7565,Z3445,Z3445⟩,(R (R (R Z4821 u12 12) u76 76) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4829 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R (R Z5453 u100 100) u127 127),Z973,Z973⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6896 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3456,Z7584,Z3456,Z3456⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4953,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5683 u100 100),Z1182,Z1182⟩,⟨Z2207,Z7056,Z2207,Z2207⟩,⟨Z3679,(R Z7759 u104 104),Z3679,Z3679⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5115 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R (R Z5846 u115 115) u127 127),Z1386,Z1386⟩,⟨(R u64 Z2462 64),Z7217,(R u64 Z2462 64),(R u64 Z2462 64)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5309 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6801 u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7440 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4849 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,Z5511,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6926,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3519,Z7609,Z3519,Z3519⟩⟩,⟨⟨Z294,(R (R Z5001 u100 100) u127 127),Z294,Z294⟩,⟨(R u57 Z1242 57),(R Z5724 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R (R Z7077 u80 80) u104 104),Z2244,Z2244⟩,⟨Z3722,(R Z7808 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z472,(R (R Z5156 u84 84) u127 127),Z472,Z472⟩,⟨(R (R Z1420 u12 12) u60 60),Z6731,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7265 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5353 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6821,Z1723,Z1723⟩,⟨(R u64 Z3221 64),(R (R Z7470 u80 80) u99 99),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R (R (R (R Z4763 u12 12) u76 76) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5613,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6955,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3574,(R (R Z7668 u99 99) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z322 71),(R Z5037 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5769 u115 115),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2332,(R Z7100 u99 99),Z2332,Z2332⟩,Z3787⟩,⟨⟨Z532,Z5200,Z532,Z532⟩,⟨(R (R Z1496 u94 94) u125 125),Z6753,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7322,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4317⟩,⟨⟨(R u65 Z851 65),(R Z5377 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z6849 u99 99),Z1791,Z1791⟩,⟨Z3352,Z7508,Z3352,Z3352⟩,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5643 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7005,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3641,Z7733,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z339 7),(R Z5073 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5806 u114 114) u127 127),Z1358,Z1358⟩,⟨Z2402,(R Z7154 u99 99),Z2402,Z2402⟩,Z3840⟩,⟨⟨Z644,(R Z5267 u127 127),Z644,Z644⟩,⟨Z1582,(R Z6782 u80 80),Z1582,Z1582⟩,⟨(R u120 Z2854 120),(R (R Z7406 u80 80) u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4554⟩,⟨⟨(R Z915 u114 114),(R Z5408 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1894,(R Z6875 u104 104),Z1894,Z1894⟩,⟨Z3390,Z7540,Z3390,Z3390⟩,(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4833 u12 12) u76 76) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z981,Z5464,Z981,Z981⟩,⟨Z1957,Z6901,Z1957,Z1957⟩,⟨Z3472,Z7591,Z3472,Z3472⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4959,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5692 u100 100) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2219,(R Z7061 u99 99),Z2219,Z2219⟩,⟨Z3692,(R Z7769 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5128 u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5865 u115 115) u127 127),Z1391,Z1391⟩,⟨Z2472,Z7245,Z2472,Z2472⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5318,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6807,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z3031 57),(R Z7447 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4854 u12 12) u76 76) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1067,(R Z5550 u127 127),Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R Z6933 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3530,Z7620,Z3530,Z3530⟩⟩,⟨⟨Z298,(R Z5011 u127 127),Z298,Z298⟩,⟨(R u121 Z1270 121),(R Z5732 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2271 124),Z7082,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3738,(R (R Z7823 u99 99) u104 104),Z3738,Z3738⟩⟩,⟨⟨Z486,(R (R Z5167 u84 84) u115 115),Z486,Z486⟩,⟨(R u124 Z1433 124),Z6735,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7293 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z5357 u100 100) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1734,Z6829,Z1734,Z1734⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7490,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5624 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6972,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3583,(R Z7692 u104 104),Z3583,Z3583⟩⟩,⟨⟨(R u71 Z327 71),(R Z5043 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1317,(R Z5775 u114 114),Z1317,Z1317⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7118,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3805⟩,⟨⟨(R Z541 u76 76),(R Z5207 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,(R Z6757 u99 99),Z1553,Z1553⟩,⟨Z2761,Z7359,Z2761,Z2761⟩,Z4425⟩,⟨⟨Z864,(R Z5385 u115 115),Z864,Z864⟩,⟨Z1823,(R Z6856 u99 99),Z1823,Z1823⟩,⟨Z3359,Z7514,Z3359,Z3359⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4914 u84 84),Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5659 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z7015,Z2171,Z2171⟩,⟨Z3647,Z7737,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z343 7),(R Z5081 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,Z5819,Z1368,Z1368⟩,⟨Z2432,(R Z7173 u80 80),Z2432,Z2432⟩,Z3866⟩,⟨⟨Z650,(R Z5276 u127 127),Z650,Z650⟩,⟨Z1600,(R (R Z6786 u80 80) u99 99),Z1600,Z1600⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7411 u80 80),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨Z926,(R Z5419 u100 100),Z926,Z926⟩,⟨Z1914,Z6884,Z1914,Z1914⟩,⟨Z3417,Z7545,Z3417,Z3417⟩,(R (R Z4813 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z992 u52 52),(R Z5480 u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1977,Z6914,Z1977,Z1977⟩,⟨Z3500,Z7596,Z3500,Z3500⟩⟩,⟨⟨Z267,Z4966,Z267,Z267⟩,⟨(R u120 Z1217 120),(R (R Z5704 u100 100) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2234,Z7067,Z2234,Z2234⟩,⟨Z3708,(R Z7778 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5134 u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,(R Z6716 u80 80),Z1395,Z1395⟩,⟨Z2507,(R Z7252 u104 104),Z2507,Z2507⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z5326 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z6811 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R (R Z7454 u80 80) u99 99),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4860 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R (R Z5593 u100 100) u115 115),Z1074,Z1074⟩,⟨Z2041,(R Z6938 u80 80),Z2041,Z2041⟩,⟨Z3547,Z7631,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z312 7),(R Z5020 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),(R Z5739 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z7087,Z2295,Z2295⟩,⟨Z3775,(R Z7836 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5177 u84 84) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1461,(R Z6741 u99 99),Z1461,Z1461⟩,⟨(R Z2635 u52 52),(R Z7298 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5366,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),Z6839,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z3319,(R Z7494 u99 99),Z3319,Z3319⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5631 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R Z6977 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3606,Z7701,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z331 71),(R Z5057 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5785 u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7130 u99 99),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3823⟩,⟨⟨Z599,(R Z5216 u114 114),Z599,Z599⟩,⟨Z1560,Z6761,Z1560,Z1560⟩,⟨(R (R Z2769 u118 118) u125 125),Z7396,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4443⟩,⟨⟨Z882,(R Z5396 u127 127),Z882,Z882⟩,⟨Z1831,Z6860,Z1831,Z1831⟩,⟨Z3376,Z7523,Z3376,Z3376⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4931 u114 114),Z164,Z164⟩,⟨(R u71 Z1163 71),(R (R Z5671 u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 Z2180 110),Z7023,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3658,Z7744,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5087 u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R (R Z5827 u114 114) u127 127),Z1373,Z1373⟩,⟨(R Z2450 u127 127),(R (R Z7195 u80 80) u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3884⟩,⟨⟨Z654,Z5288,Z654,Z654⟩,⟨(R Z1604 u127 127),(R Z6792 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2947 57),(R (R Z7416 u80 80) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z943,Z5436,Z943,Z943⟩,⟨Z1922,Z6888,Z1922,Z1922⟩,⟨Z3428,(R Z7557 u104 104),Z3428,Z3428⟩,(R (R Z4817 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5493 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6922,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3506,Z7601,Z3506,Z3506⟩⟩,⟨⟨Z271,Z4984,Z271,Z271⟩,⟨(R u120 Z1228 120),(R Z5716 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2240 u99 99),(R Z7072 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3715,Z7791,Z3715,Z3715⟩⟩,⟨⟨(R Z461 u12 12),(R Z5148 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1415 u12 12),Z6723,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u57 Z2522 57),(R Z7258 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5346 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6815,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z7461 u80 80) u99 99),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4864 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z5608,Z1079,Z1079⟩,⟨(R Z2055 u56 56),Z6946,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3568,Z7639,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z318 71),Z5029,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1290,(R Z5756 u115 115),Z1290,Z1290⟩,⟨(R (R Z2320 u46 46) u61 61),Z7092,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3782⟩,⟨⟨(R Z514 u12 12),Z5195,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,(R Z6749 u80 80),Z1485,Z1485⟩,⟨Z2738,(R Z7303 u80 80),Z2738,Z2738⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5372 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z6843 u104 104),Z1773,Z1773⟩,⟨Z3328,Z7500,Z3328,Z3328⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4890 u12 12) u76 76) u114 114),Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5637 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6988,Z2151,Z2151⟩,⟨Z3613,(R Z7714 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z335 7),(R Z5065 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5797 u115 115),Z1341,Z1341⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7147 u104 104),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3833⟩,⟨⟨Z621,(R Z5249 u100 100),Z621,Z621⟩,⟨Z1569,(R Z6772 u99 99),Z1569,Z1569⟩,⟨Z2836,(R Z7402 u80 80),Z2836,Z2836⟩,(R Z4480 u100 100)⟩,⟨⟨(R Z911 u84 84),(R Z5402 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1842 u52 52),(R Z6866 u99 99),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3384,Z7528,Z3384,Z3384⟩,(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4946 u114 114),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z5675 u100 100) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z7037,Z2196,Z2196⟩,⟨Z3670,(R Z7750 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5096 u84 84) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5838 u114 114) u115 115),Z1379,Z1379⟩,⟨Z2454,Z7205,Z2454,Z2454⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z683,(R Z5297 u127 127),Z683,Z683⟩,⟨Z1612,Z6796,Z1612,Z1612⟩,⟨(R u121 Z2957 121),(R Z7422 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5445 u100 100),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1928,Z6892,Z1928,Z1928⟩,⟨Z3446,Z7568,Z3446,Z3446⟩,(R (R (R Z4825 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4830 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z975,Z5457,Z975,Z975⟩,⟨(R (R Z1949 u46 46) u54 54),Z6897,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3469,Z7588,Z3469,Z3469⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R (R Z5686 u100 100) u127 127),Z1184,Z1184⟩,⟨Z2210,Z7058,Z2210,Z2210⟩,⟨Z3689,(R Z7760 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z418 65),(R Z5120 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5849 u127 127),Z1388,Z1388⟩,⟨Z2463,Z7221,Z2463,Z2463⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z705,Z5314,Z705,Z705⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6802,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z3018,(R Z7444 u80 80),Z3018,Z3018⟩,(R (R (R Z4746 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4851 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R Z5515 u114 114),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z6927 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3521,(R (R Z7613 u99 99) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z295,Z5005,Z295,Z295⟩,⟨(R u57 Z1248 57),(R Z5727 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z7078 u80 80),Z2247,Z2247⟩,⟨Z3729,(R Z7809 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z476,(R Z5157 u84 84),Z476,Z476⟩,⟨Z1421,Z6732,Z1421,Z1421⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7267 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨(R u71 Z751 71),(R Z5354 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z6822 u99 99),Z1724,Z1724⟩,⟨Z3231,(R Z7475 u80 80),Z3231,Z3231⟩,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5616 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z6961,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3577,(R Z7672 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z324 71),Z5038,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5770,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,(R Z7102 u104 104),Z2334,Z2334⟩,Z3789⟩,⟨⟨Z535,Z5201,Z535,Z535⟩,⟨(R (R Z1497 u94 94) u125 125),Z6754,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2745 u61 61),Z7340,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4319⟩,⟨⟨(R u65 Z853 65),Z5378,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z6851 u104 104),Z1819,Z1819⟩,⟨Z3353,Z7509,Z3353,Z3353⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4905 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5649 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2163 110),(R Z7009 u99 99),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3642,(R Z7734 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z340 7),(R Z5075 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1362,(R (R Z5810 u115 115) u127 127),Z1362,Z1362⟩,⟨Z2404,(R Z7158 u104 104),Z2404,Z2404⟩,Z3841⟩,⟨⟨Z646,Z5270,Z646,Z646⟩,⟨Z1585,(R Z6783 u80 80),Z1585,Z1585⟩,⟨(R u120 Z2855 120),(R Z7407 u80 80),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4594⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R (R Z5411 u115 115) u127 127),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1897,(R Z6877 u104 104),Z1897,Z1897⟩,⟨Z3412,(R Z7541 u104 104),Z3412,Z3412⟩,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4834 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,Z5469,Z982,Z982⟩,⟨(R u110 Z1959 110),Z6904,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3475,(R Z7592 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4960 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5694 u100 100) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2222,(R Z7063 u104 104),Z2222,Z2222⟩,⟨Z3694,(R Z7771 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5129 u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z6713,Z1392,Z1392⟩,⟨(R u64 Z2474 64),Z7249,(R u64 Z2474 64),(R u64 Z2474 64)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z5320,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6808,Z1659,Z1659⟩,⟨(R u57 Z3032 57),(R (R Z7448 u80 80) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4855 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R Z5561 u115 115),Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z6934 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3534,(R Z7623 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z305 7),Z5012,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1271 121),(R Z5733 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2274 124),Z7083,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3739,(R Z7831 u99 99),Z3739,Z3739⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5172 u84 84) u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6737,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2625,(R Z7294 u80 80),Z2625,Z2625⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨Z782,(R Z5359 u100 100),Z782,Z782⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7491,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4879 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5625,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6973,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3585,Z7693,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5046 u114 114) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,(R (R Z5778 u114 114) u127 127),Z1322,Z1322⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7124,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3806⟩,⟨⟨(R Z543 u76 76),(R Z5210 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1554,Z6758,Z1554,Z1554⟩,⟨Z2764,Z7366,Z2764,Z2764⟩,Z4427⟩,⟨⟨Z875,Z5390,Z875,Z875⟩,⟨Z1825,Z6857,Z1825,Z1825⟩,⟨Z3372,(R Z7515 u99 99),Z3372,Z3372⟩,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z157,(R (R Z4915 u84 84) u114 114),Z157,Z157⟩,⟨(R u7 Z1149 7),(R (R Z5662 u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z2173 110),(R (R Z7017 u99 99) u104 104),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3649,Z7738,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5082 u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R Z5822 u127 127),Z1369,Z1369⟩,⟨Z2434,Z7175,Z2434,Z2434⟩,Z3868⟩,⟨⟨Z651,(R Z5284 u127 127),Z651,Z651⟩,⟨(R Z1601 u127 127),(R Z6787 u80 80),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2940 57),(R Z7412 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z938,Z5421,Z938,Z938⟩,⟨Z1919,Z6885,Z1919,Z1919⟩,⟨Z3422,(R (R Z7547 u99 99) u104 104),Z3422,Z3422⟩,(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z994 u52 52),Z5481,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1981 7),Z6918,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3501,Z7597,Z3501,Z3501⟩⟩,⟨⟨Z268,(R Z4978 u127 127),Z268,Z268⟩,⟨Z1222,Z5710,Z1222,Z1222⟩,⟨(R Z2236 u99 99),(R Z7068 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3710,(R Z7779 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z436,(R Z5138 u84 84),Z436,Z436⟩,⟨Z1396,Z6717,Z1396,Z1396⟩,⟨(R u57 Z2509 57),Z7253,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z5327,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6812,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 (R u121 Z3048 121) 124),(R (R Z7456 u80 80) u104 104),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4861 u12 12) u76 76),Z35,Z35⟩,⟨Z1075,(R Z5594 u100 100),Z1075,Z1075⟩,⟨Z2052,(R (R Z6939 u80 80) u99 99),Z2052,Z2052⟩,⟨Z3550,Z7633,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z315 7),Z5021,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),(R (R Z5742 u114 114) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z7088 u99 99),Z2310,Z2310⟩,⟨Z3776,Z7837,Z3776,Z3776⟩⟩,⟨⟨Z491,(R (R (R Z5182 u84 84) u114 114) u127 127),Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6743 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),(R Z7299 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5367 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6840,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z3321,(R Z7496 u104 104),Z3321,Z3321⟩,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4885 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5632 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3609,(R Z7705 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z332 71),(R Z5058 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1338 u122 122),(R Z5790 u114 114),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7132 u104 104),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3824⟩,⟨⟨Z609,(R Z5221 u127 127),Z609,Z609⟩,⟨Z1564,Z6763,Z1564,Z1564⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7398 u80 80),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4447 u114 114)⟩,⟨⟨Z885,(R Z5397 u114 114),Z885,Z885⟩,⟨Z1833,Z6862,Z1833,Z1833⟩,⟨Z3378,(R Z7524 u99 99),Z3378,Z3378⟩,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4933,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5672 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u122 122),Z7026,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3661,Z7745,Z3661,Z3661⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5088 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1375,(R Z5828 u115 115),Z1375,Z1375⟩,⟨(R Z2451 u127 127),(R Z7199 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z657,(R Z5291 u127 127),Z657,Z657⟩,⟨(R Z1605 u127 127),Z6793,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7417 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5437 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z6889,Z1923,Z1923⟩,⟨Z3441,(R Z7558 u104 104),Z3441,Z3441⟩,(R (R Z4819 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R Z5498 u114 114) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6923,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3509,(R Z7605 u99 99),Z3509,Z3509⟩⟩,⟨⟨Z285,(R Z4985 u114 114),Z285,Z285⟩,⟨(R Z1229 u84 84),Z5717,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2241 u99 99),(R Z7073 u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3716,(R (R Z7798 u99 99) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R Z462 u12 12),(R Z5150 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1417 u12 12) u60 60),(R Z6724 u99 99),(R (R Z1417 u12 12) u60 60),(R (R Z1417 u12 12) u60 60)⟩,⟨(R u121 Z2550 121),Z7259,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5347 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7463 u80 80) u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5609,Z1082,Z1082⟩,⟨Z2083,Z6949,Z2083,Z2083⟩,⟨Z3569,(R Z7647 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z319 71),(R Z5030 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1291,(R Z5760 u127 127),Z1291,Z1291⟩,⟨(R u110 Z2323 110),Z7096,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3783⟩,⟨⟨(R Z515 u12 12),(R Z5196 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,Z6750,Z1487,Z1487⟩,⟨(R (R Z2740 u54 54) u61 61),Z7307,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5373,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6844,Z1787,Z1787⟩,⟨Z3339,Z7502,Z3339,Z3339⟩,(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5638 u114 114) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6993,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3620,(R Z7715 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z336 7),(R Z5066 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1346,Z5798,Z1346,Z1346⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7148,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3835⟩,⟨⟨Z625,(R Z5254 u100 100),Z625,Z625⟩,⟨Z1574,(R Z6774 u104 104),Z1574,Z1574⟩,⟨(R Z2848 u56 56),(R Z7403 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4486 u100 100)⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R (R Z5403 u114 114) u115 115),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1871,(R Z6868 u99 99),Z1871,Z1871⟩,⟨Z3385,Z7535,Z3385,Z3385⟩,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4948,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5676 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z7039,Z2198,Z2198⟩,⟨Z3674,(R Z7751 u99 99),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5101 u84 84) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1381,(R Z5839 u114 114),Z1381,Z1381⟩,⟨Z2459,Z7206,Z2459,Z2459⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u110 Z685 110),(R Z5299 u114 114),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1614,Z6797,Z1614,Z1614⟩,⟨(R u121 Z2961 121),(R (R Z7427 u80 80) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z969 u115 115),(R Z5447 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,⟨Z3447,Z7575,Z3447,Z3447⟩,(R (R (R Z4826 u12 12) u76 76) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25282 ok25282)
