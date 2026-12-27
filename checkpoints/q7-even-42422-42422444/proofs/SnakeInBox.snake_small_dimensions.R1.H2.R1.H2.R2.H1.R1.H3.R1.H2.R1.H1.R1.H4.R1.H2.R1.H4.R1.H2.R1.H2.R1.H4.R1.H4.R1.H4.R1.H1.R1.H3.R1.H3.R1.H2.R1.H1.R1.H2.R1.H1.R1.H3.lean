import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s41507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 792714905257377812) (lf 57349)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 12752224432) (lf 131954818023496) (lf 12752224432) (lf 12752224432)) (node (lf 53332690018337) (lf 1130534359494672422) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42333143965709) (lf 3457383) (lf 7453250302382673575962) (lf 42333143965709)) (node (lf 58827831894059) (lf 7896107278036934131756) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 9150666042126304673878) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 138003608305758) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 11543085067) (lf 909817291662245924) (lf 14161207443)) (node (lf 132503030849709) (lf 8412724202890844700724) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 1130511267736879112) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 882780299124572168) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 14227767307) (lf 909828286778523704) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 109963645616186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1130534358420930582) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 738667311682322444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597573) (lf 3162443) (lf 8781343815899115896854) (lf 1597573)) (node (lf 125905692565637) (lf 112160655638556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 134701986218032) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3506547) (lf 828753594659684384) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 50032947060803) (lf 1026943867457142880) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 6493920521460625080328) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 837769595577647158) (lf 7231952430489609371686) (lf 10537312389)) (node (lf 12282388643) (lf 7379535399074901999670) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 1103472078054785036) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 1026943867054456839) (lf 1071975465952804952) (lf 1286173)) (node (lf 16711622837) (lf 9150566947541339553850) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 134701180551200) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 828739304229896204) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 909809593470238742) (lf 4630683653)) (node (lf 100067236438178) (lf 9150593952646429409308) (lf 100067236438178) (lf 100067236438178)) (node (lf 125908377215173) (lf 8855419056655101018196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 1130534360702631992) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1302667) (lf 837755301926486044) (lf 6789149506826970382372) (lf 1302667)) (node (lf 130303739076749) (lf 11543593004) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982089117834) (lf 9150621013826612281444) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 738665112659066888) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 102263910383674) (lf 6789194546121779052586) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 8265096208204882935862) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130488178797658132) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905573990584) (lf 8191029985643268849676) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 103364630315148) (lf 15301959780) (lf 103364630315148) (lf 103364630315148)) (node (lf 9224218816401005428890) (lf 112163608428616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558295504352788506) (lf 1103473179177041956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 6272586620770541846548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3490139) (lf 972862187813208090) (lf 1122313)) (node (lf 3288637449) (lf 8486313016404165951532) (lf 3288637449) (lf 3288637449)) (node (lf 14430101705) (lf 14227947604) (lf 14430101705) (lf 14430101705)) (node (lf 62129454243941) (lf 1130525565817438282) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 810742500255236140) (lf 7010555471708161441828) (lf 5436088337)) (node (lf 7449468967) (lf 8265042163909842763828) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 1130480481410842632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 765686708812726280) (lf 811091) (lf 811091))) (node (node (lf 12416360585) (lf 981896878281670732) (lf 828759095439196208) (lf 12416360585)) (node (lf 93696104730989123407757334) (lf 9150593966940080570422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384919) (lf 134700107366420) (lf 14564384919) (lf 14564384919)) (node (lf 3227907) (lf 765688905285763084) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 16107266160) (lf 14966579351) (lf 14966579351)) (node (lf 1432179320012783646) (lf 8412724213885960978504) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913148743045081579550) (lf 137999715991588) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 81370840039444) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 882786897804951572) (lf 548869)) (node (lf 15235113123) (lf 8855274910680699322396) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 6510288977) (lf 1103489672254357546) (lf 6510288977) (lf 6510288977))) (node (node (lf 42334217805837) (lf 3441003) (lf 792718203792261146) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 918828889097732140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874249) (lf 1008926170412744794) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 918833289358835764) (lf 999889284209819684) (lf 1220629)) (node (lf 132503030833297) (lf 8486529193584326639668) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 1130522262853320712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 909801896888844296) (lf 2040053) (lf 2040053))) (node (node (lf 102815008792731) (lf 14362435670) (lf 1071957873766760504) (lf 102815008792731)) (node (lf 66524279136309) (lf 9150503897146556252218) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457864) (lf 1130494776270176282) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244303) (lf 8191102043237306908684) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3375437) (lf 6272631657866327261206) (lf 1335443)) (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 1117004865827848268) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130525564072607792) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 96764002959392) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979607107) (lf 1035951066711900256) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 693629111553441800) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295408773) (lf 1008906381418037302) (lf 8191183122324250886182) (lf 14295408773)) (node (lf 6863008549520194945170) (lf 8486340043499488362550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 1103478675124649996) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7010429357724455305228) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 1080987063388209159) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 9150611983537613340730) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14564368585) (lf 138000520839200) (lf 14564368585) (lf 14564368585)) (node (lf 3244315) (lf 8191264172823892541452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 82470352060438) (lf 11074084997)) (node (lf 1035927981531652258) (lf 125354795368476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 8486511196778003169364) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 1130522266477199422) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695903) (lf 963856087935844363) (lf 747687703466000420) (lf 1695903)) (node (lf 8707709976289488486540) (lf 7896026217641687826484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 9150666049822886068324) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 6789149491433807593480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 12482723851) (lf 828755795293700138) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 8043744286519220420662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1103473178103300116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 6125012663782550487052) (lf 2056381) (lf 2056381))) (node (node (lf 4228128799) (lf 15435874315) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 8486457146985404858440) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1103478676735262756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 693635711844433940) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576452) (lf 3318163) (lf 6493992588950267789338) (lf 109960827576452)) (node (lf 7046733833) (lf 8043600165833586163756) (lf 7046733833) (lf 7046733833)) (node (lf 15503909059) (lf 9150566962934502342742) (lf 15503909059) (lf 15503909059)) (node (lf 66528037642343) (lf 134704670638160) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 7231952429390097743908) (lf 11879456905)) (node (lf 12819243183) (lf 9150503893848021368884) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 137997836353544) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7969786148149640167432) (lf 2023669) (lf 2023669))) (node (node (lf 101165137297544) (lf 1080976068271767563) (lf 8781532981377116962864) (lf 101165137297544)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716439) (lf 137998775877654) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 909804095509102604) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 6715389547731715719196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819325087) (lf 123158724870216) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162959) (lf 1130500274633703462) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506485) (lf 6493992585651732906004) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 81370840432660) (lf 286731)) (node (lf 6778363941) (lf 8265042150715703230492) (lf 6778363941) (lf 6778363941)) (node (lf 13624713411) (lf 8412724216084984234060) (lf 13624713411) (lf 13624713411)) (node (lf 15101313240) (lf 1130522265135022122) (lf 15101313240) (lf 15101313240))) (node (node (lf 86321394720901) (lf 3211631) (lf 8191183115727181119514) (lf 86321394720901)) (node (lf 6862972516324592599178) (lf 7896161321232462676012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101532535098593320968) (lf 1035947768177016922) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1630361895557480490) (lf 7453115184498247565320) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182981046450943836164) (lf 1008905281906409524) (lf 765703203097755686) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 8855473082258443518004) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1130534357481406472) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023543) (lf 1071931485487497224) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 1035947770391609434) (lf 1071964470836527172) (lf 120409073885339)) (node (lf 12416639157) (lf 9150539925943575281722) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 1130507970409906202) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195157) (lf 8191120057635816423436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3539277) (lf 6789149499130388987926) (lf 1089541)) (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 112713432342723) (lf 136353133035596) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 1130507972423172152) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 3187075) (lf 111057654333472) (lf 385055)) (node (lf 130304007577771) (lf 8855446056262632734764) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291233317385788735498) (lf 1080987063388291168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 74773770272776) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136348821) (lf 918836587893719098) (lf 8781532975879558823974) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 102266795671606) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8043744303020015894674) (lf 1130514566540247052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032793) (lf 7969660049559096819724) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305586188) (lf 15033171979) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 12483117114) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950553) (lf 16442327072) (lf 16711950553) (lf 16711950553)) (node (lf 3490077) (lf 972854492306014220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 738675003700281370) (lf 13221601413)) (node (lf 7046750245) (lf 1116978477548781596) (lf 7046750245) (lf 7046750245)) (node (lf 7822338331541218279556) (lf 123159530176596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 1130534361105285182) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 1026906486276390940) (lf 6494019616045590200356) (lf 1140957193)) (node (lf 3288719403) (lf 8855256909476329340980) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 9150666050922397696102) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186156) (lf 7969741112153366380552) (lf 16175186156) (lf 16175186156))) (node (node (lf 118209782210711) (lf 1008916274136809479) (lf 909820588586516522) (lf 118209782210711)) (node (lf 34638441930775) (lf 9150548930943806783542) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 1103478675661520916) (lf 52232775720983) (lf 52232775720983)) (node (lf 137455329968316) (lf 7010456379322219577356) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 6375596059) (lf 136347495776267) (lf 6375596059) (lf 6375596059)) (node (lf 1548445) (lf 116561655005256) (lf 1548445) (lf 1548445)) (node (lf 1126020317460381850) (lf 1103486373316771876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309867) (lf 738671705165398036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3391845) (lf 6272640667264605274138) (lf 352267)) (node (lf 7046897673) (lf 7822257251347178405932) (lf 7046897673) (lf 7046897673)) (node (lf 126458200129730) (lf 8855446079352376918102) (lf 126458200129730) (lf 126458200129730)) (node (lf 8121032807) (lf 16845176912) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812111379) (lf 1026915279751708683) (lf 855774096133701668) (lf 1812111379)) (node (lf 16040452267) (lf 9150539922645040398388) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1130494775062216712) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7231952413996934955016) (lf 2007219) (lf 2007219))) (node (node (lf 118759605059720) (lf 963886874261880843) (lf 999895881279586352) (lf 118759605059720)) (node (lf 100617327796375) (lf 1116992771199942710) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1130500273559961622) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 6272631652368769122316) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455658000) (lf 9150359765465805717532) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 105015911309471) (lf 9150611991234194735176) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708973774) (lf 1103489671985922086) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424567) (lf 738671709728833556) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1071938082557460500) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8043699236229295472668) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 1843416) (lf 1130504673351368752) (lf 1843416) (lf 1843416))) (node (node (lf 95118293049477) (lf 3482023) (lf 765702099425329184) (lf 95118293049477)) (node (lf 837765199679471754) (lf 9150539918246993887276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118760746287240) (lf 14630600794) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906676941) (lf 666607513789169672) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295408787) (lf 1116991672963498036) (lf 8191147093527231856678) (lf 14295408787)) (node (lf 12550840499) (lf 12080463924) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1103466580496564236) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 1080983766665396314) (lf 118754235842640) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 117660227125306) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 1130525562596212762) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162391) (lf 7231952416195958210572) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 855766399552307222) (lf 4630585349)) (node (lf 6912663591) (lf 119857237147676) (lf 6912663591) (lf 6912663591)) (node (lf 125907840311491) (lf 8855401042256591503444) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1130522266074546232) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 85771235328007) (lf 122052770775072) (lf 1187979)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 131956428636256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 7010501413119470108680) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256632915856606773254) (lf 1008908580441292858) (lf 972868785957175334) (lf 10256632915856606773254)) (node (lf 103916265447603) (lf 8043699250522946633782) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531272257522516036) (lf 137998105378828) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437720) (lf 5682272791614206427148) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86321998758028) (lf 1080989262411497483) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816351084699) (lf 8265060189303468556360) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 138003608223776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 8781325800401094754324) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 855768595756744730) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 136349911810076) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172896167501956) (lf 8855473099850629562452) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577847527) (lf 138001863475268) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214731785) (lf 1080949681804935196) (lf 765702101975515172) (lf 2214731785)) (node (lf 3154468903) (lf 8855274923874838855732) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 16107044970) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175169712) (lf 6494019600652427411464) (lf 16175169712) (lf 16175169712))) (node (node (lf 14563860629) (lf 1080973869248479243) (lf 8191327239711350259754) (lf 14563860629)) (node (lf 93694038668630720082395158) (lf 8855419040162426601526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1103492969312894996) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 7969687071156861091852) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 1138794) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 9150548940839411433544) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 134701180911652) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506477) (lf 855765297221861396) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1400971) (lf 3539301) (lf 6494019610548032061466) (lf 1400971)) (node (lf 1400875) (lf 837764095804915756) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 125358687682646) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161893) (lf 134704670769240) (lf 7584161893) (lf 7584161893))) (node (node (lf 12013707411) (lf 94567328989228) (lf 8191237164420267802660) (lf 12013707411)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 1103483072902791176) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 828737105206640648) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 1035944471856726100) (lf 7453367412465659838520) (lf 50029725442067)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 137998776270870) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 7453223273088327909388) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 9150395794262824747036) (lf 11208532131) (lf 11208532131)) (node (lf 12819308721) (lf 1080973869248757832) (lf 12819308721) (lf 12819308721)) (node (lf 1008928926440472734) (lf 1103503965637296166) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277113) (lf 6789167512429386874900) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 8781442893991406600212) (lf 90117)) (node (lf 12013854883) (lf 100066027552796) (lf 12013854883) (lf 12013854883)) (node (lf 12752191664) (lf 136352864600136) (lf 12752191664) (lf 12752191664)) (node (lf 6510338129) (lf 1130500274902138922) (lf 6510338129) (lf 6510338129))) (node (node (lf 42334217707533) (lf 3539303) (lf 765696604417376282) (lf 42334217707533)) (node (lf 58827831861283) (lf 8855337969871575646252) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121098345) (lf 1130534363252768862) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013756563) (lf 11543863340) (lf 999889283538616356) (lf 12013756563)) (node (lf 16174686383) (lf 8486511179185817124916) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418185) (lf 1130514566271811592) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 7969876220142187741192) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 14228217940) (lf 101162049732664) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 7822338323837052616762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 134700509429786) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 6789149493632830849036) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3195211) (lf 999881586956828694) (lf 1204363)) (node (lf 125906229436549) (lf 7896161312436369653788) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 8855473095452583051340) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 138000521101360) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 3539315) (lf 91264834125856) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829040083011) (lf 8855464099248444571744) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929895) (lf 666607518621007880) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147990677) (lf 918834388870463542) (lf 7453313359374526644262) (lf 12147990677)) (node (lf 12282388627) (lf 7527109351664846848054) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1130493675819008012) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1026943867054456843) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 119859250413626) (lf 2039993) (lf 2039993)) (node (lf 123709622493385) (lf 137999715434528) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326231) (lf 8781478918390379118604) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 8191264178321450680342) (lf 4630814725)) (node (lf 126455515504802) (lf 123155772080156) (lf 126455515504802) (lf 126455515504802)) (node (lf 117111478853765) (lf 9150566961834990714964) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260004) (lf 1130511271360757822) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1433739) (lf 900805696709787676) (lf 7010510435711887654948) (lf 1433739)) (node (lf 6936768500368374268044) (lf 9150666019036560490540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1080989262411546724) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 8781388844198808289288) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 1080966172666970123) (lf 7453277332776530870314) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 8855392018564662329398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 137998641659924) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 675616916899020812) (lf 2056411) (lf 2056411))) (node (node (lf 1302559) (lf 126453166194790) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 7896161336625625464904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1130494776941264932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 6789095454835348815892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 84669374922778) (lf 9740205138888510980100)) (node (lf 7046832165) (lf 9150395803058917769260) (lf 7046832165) (lf 7046832165)) (node (lf 15503843529) (lf 9150666041026793046100) (lf 15503843529) (lf 15503843529)) (node (lf 66527500755045) (lf 134703731245130) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 819749699509993516) (lf 7453277329477995986980) (lf 5436219409)) (node (lf 7449600047) (lf 8412616116499787612212) (lf 7449600047) (lf 7449600047)) (node (lf 129756131000460) (lf 1130484879457419272) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 765686710423339016) (lf 811059) (lf 811059))) (node (node (lf 14563844233) (lf 1008918476045942860) (lf 8781478938181588418608) (lf 14563844233)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 137998642249748) (lf 135804250415255) (lf 135804250415255)) (node (lf 3252619) (lf 828739301008474124) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 16643981323) (lf 14966841503) (lf 14966841503)) (node (lf 1432179319744348190) (lf 1008916274808094792) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025195735) (lf 1130534359360454692) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 1071938082556870676) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 909808493958610964) (lf 155655)) (node (lf 8338730055520019054755) (lf 9150422815860589019164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570601027) (lf 117661435084876) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 1130511270018580522) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 7231952423892539605018) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8855355984270085161004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745161) (lf 8855446081551400173658) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 5682227753418909384712) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801187861) (lf 954862082686615563) (lf 1071946878650482724) (lf 46732801187861)) (node (lf 16174686353) (lf 8855464075059188760628) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 1130525561388253192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 909801898499457032) (lf 2007269) (lf 2007269))) (node (node (lf 120407194837147) (lf 1008926169741606923) (lf 972885277557784644) (lf 120407194837147)) (node (lf 8120639543) (lf 112162668904506) (lf 8120639543) (lf 8120639543)) (node (lf 12691900407449987498056) (lf 1130496975293464602) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260687) (lf 747674510937079820) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3440973) (lf 7231862349700968775702) (lf 1597587)) (node (lf 1026919682161262724) (lf 116558702215196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 13691076684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 134701986414640) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 253969) (lf 3449251) (lf 101162049536032) (lf 253969)) (node (lf 1351106279510409228) (lf 119858310889516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 8855473106447699329120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 693629116385280008) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295670933) (lf 100064887128118) (lf 828753597881057318) (lf 14295670933)) (node (lf 1482805) (lf 837769593363054646) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1130500272888872972) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 7231790286609372577804) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1279039888305635348) (lf 1080987063388209163) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 125356808634426) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711885013) (lf 138001057775648) (lf 16711885013) (lf 16711885013)) (node (lf 3277083) (lf 909804097522712588) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 972859989864153110) (lf 13221568645)) (node (lf 3288653861) (lf 8855473069064303984668) (lf 3288653861) (lf 3288653861)) (node (lf 125907840311429) (lf 1008922871877861460) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 963856091493089308) (lf 8191102056431446442020) (lf 1695919)) (node (lf 8707709974640019669132) (lf 8264961099116549947444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 131956697071716) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 7010510420318724866056) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429905047) (lf 12483387450) (lf 7969822195638356869162) (lf 14429905047)) (node (lf 9002857885867424645268) (lf 8265105215404137693238) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 1130494775867523092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 15436177510) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 954873079279550536) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 1130500274499485732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195179) (lf 7969687075554907602964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3342687) (lf 6789140494130157486106) (lf 1138699)) (node (lf 3825606665) (lf 8412535047308448284716) (lf 3825606665) (lf 3825606665)) (node (lf 15503909071) (lf 119861129461846) (lf 15503909071) (lf 15503909071)) (node (lf 62129454243913) (lf 134705073340496) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 96766755176584) (lf 981879282806915079) (lf 828752496758816804) (lf 96766755176584)) (node (lf 16040468655) (lf 112162266251316) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1103472077786349576) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 792708308187611144) (lf 2056437) (lf 2056437))) (node (node (lf 118757323341960) (lf 1117004867103031372) (lf 909823887121399856) (lf 118757323341960)) (node (lf 135802102669479) (lf 1035927976967716918) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038103) (lf 1130493676490096662) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 76971182915596) (lf 3350935) (lf 3350935))) (node (node (lf 1297089471455674396) (lf 8043555121041219354652) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12819292335) (lf 8486529204579442917448) (lf 12819292335) (lf 12819292335)) (node (lf 123710025162911) (lf 1103483074916057126) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 6789140490831622602772) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 1071938082557263892) (lf 286739)) (node (lf 6778429477) (lf 8412616103305648078876) (lf 6778429477) (lf 6778429477)) (node (lf 14161584323) (lf 8486511192379956658252) (lf 14161584323) (lf 14161584323)) (node (lf 15101313240) (lf 1130525563669954602) (lf 15101313240) (lf 15101313240))) (node (node (lf 95118293082253) (lf 3285391) (lf 828747000811290650) (lf 95118293082253)) (node (lf 783720904639398026) (lf 8265096202707324796972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564270277) (lf 126458467762266) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 630578719991365640) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981059645083369476) (lf 1026919680415924276) (lf 6789194543922755797030) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 9150620987438333214772) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 972852293282758664) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 119853881704459) (lf 972888577166475338) (lf 120409073901723)) (node (lf 12416639157) (lf 116560715481146) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043093) (lf 1130514567479771162) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227925) (lf 765688909446594572) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3178833) (lf 747680008495218710) (lf 872488965)) (node (lf 3691307043) (lf 117658213859356) (lf 3691307043) (lf 3691307043)) (node (lf 117111478853827) (lf 8265105231896812109908) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727339076) (lf 1130514569493037112) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647199) (lf 3219847) (lf 122052099571744) (lf 647199)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 1117015860944126048) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 6125057697579801018376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283269) (lf 954865381221548043) (lf 8191264187117543702566) (lf 117110136283269)) (node (lf 11363446580124630417428) (lf 8265042165009354391606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 137998105182220) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 8191020978444014092300) (lf 8121032761) (lf 8121032761))) (node (node (lf 86322065875085) (lf 15033524320) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 9150666026733141884986) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 16844980256) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 999876090070286348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 747682203089240090) (lf 11074183301)) (node (lf 3825606695) (lf 10469851164) (lf 3825606695) (lf 3825606695)) (node (lf 8412634141899923931268) (lf 8486529211176512684116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400238713586335782) (lf 1130514570298343492) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 2214731789) (lf 1035913685531148316) (lf 6789167521225479897124) (lf 2214731789)) (node (lf 3288719399) (lf 9150404814656219037748) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920055308) (lf 131956831289446) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 8191102041038283653128) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870386419851410) (lf 1008916274136809483) (lf 8191264189316566958122) (lf 963870386419851410)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856315822162) (lf 1130500273425743892) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 991345) (lf 7231817308207136849932) (lf 991345) (lf 991345))) (node (node (lf 4228112407) (lf 136348770959466) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 8265105225299742343240) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375405) (lf 747678904554356756) (lf 3375405) (lf 3375405)))) (node (node (node (lf 614411) (lf 3424613) (lf 6789149501329412243482) (lf 614411)) (node (lf 10920940896786848202788) (lf 7896044227642150830124) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 126458200178888) (lf 9150593984532266614870) (lf 126458200178888) (lf 126458200178888)) (node (lf 7047274569) (lf 138004682096720) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 7453367401470543560740) (lf 1812127763)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (node (lf 1695947) (lf 1130496974085505032) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 7453313342881852227592) (lf 2056439) (lf 2056439))) (node (node (lf 118759605043336) (lf 981901276328181844) (lf 1071953475720249392) (lf 118759605043336)) (node (lf 105015642742935) (lf 12214681654) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130504671606538262) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 6789140486433576091660) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 860289795624386718) (lf 125357748158536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8265145767599913156766) (lf 1130514568285077542) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522871) (lf 6494001592850987663380) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 6272586621870053474326) (lf 1138821)) (node (lf 125906229436579) (lf 8265060165114212745244) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 8486529206778466173004) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 3359091) (lf 828752495148040224) (lf 112710479093893)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 131956025983066) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 6051198663690790535176) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626131) (lf 12080021515) (lf 792724800862027814) (lf 99516339626131)) (node (lf 12148170915) (lf 9150666023434607001652) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1130488178260787212) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 1117012563684425818) (lf 122052770775120) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 8265123232001670463546) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 134700510019610) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 7453313345080875483148) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 7453367393773962166294) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 9150548947436481200212) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1130525564609478712) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302673) (lf 774704907143184412) (lf 130849266532384) (lf 1302673)) (node (lf 130304007577765) (lf 126455380754476) (lf 130304007577765) (lf 130304007577765)) (node (lf 927853687049044106) (lf 136354475212896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 7231862342004387381256) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10256777031044682629126) (lf 1026922976333217803) (lf 8781623047872106397734) (lf 10256777031044682629126)) (node (lf 101716973740197) (lf 8486421108292781178934) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522515988) (lf 1130534357749841932) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 7231799293808627335180) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103364630364308) (lf 1080989264223535204) (lf 103364630364308) (lf 103364630364308)) (node (lf 9224227824150620029098) (lf 8412634141893413404744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275530) (lf 16442523680) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 693635708623208468) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3391835) (lf 882790193923620890) (lf 73735)) (node (lf 7046897703) (lf 6715425585324827770924) (lf 7046897703) (lf 7046897703)) (node (lf 13893181635) (lf 9150621005030519259220) (lf 13893181635) (lf 13893181635)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 8191120070829955956772) (lf 3288473609)) (node (lf 4228243499) (lf 9150422829054728552500) (lf 4228243499) (lf 4228243499)) (node (lf 129756131049668) (lf 16643981418) (lf 129756131049668) (lf 129756131049668)) (node (lf 974947) (lf 6789167505832317108232) (lf 974947) (lf 974947))) (node (node (lf 12416376969) (lf 1080973871060746312) (lf 999892582744703018) (lf 12416376969)) (node (lf 93696104730989123407855654) (lf 9150566945342316298294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967054551) (lf 1130514567077117972) (lf 14967054551) (lf 14967054551)) (node (lf 3187075) (lf 8191048000041778364428) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 1117024657037197323) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148527) (lf 117661166649416) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 1103500666968145956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 909808493555613716) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1663115) (lf 3359079) (lf 6789167515727921758234) (lf 1663115)) (node (lf 32438747504683) (lf 9150422824656682041388) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 126458199326806) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 138003205652568) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 1080958476085461003) (lf 882795693897973796) (lf 14161191059)) (node (lf 7583703085) (lf 8855419039062914973748) (lf 7583703085) (lf 7583703085)) (node (lf 1958095) (lf 1130504670667014152) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 8781478916191355863048) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 116555346771979) (lf 882806687403638840) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 7822320309438543102010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1130525562327777302) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 738667310071709708) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 98966515908636) (lf 11476967587) (lf 11476967587)) (node (lf 12685090993) (lf 1117002666804592712) (lf 12685090993) (lf 12685090993)) (node (lf 1004422578034032798) (lf 1130525563401519142) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359035) (lf 7231889370199221420052) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 828743702276407316) (lf 155653)) (node (lf 15235080355) (lf 7379535384781250838556) (lf 15235080355) (lf 15235080355)) (node (lf 12617973936) (lf 8486457149184428113996) (lf 12617973936) (lf 12617973936)) (node (lf 53332689952801) (lf 1130504672948715562) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42333143932933) (lf 3359083) (lf 7969759136447480545306) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 9150485875051465343020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 136353804124246) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 134706147213416) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161240211) (lf 819754097556504628) (lf 90166933454884) (lf 14161240211)) (node (lf 11879686289) (lf 9150593965840568942644) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 134699301863432) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 882780300735184904) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 1008923970718318603) (lf 972878681561825336) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 137999044313114) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7231871351402665394188) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3260747) (lf 82470351667222) (lf 1335435)) (node (lf 810742502000967812) (lf 8265096193911231774748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1103500667773452336) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 91266444738592) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 981879283881033772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 9150612004428334268512) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 675614713043927048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295474325) (lf 954863185889493046) (lf 828753596270444582) (lf 14295474325)) (node (lf 12550824099) (lf 8043618185729653817398) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 6493920523659648335884) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 123152416636939) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 137999849668640) (lf 15101272277) (lf 15101272277)) (node (lf 3162395) (lf 855760901994168332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 909809595080851478) (lf 9463472261)) (node (lf 126456052375714) (lf 8486529180390187106332) (lf 126456052375714) (lf 126456052375714)) (node (lf 125907571875973) (lf 119860995244116) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 1130514569895690302) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695883) (lf 918820095219302428) (lf 7231871364596804927524) (lf 1695883)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1117018059967381604) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 6272640657369000624136) (lf 7584211025) (lf 7584211025))) (node (node (lf 14429642899) (lf 1080966174479351866) (lf 792726999885283370) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9150539923744552026166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070630109380) (lf 1103472078591655956) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056379) (lf 693631310576697356) (lf 2056379) (lf 2056379))) (node (node (lf 2214846491) (lf 1080990363735162982) (lf 2214846491) (lf 2214846491)) (node (lf 1548475) (lf 8265096218100487585864) (lf 1548475) (lf 1548475)) (node (lf 122610245066907) (lf 1103475378200330276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7010456383720266088468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907717) (lf 3162463) (lf 1071941381091754010) (lf 9731907717)) (node (lf 3825508361) (lf 98967589650476) (lf 3825508361) (lf 3825508361)) (node (lf 15503909065) (lf 131955623329876) (lf 15503909065) (lf 15503909065)) (node (lf 57731273498697) (lf 138002266128458) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9731940489) (lf 837764092583575563) (lf 792723701350400036) (lf 9731940489)) (node (lf 11879702699) (lf 9150485879449511854132) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 6789194527430081380360) (lf 679987) (lf 679987))) (node (node (lf 14564139157) (lf 112157300195339) (lf 855780693203468336) (lf 14564139157)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 1130534358286712852) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 855760899175350284) (lf 3260675) (lf 3260675))) (node (node (lf 999903581552459926) (lf 16644137080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325111) (lf 8855446071655795523656) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195727) (lf 1130496976098770982) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 8781559987581718446100) (lf 548871)) (node (lf 1351717) (lf 102265050841116) (lf 1351717) (lf 1351717)) (node (lf 6644342851) (lf 9150566957436944203852) (lf 6644342851) (lf 6644342851)) (node (lf 6510288929) (lf 1130514568553513002) (lf 6510288929) (lf 6510288929))) (node (node (lf 81000833945388945089052676) (lf 3506539) (lf 828746999200677914) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 9150503889449974857772) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532535098593321028) (lf 123159932829786) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1630363545429098538) (lf 630578716770140168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801122309) (lf 963869282075574283) (lf 6494019617145101828134) (lf 46732801122309)) (node (lf 1080961229026328720) (lf 9150611980239078457396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298487312) (lf 134699302060040) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 972852292208951304) (lf 2007253) (lf 2007253))) (node (node (lf 102814874558611) (lf 1008926172627337306) (lf 107759119499332) (lf 102814874558611)) (node (lf 8120639541) (lf 7896161328929044070458) (lf 8120639541) (lf 8120639541)) (node (lf 12691900407449987481672) (lf 1130500273828397082) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293455) (lf 6789167508031340363788) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3457357) (lf 8191093041535610290198) (lf 1597603)) (node (lf 8412526040113556504708) (lf 8043744272225569259548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9150666036628746534988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 138000521297968) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3473785) (lf 104460584468512) (lf 385041)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 9150621011627589025888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143398363182) (lf 738665108095631368) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626117) (lf 12214951990) (lf 8781478932684030279718) (lf 99516339626117)) (node (lf 31339638464533) (lf 8855274924974350483510) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 1130504670935449612) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635340) (lf 1080987065200279648) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 126456320278586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930377) (lf 138001460477984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440925) (lf 999876089399083020) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 999881587628425238) (lf 10000375941)) (node (lf 3825524773) (lf 9150620974244193681436) (lf 3825524773) (lf 3825524773)) (node (lf 125908377182341) (lf 8855446078252865290324) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 134702925938750) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 927837191354318986) (lf 981870490002604060) (lf 747687705076613156) (lf 927837191354318986)) (node (lf 8707709976289488437388) (lf 8412535051706494795828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920104516) (lf 136354743648356) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7583965233) (lf 7453232278088559411208) (lf 7583965233) (lf 7583965233))) (node (node (lf 118208171532435) (lf 963880277192015879) (lf 828755796904312874) (lf 118208171532435)) (node (lf 1499191) (lf 8412679167994082541622) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 1103475377126588436) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007229) (lf 6493947545257412608012) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 131948912394251) (lf 2080595991) (lf 2080595991)) (node (lf 1548469) (lf 8855392028460266979400) (lf 1548469) (lf 1548469)) (node (lf 1126021967331868826) (lf 1103483074781839396) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244331) (lf 693635713455046676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3514795) (lf 7231862351899992031258) (lf 106507)) (node (lf 7046897713) (lf 9150404810258172526636) (lf 7046897713) (lf 7046897713)) (node (lf 117661570236610) (lf 8412724221582542372950) (lf 117661570236610) (lf 117661570236610)) (node (lf 7584161895) (lf 138003608223824) (lf 7584161895) (lf 7584161895))) (node (node (lf 1204243) (lf 981879286095626284) (lf 8191183121224739258404) (lf 1204243)) (node (lf 11745452199) (lf 8265096207105371308084) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 8781442887394336833544) (lf 2007267) (lf 2007267))) (node (node (lf 118759605059732) (lf 13690830859) (lf 972874283515314224) (lf 118759605059732)) (node (lf 105015642841255) (lf 8855473083357955145782) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650839) (lf 1130494776001740822) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 972854491231813644) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 8264916049926136627228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819292319) (lf 1026930673317609544) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 1130504672680280102) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 7231862348601457147924) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 8191327227616722354196) (lf 548883)) (node (lf 55528894341157) (lf 9150485866255372320796) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 8855446073854818779212) (lf 15235326147) (lf 15235326147)) (node (lf 1843422) (lf 138000118644778) (lf 1843422) (lf 1843422))) (node (node (lf 112710479126669) (lf 3309935) (lf 8191237158922709663770) (lf 112710479126669)) (node (lf 837765199746654346) (lf 8412670155297269645356) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490495625) (lf 1080983764853407834) (lf 13490495625) (lf 13490495625)) (node (lf 16175177933) (lf 630578721601978376) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537312403) (lf 1035926879670681652) (lf 7453277330577507614758) (lf 10537312403)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1130484879725854732) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 999873891047030792) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 119856096428122) (lf 999910174930747466) (lf 120409073868947)) (node (lf 136901614297269) (lf 8855401027962940342330) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564384981) (lf 137999044706330) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 7453277316283856453644) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 792716004769005590) (lf 1409359877)) (node (lf 3691372583) (lf 8855419025868775440412) (lf 3691372583) (lf 3691372583)) (node (lf 125907571876035) (lf 8412679184486756958292) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339044) (lf 134702523088952) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647215) (lf 3416479) (lf 6979977248) (lf 647215)) (node (lf 130303739125925) (lf 123156845821996) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416455883) (lf 15033253984) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 6493992579054663139336) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7822230220957683957892) (lf 963872580610506763) (lf 909818391173873702) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 9150485880549023481910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972369477) (lf 1130525561656688652) (lf 48933972369477) (lf 48933972369477)) (node (lf 8120901689) (lf 666609717644263436) (lf 8120901689) (lf 8120901689))) (node (node (lf 103914386186389) (lf 125351439925259) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 131953878499386) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150593986187843240136) (lf 134704670638112) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178785) (lf 1071933684510949388) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 765696601867157530) (lf 13221666949)) (node (lf 3288653833) (lf 9150666010240467468316) (lf 3288653833) (lf 3288653833)) (node (lf 8412670170696942895236) (lf 9150611997831264501844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911075) (lf 1103500669115629636) (lf 16040911075) (lf 16040911075))) (node (node (lf 3288473613) (lf 85771235967004) (lf 7010528450110397169700) (lf 3288473613)) (node (lf 4228259887) (lf 100067638165556) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 136354877866086) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 747672311913824264) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10134659209) (lf 1035937874786959432) (lf 909820590197129258) (lf 10134659209)) (node (lf 34638307680279) (lf 8486484158687564480566) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110882003) (lf 1130507970007253012) (lf 122610110882003) (lf 122610110882003)) (node (lf 991329) (lf 7453178237092054122508) (lf 991329) (lf 991329))) (node (node (lf 6375596055) (lf 868359) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 8412679177889687191624) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 765693303332274196) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155211) (lf 3457381) (lf 8191102050933888303130) (lf 1155211)) (node (lf 10920940896786177097736) (lf 8043618180232095678508) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 126458200178882) (lf 123159664394326) (lf 126458200178882) (lf 126458200178882)) (node (lf 66528037642341) (lf 1103503968992739416) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 882795692287361060) (lf 10134659219)) (node (lf 16040452263) (lf 8265105214304626065460) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 828737103596027912) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1008922871206674443) (lf 7969849224932702535736) (lf 1269787)) (node (lf 135802505322663) (lf 9150666024534118629430) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 1130507970141470742) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 7010501415318493364236) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 7527082315773431414812) (lf 2885984291) (lf 2885984291)) (node (lf 12819341497) (lf 9150620998433449492552) (lf 12819341497) (lf 12819341497)) (node (lf 1008928926708973726) (lf 137999850012710) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178809) (lf 6789149498030877360148) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 8191048005539336503318) (lf 1204357)) (node (lf 99517413499013) (lf 918820093004709916) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 8855464088253328293964) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1103489672657010736) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 3391859) (lf 882795691481792544) (lf 112711552835717)) (node (lf 26941055131685) (lf 8412679162496524402732) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 136354072559706) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 6124985639985762959368) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670547) (lf 12080734260) (lf 8781442903887011250214) (lf 117108525670547)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 134699569905676) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 666609712812425228) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 14630469643) (lf 130849266532432) (lf 8043618171440365453450)) (node (lf 1515701) (lf 981886980462428218) (lf 1515701) (lf 1515701)) (node (lf 136903762043081) (lf 137999044902938) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227927) (lf 828739302619283468) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 882787995705966614) (lf 2483134469)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747322053) (lf 117661971955796) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 134702523285560) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 810733704162213916) (lf 6272640672762163413028) (lf 1433745)) (node (lf 130304007577741) (lf 1080958476085968940) (lf 130304007577741) (lf 130304007577741)) (node (lf 981897982156300426) (lf 1035953265735155812) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080995317645164718) (lf 7453223270889304653832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256777044238822162438) (lf 1035930178205564986) (lf 999890383721447462) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 9150503894947532996662) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1130485979774369812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 7453160222693544607756) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103364630364300) (lf 1117018061242564708) (lf 103364630364300) (lf 103364630364300)) (node (lf 9224227824150620029082) (lf 8486421118188385828936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224275482) (lf 16845176864) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 6051225691885624573972) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3440987) (lf 909811792090497050) (lf 188423)) (node (lf 7046750217) (lf 6862999537914772619308) (lf 7046750217) (lf 7046750217)) (node (lf 14430052547) (lf 126458065109076) (lf 14430052547) (lf 14430052547)) (node (lf 16577781927) (lf 138002265931850) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957257) (lf 10469212171) (lf 765702103586127908) (lf 5435957257)) (node (lf 7449468971) (lf 102266661453876) (lf 7449468971) (lf 7449468971)) (node (lf 112713499443340) (lf 136355548954736) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 7231889363602151653384) (lf 974931) (lf 974931))) (node (node (lf 14563860617) (lf 1117002668079775816) (lf 7453313364872084783152) (lf 14563860617)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 1103500665894404116) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 738667307118886924) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 1117024658312331376) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148511) (lf 8265123239698251857992) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 1130525563267301412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 81369229426708) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155085) (lf 3408231) (lf 7010528444612839030810) (lf 1155085)) (node (lf 58827026571307) (lf 102266124582956) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120437257) (lf 1117010363385987158) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 1130534362850115672) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403111059) (lf 1080958477897957420) (lf 909817290051633188) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 9150566944242804670516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 1130507969201946632) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 855758702970912776) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 1080980466318344203) (lf 882806689014251576) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 7896107285733515526202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 134700241584150) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 7527091322972686172188) (lf 12013838499) (lf 12013838499)) (node (lf 104466222612656) (lf 13422641224) (lf 104466222612656) (lf 104466222612656)) (node (lf 1843297) (lf 134701315325990) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 765693307493105684) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 855765300040679444) (lf 286725)) (node (lf 12013887651) (lf 7527109337371195686940) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1130507971483648042) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217674757) (lf 3391851) (lf 765696606027989018) (lf 42334217674757)) (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 8412724223781565628506) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032777) (lf 138004682096744) (lf 8121032777) (lf 8121032777))) (node (node (lf 7748434236364146507923) (lf 900818886352863243) (lf 8191327236412815376420) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 123157382692916) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 137997836746760) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056518695862450) (lf 8781532959386884407304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421711769747) (lf 117654858416139) (lf 999900279326097464) (lf 87421711769747)) (node (lf 3825655861) (lf 8855355991966666555450) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 1130493676758532122) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211535) (lf 7453232280287582666764) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342667) (lf 1071939182068498454) (lf 1597579)) (node (lf 1026919682631049378) (lf 8412670146501176623132) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042054213) (lf 126457528238156) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1130522265537675312) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 909820588183601184) (lf 7527046286980976582794)) (node (lf 1351106279510458380) (lf 8855419034664868462636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979639883) (lf 125359358771296) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 675614717875765256) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925125) (lf 981884783653765174) (lf 7969822193439333613606) (lf 12147925125)) (node (lf 12550824083) (lf 8412553067204515938358) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1130496974353940492) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 123154631311456) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 138000118136864) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 882782499758440460) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 999881586957221910) (lf 10000343173)) (node (lf 126456052433063) (lf 9150611967044938924060) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377247941) (lf 8412724220483030745172) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 138001460625470) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433759) (lf 954848892238331932) (lf 7453232293481722200100) (lf 1433759)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 15301689444) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 6494001586253917896712) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282224791) (lf 1116994971498381370) (lf 7453313361573549899818) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 116560447045686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070630109332) (lf 1130493676355878932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056429) (lf 6051225687487578062860) (lf 2056429) (lf 2056429))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 8412670170690432434248) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 1130496975964553252) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 7453178241490100633620) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13490069641) (lf 3277151) (lf 6272631660065350516762) (lf 13490069641)) (node (lf 7046897701) (lf 6863008545114027376684) (lf 7046897701) (lf 7046897701)) (node (lf 14430101699) (lf 136353669906516) (lf 14430101699) (lf 14430101699)) (node (lf 7047274597) (lf 1130534361910591562) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879456909) (lf 837764098019508268) (lf 8781442902787499622436) (lf 11879456909)) (node (lf 11879702695) (lf 109963242962996) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 1130488177992351752) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 7453277314084833198088) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139145) (lf 112159515033676) (lf 882802290967740464) (lf 14564139145)) (node (lf 105015777091735) (lf 9150611981338590085174) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1130488178931875862) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 882782497342226444) (lf 3285391) (lf 3285391))) (node (node (lf 1297054836638056464) (lf 6641602571436743295004) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819325103) (lf 9150593976835685220424) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 1103478676869480486) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 6272631656766815633428) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 999880487445594132) (lf 155659)) (node (lf 3557138469) (lf 7527172387765978988572) (lf 3557138469) (lf 3557138469)) (node (lf 1614019) (lf 119860458373196) (lf 1614019) (lf 1614019)) (node (lf 6510223393) (lf 138000118448170) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 7969822186842263846938) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 112161729380396) (lf 102816082649251) (lf 102816082649251)) (node (lf 12101532535098123517960) (lf 125358956118106) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1630363545428901930) (lf 7231754255613330292744) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10182836931262867980292) (lf 981883684142137396) (lf 6789167522324991524902) (lf 10182836931262867980292)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 137997836943368) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 74773770665992) (lf 2007221) (lf 2007221))) (node (node (lf 120407060603027) (lf 1026940571136852058) (lf 972885278631592004) (lf 120407060603027)) (node (lf 1405189058262908980) (lf 8855392020763685584954) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 123709622509781) (lf 1130504671874973722) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223)))) (node (node (node (lf 873787397950750852) (lf 3490125) (lf 738672809240461334) (lf 873787397950750852)) (node (lf 1026919682631049348) (lf 8265105201110486532124) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926681115943860034904068) (lf 131955086458956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139264581) (lf 1130534360165761072) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385035) (lf 3539321) (lf 107759119400992) (lf 385035)) (node (lf 97318390292621) (lf 8486511174787770613804) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 126458870415456) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 747672307484590088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670533) (lf 900822184887795723) (lf 855775195645329446) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 9150422830154240180278) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569875) (lf 1130507969470382092) (lf 14698569875) (lf 14698569875)) (node (lf 8121147481) (lf 666609716033650700) (lf 8121147481) (lf 8121147481))) (node (node (lf 1279038238836817932) (lf 1117015860944044043) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 1116994970223198266) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 138002265882656) (lf 15101272265) (lf 15101272265)) (node (lf 3473693) (lf 76972793921548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 1071939182069088278) (lf 11074117765)) (node (lf 2617548809) (lf 126454307012636) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172896167502018) (lf 9150593983432754987092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012188368994) (lf 138001460822078) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1187857) (lf 1008892087766876188) (lf 8781397866791225835556) (lf 1187857)) (node (lf 1433647) (lf 819754095341912116) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 15435907174) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107185) (lf 747672310303211528) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782145171) (lf 981894679258415176) (lf 882798992432857130) (lf 118209782145171)) (node (lf 34638441930791) (lf 8855401025763917086774) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1130496974890811412) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 6789095450437302304780) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 131950724382826) (lf 4228112411) (lf 4228112411)) (node (lf 1548461) (lf 9150539933640156676168) (lf 1548461) (lf 1548461)) (node (lf 1126021967331803290) (lf 1130504672546062372) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260715) (lf 8781343814799604269076) (lf 3260715) (lf 3260715)))) (node (node (node (lf 221195) (lf 3375461) (lf 738675006653104154) (lf 221195)) (node (lf 7046832137) (lf 100067101294636) (lf 7046832137) (lf 7046832137)) (node (lf 126457663258818) (lf 1008923971389489238) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500755017) (lf 16442523728) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 828752498369429540) (lf 1543675923)) (node (lf 12819226795) (lf 8412670159695316156468) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1103473177297993736) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 7010591485112017682440) (lf 2007251) (lf 2007251))) (node (node (lf 972878684649324680) (lf 13691347020) (lf 8781623053369664536624) (lf 972878684649324680)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1130496975025029142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 6125057699778824273932) (lf 3383707) (lf 3383707))) (node (node (lf 1297089471455674384) (lf 8412490002516081475612) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105015911309487) (lf 8855464086054305038408) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099679) (lf 1130507971215212582) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 738671708118220820) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 999880488116797460) (lf 548899)) (node (lf 99517413499043) (lf 109961632350236) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663171) (lf 9150593979034708475980) (lf 1663171) (lf 1663171)) (node (lf 15101313240) (lf 1130534359763107882) (lf 15101313240) (lf 15101313240))) (node (node (lf 112711552868493) (lf 3342703) (lf 747687700647411744) (lf 112711552868493)) (node (lf 837764100167843978) (lf 8855392013067104190508) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564270217) (lf 1117012562409242714) (lf 14564270217) (lf 14564270217)) (node (lf 16175177901) (lf 5682263782215928414216) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925139) (lf 1080962875944468532) (lf 7969786164642314584102) (lf 12147925139)) (node (lf 12282405043) (lf 1116991671688314932) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 1130485979237498892) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1071931485487693832) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 1080983764853276683) (lf 1071967769371410506) (lf 6862900449933387776138)) (node (lf 1515703) (lf 9150548933142830039098) (lf 1515703) (lf 1515703)) (node (lf 123709622509769) (lf 1130522264061280282) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326229) (lf 792710507210866700) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 828744801788035094) (lf 2483101701)) (node (lf 6912598055) (lf 9150566931048665137180) (lf 6912598055) (lf 6912598055)) (node (lf 117111747289283) (lf 963886875604074580) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 138001057972280) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 118754235842592) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 9150611975841031946284) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410282221763) (lf 9150666047623862812768) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 6789140484234552836104) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1237015) (lf 981886982677020730) (lf 91266445082662) (lf 1237015)) (node (lf 1387139475112755220) (lf 109963377180726) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972254741) (lf 134699570495500) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543862660726840) (lf 8781316788803793485836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 103914386137229) (lf 125353654567012) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 134705073340448) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 675621314945531924) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 828746997589868570) (lf 13221798021)) (node (lf 7046832167) (lf 131951865233436) (lf 7046832167) (lf 7046832167)) (node (lf 8412670172895966150788) (lf 125358553464916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 134703328591940) (lf 15504007335) (lf 15504007335))) (node (node (lf 5435957261) (lf 1080949679992307723) (lf 7453250307880231714852) (lf 5435957261)) (node (lf 7449485359) (lf 7527109350565335220276) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871693) (lf 1117024657037197418) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175186096) (lf 8781397851398063046664) (lf 16175186096) (lf 16175186096))) (node (node (lf 12416376981) (lf 109958276907019) (lf 93465468338218) (lf 12416376981)) (node (lf 34638307581975) (lf 981884781439172662) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384979) (lf 1103489670777962516) (lf 14564384979) (lf 14564384979)) (node (lf 925793) (lf 693631313797922828) (lf 925793) (lf 925793))) (node (node (lf 6375858207) (lf 868363) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 963880278534307912) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 1130514568150859812) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 828743699054985236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1269899) (lf 3506533) (lf 747682207518474266) (lf 1269899)) (node (lf 10920940896786848186376) (lf 8412553061706957799468) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1646665) (lf 9150611998930776129622) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1130525566756962392) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 94565113888779) (lf 7969876235535350530084) (lf 10403094675)) (node (lf 16040583343) (lf 9150548929844295155764) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7969822176946659196936) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 1008922874092453972) (lf 855785091249979448) (lf 32437673631771)) (node (lf 135802505322647) (lf 131953610063926) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1130514567211335702) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 7231862344203410636812) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 8412526031313100505116) (lf 2886000675) (lf 2886000675)) (node (lf 12819341489) (lf 126457259802696) (lf 12819341489) (lf 12819341489)) (node (lf 1008928926708908190) (lf 1130522264866586662) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227961) (lf 747678908983590932) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 693636812966674454) (lf 1335429)) (node (lf 125906229502117) (lf 9150503880653881835548) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 9150611993433217990732) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 3424627) (lf 90166933094432) (lf 112711552966797)) (node (lf 26941055131661) (lf 8855401020266358947884) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174317131) (lf 8486529217773582450784) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080994217999302828) (lf 6272559592575707807752) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117110136283283) (lf 837769590141796359) (lf 7010591501604692099110) (lf 117110136283283)) (node (lf 12550856883) (lf 136351522422836) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 137998104789004) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 14630871130) (lf 999917871512141912) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8855419042361449857082) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1130534358689366042) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 8191183108030599725068) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 882787997316579350) (lf 4630618117)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 8265123246295321624660) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 138001058168888) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695889) (lf 819740903416971292) (lf 6494001601647080685604) (lf 1695889)) (node (lf 103915460010125) (lf 1116987273641803820) (lf 103915460010125) (lf 103915460010125)) (node (lf 981896882577490058) (lf 8855473108646722584676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 738665111048454152) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10256777044239291965446) (lf 102261695397895) (lf 1071947978162110502) (lf 10256777044239291965446)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522401300) (lf 1103466581033435156) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 675616915288408076) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 846763051944411276) (lf 15301640203) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150619963546) (lf 9150503904843137646664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558297154224209946) (lf 138004682096672) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 6125012668180596998164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3473755) (lf 84667764310042) (lf 319495)) (node (lf 3825606693) (lf 8264952087519248678956) (lf 3825606693) (lf 3825606693)) (node (lf 15503794371) (lf 1117009263874359380) (lf 15503794371) (lf 15503794371)) (node (lf 1108016365720846502) (lf 1130522267282505802) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 10470121500) (lf 6789194542823244169252) (lf 3288604689)) (node (lf 4228243495) (lf 7822320306140008218676) (lf 4228243495) (lf 4228243495)) (node (lf 129756131049612) (lf 1103458883646619656) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 7453250292487068925960) (lf 974899) (lf 974899))) (node (node (lf 14564139159) (lf 13422911560) (lf 7969822198936891752496) (lf 14564139159)) (node (lf 93696104703966975552176150) (lf 8486511180285328752694) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577667287) (lf 1130525562193559572) (lf 16577667287) (lf 16577667287)) (node (lf 3219847) (lf 747674506507845644) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 16107044875) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 119860189937736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 134701181108260) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309873) (lf 972858889278324756) (lf 3309873) (lf 3309873)))) (node (node (node (lf 24740152582149) (lf 3424615) (lf 7231889373497756303386) (lf 24740152582149)) (node (lf 58827831877675) (lf 7822320301741961707564) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 14362165334) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 134705073422430) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 8191264186018032074788) (lf 12013723795)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 1103489669972656136) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 7453367386077380771848) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 1080980468130512980) (lf 909828285167910968) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 9150485882748046737466) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 137998776467478) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 8191093036038052151308) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 819740901202378780) (lf 15235063971) (lf 15235063971)) (node (lf 12752224440) (lf 9150666034429723279432) (lf 12752224440) (lf 12752224440)) (node (lf 53332690018385) (lf 137999850209318) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 7231916391796985692180) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p41507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c3c38825016e0034255427b897e496c70b8dbf24a6499405d81e303be076c7418d811b3e27a45348abd04f549ee3d58893104909ee02e80710e8a49c405b827b04fa2ec293cc7b503d149c6079805d24e149966df92650e9249ec93c8404a4ff1d24541527ba4ca49bc93d83731c0239043a4927f080a03a412c8d10a4ff496c70b84bf11824994937927b06e6380416c805f1b7e494c720807124fe094c94382e91c5d23063a4874500ea01dc0de88d504fe2302943c0cd09ca4a160f39283816e4a0691e87b4a4ff49ec6df874901a6036469d8d1100ea011492280a124fb05540dd527ba4ca49bc1a68dbf24a61d246c0805d080a491c09c87990eb61ed493c8abd03cd49e60d092771b3e29a40d280e71a7549de3a2874324eb01dc0cd4a6994d2069403a8d3aa4df1d243a2926987e60ba42025265a4ca0fe47175265a4b6385c25f829d1bc60a7c69d804f00ea49941ce8dbf24d2344493781a1014249b4533526f80b6037c92982d100e249bc0f181df03b63a0c6c08d9f13d249ce07980b724e31e143c387890eb61d7c3b187b50f4e1e740f481810bae04ea937c74507e649b61b2926b84aa3802934c04f00ea1d240728225014200a40b081bb24cf076c9205265873a12fc92d8e170e9202f406180c705e60ba47008e2f053a0a7c6f18d3b009e028412a8d11044a058401492410375498e3cf88930f85497e3cc88b10ee149560f3810f11d71edc3c8c8b30f2112fe47584bf15721d243a286ff0de61bac92a83f324be0e447208343068a014c11481f91c020dfc12c81551a21497e1138a650426378a92ac4bf05e60ba47008e2f04a6092c7208de314eb0e7411348eba4be1d0c47688eb24aa496c70b80bb03c6077c0ed8e831b02367c0798a7511f9498645b889aa4bf1d0c0f181db1d06367c92ec5b911f9496e3a2925780f2495a923c0ed01e6491a8e9c07b23a549663b487c4910f22d444352458e8a1d0c922525785de0a52113c227003e08ba92acdbf24a7070c3a28743038a071c6cf8d8100ee4912928c5f71d05491607e819ea47b22c43c24a759b3e36fc53489e900de1d143a185b9154a29d414081810f4e1d7c3c380b7157b03847394a698342068c0d28d651a7627b602680a093d31d0c27688fd9846399a25fc4bf05e60ba47008e2f04ae3a1a25fcabd097e299c3a283f303c6076c47e8d1124a239041fc8e2f04aa0984700924d1bc523f647e806913d236fc6cf8e830e92059c0b08e7d0c2635940dd8601034627b24f4c7470df61bac4f492450c81299e3a28a5b817602f41f949e99c821d243a287430dfe1bac1c6838b11c6299c5348a5b068a045c09189e9033a48f2928c26504b2378c700924f85e649360fc8240957b1d1c37d86f30dd6190c3208e870e76015c1cf83f9044a38bc0fc82571c0112fe25f86f30dd60e6c39d4aa785e62a2e0fc8242950703a420248fd8e8e1bec37580490096191a25fc7470df61bac320924d249e23f436884be91fb1a0c74344bf8e862a0c47e8abd154e10fc21a84bf1515493e3438e86a49b1bec37587470c86190402b9245150a3a1c3a38e730da212245618d110d964714717524591fe1d0c5548abf087e10d4922524b881e48ea924c021005a0892923d2411b3d491654684bf897e1294733524381d20c32920c7450e8648fe03b819ea47b05ec6cf523b8dfa1bcc237847109f215ba91cc729072e052c190837c8fe71c3421e85448edb1db43f95219a4321fea91bc203040a1c1a91ac3d123fd48ce38485a70e7148c60a5837e835705ec0d5522f915248b645a87e2a4531c3c914522b8e32154a914c3170689489e391870907321cf2912d1d9005d488e0278228a4430f2c091921e8fdb22dc3f6521f8e120c641d08344a43b04940dd521b8e1a147c2ca81250a8d486645b87e0a42f145c29d489f913e1b9a421c8ab108521663a786d48edf1dbc42c85baa42b0fe436b52138b621862908c86110da200a41fc83f241f22dc42c520d82f60eb2905c7090e714826373885d1156227a903c745077a0efc19282928f5b1eb43f2c8ab0fc948161d183fea4070c2c18180cca40308241788292a3ff02540de51fd8df61bb48d951fb85da0a4a8fcc699088e136a8fbc70b0a8947d62ba91f38a2a14e28f8c01d005611428f7c1fd03f647a28f6c3bd23d247ae03c81fb05de0a4a612c4172379308e03d84f3082e130260ecc1d1846198433a8c24984730b43318c22983b307c60e866918350f063a283c9078147a63a283c0a3cf02ec05f85f6a3cb13e40f0856b0be5478e1e78750a3c311bc392846ca3bf224c3cf51dd878e0c641a151db818a00ba8ecc1fd03fe1c1a8ebc4f308d9475603d8d0b23a713d426051d18da21b6417591cf89fa03328e6c6f50e0215ba39fc71f0e7d472e273850c90cb22c443251c98e8a2eda3a0c7090e81471e3a28bb0a38b03a403451c3822e470610b802ea37f0bac35e51bd80f613cc25c45f59a0616e468545f18bea03242f851bb8a5214ac38286ef068646e6111821b005d46de1eb8750a36b1bf437791b387a21d42438c8b510e146c634e8750a35f1c1437b81d903b60df28d6c4a50b8146ae0828198987330e4626857718e130e62bd8581187146a62918525005d469e10082ed049146962eb85190b7512362bc85010919468e2818507182d) (q (ReplayFast.packedGroup 6 0x14426084daa5c34b849748d150346346a974c1a9034a3502970cd431b0a069c68f52d1870a1d2497082f725d205841ce92f303b606ec96889f2a5e71d1497752d187b21d0c3a2824b14fa2aac532817b25a14bc619f8224a5df0e5c1f952ed9b5e071c6bb52d186264b42975c39d04494ba612a82571a1d4b1e9638d67038a35a2973c1c31b4e07140e38d8b1a5635ba972c28725c702dc25f87ca8f9322c43e452e184621bec379839714de08e432f8abaa5bf1d0c6118e0ca5bb22943e052db827235ba96cc24b04aa33b2966c7b9256722943ba47638e86308c681475b84f60b5c00692d50ec64acc3ad81df1a5636246d281c502b6055c6788d4b00b6068c942475b801a4acc3b18d6d0eb6071c6d252b38e8a01ac03780711b1237940ed92b28ec7037c6d2475b801a35b402e827b25aa0b5c05b87850f121d6c3b187b50f3a4b646f28da5259a01743a1813b0a9e07bc2fe85f11bf6175c64c8c230d1237ca96cc74500f20bbc14c81fb1b86098c6ff52d7984637ca96ac4eb1be94b4e02e80b725520502966c0ed01e64b32968c32f24320eaa967c8b70ff54b369338d88a59703241f952c98e86308a963c1c7039a36123f1c7e3065d4b16459877ca58718d4930c6e724c221ba960c04f01414afe45987caa56b13e495a52bd8f0a22c43bd52bb80ea0114050476b816e1dac3c752b98f1202da95bc4f50bf54ad63a1929ea567490417792b180520a62957c2ef05314a7e2b585faa48b1d0c2778c231c3d34ae03b92448ecf01743b3475f81da03cc9338d8a801b09ec006875f1cf91da63b480b6954b03cc3b349eb80ba04e23afd28d24b60bcc3a487450e860d941f98241018203240e181e303b600b40f981f9037a1304552875f1b5236346958dcb1c0638a470f81a50b720a844f5475f80ba4a8c94f92af0ebe0a7414f8d22a55f0b5c6d78d311b26398406f81a509e249ca94fc749037a1d0c6938dc71b16369c7068e13054606942dc89ea954b077c060925b253e35ba006c2f3001a07e45528e7ca55b4aa405b47678ece02da955c8a50f394aa63ce88a50f111d9e3b3878a8fbf037471147698f1a0bf43b487dea54f4a9c6cc81d51acd4a9e0e681d11af54a963448d76a54701bc0388d8aa543038c06d8d06a4f722c43cc527380ba49ca929c0b7247b48f43b8400d801a1d242028e4185e62a961b28240801b1d243a382f300ea2094162827b0e86007c014802d24ce494c05d80c90386078c05280a1098206ec26181a1001a077c720400d8052499c0f987490e8e0bcc41282c500e20b74950805d001a2a946c68e291c3e03cc27885b90d1212bc93d81808f57224c3d54aa584c2097c14e875f1c660584681475f85ba01c43a184ef0d122a9414387cb0ebe1e1c05b80df1b0a16e46dc400d9b96361c6d18ddd1bae03cc06f800ca4a71d24179874524a60fca950c7490e8e0bcc41282c50e8a4a7c1f9836506e635cc6b8825f1ad54a7e0149267005a1d0c06481e303be13046b88d6b1ace35dc6bd829d0d1216e45524e419c8235ba73ec749080939066d38e031b16384c70680df05ae01bc079800d89e216e400648258e8a4a7a13dc7490e8e1d1413d882500ea39f494c82f31c820b1494fc20105314a760d081e69c8339f41fc8e411bc6099c74352999cfa378c70082511d0d2af655e8dbea52b1f0c3b3c7670f3e04e273ec82504f60acc15c8e171c5e01c41688e7d0386078c0ef81db1d0636046cf8dbf13d2017406f80b7252a380406f825504a63444720929924e14a6e120834d027139f673e81a124ee367c412827b057238bc94a8e0104aa094c6888e41253305846df81a31ac94a56412827b05721d2417981f90482494e1b28404a4a3073409c524785e60dfa73ecdbf104a09ec15c8e2f0e86494c06f929501960bcc700805f2532344494d834d04a639041b381671b0239f492381390f321d6c3da81e90bfa1804928529ba52a0bcc70092991a22017c065882504f60ae471780df24a60acc70b82d100e21d0c937815b03ce36043da92470eb61e143cc80b7027627a42a785fb1d054a66412827b252a0bcc70082b904aa38ba3dfc8b10f7d4a56412827b05721d243a283f324db0e5c2024825904a030493648259a7609ec9468dbf01a60ba40368749252a385c412926d03c6077c0ed8e831b02367c0de81a501e601744f4925324e202dc16c8e0104820d3409c879b0ebe1e9c0bf828114a549b613d928d1b7e0ba469d829b0e8a0fcc1a6926d0342069493b8d9ea4db034c929806d03ce1ed43db875b0ebe1e643be808b0002001401d80330272359468881551b0120963a4874704f64a541658e171a764a346df80d324a60ba4036926d005207e49338e011b3e017c16c81a5250e34ec13d8dbf0052499c6cf81a5252a385c3a48747059607e470082d900be00b4069925300da1d0c06481e303be13047418d811cce27a407985b910494a5e45987a6a52b09ec94682e90e8a0ab414c802924ce378c13d829b1a7600f46df80d324a601b46cf81a501164a4e3be92918ebe4a3e3db81e6a51b1d243a3874505920b3403c82ef251149b613d87490e8e1d1405c80bd060a49b4164928b859a4a260fd8298a4db09ec1828e2f14ce1d24072840524da3442932c4e71ce520960c080b70f4e12fe4598786801b06043d387ab0ebe) (ReplayFast.packedGroup 6 0x201c40588a510d21f043c6823b016e192c27889e926d70bac35f5369a6d2367a9a3c1fb268d4da61d38e16a6cf130470f4815914a20529b2c1fb05914d8e03a8745055e0a529b0d22f26154d7e95e80b6a6bb013c159935b83f608929acc787016d4d5e17586d0a6ab03646d2535381e203bc6c48d2b1ad94d460e19277258d4d3e70183a71c354d3603c8272a69710d48dc5349834206942ec8d2ca68f1d1403c82ad052d4d1696681e6a68707e4720534180a607e4112530f8df61bcc987533f80b603440458063267b4acc3bf533b81e604e299cc3a705094cde3aa8be8a66b14642eb85bca667175c653532d80e20a12995c6b126431d1c36847e3916a1f8a98fd24101ee070298ec0770e921d0c3a2801d00a6013c99552c185ca0a62139c74504e5365e117849d00c20e5c6a0cd2b0dfe1bcc0b492e906f91ff645a87fc93ab016c06c81c703ce04e4412d2ab0f711276412849d1a821d246cb89d519cd365e11788251b1a09ac1cb8d8e93ab05842024825893a350411787430dfe1bcc412804701d201a40b0816302aa365c6c28d6706fa0fb44ea8d992506118498e52838e861daa4eac6f30dfa4c82412cce7104a0fe46c782711b3922462a785f11b31209611786ff0de620941cb837c904b12749938d408ff720f440687828ed718642f8449d845e0e5c3a484050e92042424e8d8f03760cb46c385d90d5f4b8452945d980ea039c15c92c0893b042437f87490dd60d1458c43db8ed620f2139c20105da0a62117c749250608bc0dd87fb14a61d0c64c8d4107b20ffc37586fd073a2c640858c610a8e16942ca8cb50be231fc2eb8d98845f1fec8e39283093a2dcc69580770e920f6420086eb0e861bfc1ed89d704e6224406380c903ba35ec1178d6d048e209499182410c9635bc1a48d6b005a07cc58c820f09822b041438d77060e1f2c27686bb11661abc6c0422f9a5609cc44880bb00ee1d241ec84010e861d144ea819d0382176469580770e920f6420083ff0dd61bec3a3804f057202941ce83a319b608bc320843f1afe1a1c5fe49d5817634ac69e8077003a061c2ec8a530352345c15c80a0912334ac139874907b210041ff924100521f1c6b685d9073a066a2eccd6b04a235fa139c74907b210041ff835704e6490401485d90f8f0b9c12045d9873a0e8c58c819b19b6370c1078ac1060e4c32139c35700ee1d243a18745018e09cc0e08a53033a00a41208d4b03523492139c1dd0176031c1ab8d2b00ee1d241ec84010dd61d0c37f86fb0e8e1d141398a53033a00a400e82410142028c6a582b90692370c58c82130216331c63084470c8d09ce1ab89d513ae1d241ec83ff039206841398d4b265a37ec077816719e203640f385d90f724aac09d427386ae0c543a483d908020be41ff83850dd61bfc37d874726460d2458c88911582083c19787e70746336c44c87c704e619f498f4891a6460d5c18a82f9060e33644488cc7042619e419782730fce4cc644c87c691231bac37d87470c85127694187fb238e0f643a486eb0e861bfc3a28b7307b632644ec89d7080236146958d6906ae36941738247104a4c8c120864b1b4e0d246d18029005a07cc58c820f033a067c560828703820324183809f0f96130435d8c2b116636bc6df849d0d5f2244357532fa606336a91ed23d00c54cae0e0819ca5071fec3a18745265601dc69580f7033a49040ee932e8bb31d0c1ed8c990bae17640f6d28303d94cbe3a483d907fe1d0c37986fd024a0e8c0b2856f0c2632646308cdb18fe32d42bb85d71ced4cb630986f30dfa15bc6b68da51bf637dc2a8860118dd4cae3fd83d90e9210043fd83d92652339c995825904ca4cb2995cd8f02ca4caa996cd8726463622995cd971b0a365430c860b19694ca63a4816107fd4c9e3a4932582ae0ffa991c2e724991fee8e387fb16e54c7630c85f6833701dc3a18745033e066c3a48029003a03dc98e8224a64318042a885d50ade184c637531d8572070270cc75b1bd1216e45a885a8ff70c5437586fb0e8e386466d838b263a2c641d587fb116e1f84197820d04264c7e3218cc6a63b0e743a486eb0dfe4c7270cc9d90e86326418a87490dd61bfc37987451c320e141c3873d163216842d8834518fe17c465a81170246175c0ce8d98a63b38c46c792e9068938663a486eb0dfe1d141d587fb116e1f841d18e311b1e076c97483f3068a0bcc1748b191bda3864125832ea6371e3405b53199b2234ac6ba53179ae634ac6c74841916a210298ac31306614c4e18983aaa6230a64703530f8cbe13ec35d530d8ea63362985c313065d4c2672284ef1ca14c1603b874526094c1e0ed83f2a60b0a5c14a8029018e4902981c755196934ae0ec8d2aa5ff01dc3a1874525fd4c0603b87430e8a00cc01a8d2f1aaa4bfe07b81b303394bf66c586891b2517d62fa8ce6a5f71b6435d52d1a5a20be473e52f985a20b4c6f252f789fa17da96bc4ed25ad4bd63a281df06ce0fca979c0e525754ba607b9266a5a30be4968875b05ee1d2497981db25d206ec090816105f21d6c97a92f704c2343a97bcdff05ee0d9412081f91bc14bd6131826f19e233b40fc92f0a5d327cc06480bb01824ba40b089ed25ea4bdc0d28ce904de36f297bcce704de367297acce104de34e24f6c0bb018227b2974c7430e8e4b8405080a70042))) (q (ReplayFast.packedGroup 6 0x201c4f6936f1bca37de16d83a707bd1d6609b83e303ca03640e180c700b61d646c48def00de03cc1a88ded260234949ba81a10346352c4f6829b26de379416d83a7101617646e18165006e07d46fb82850f9a1f2c45288b30eea1e743db8063027615e40f7536fa6c60acc9b75375a60234941f18d8901b2070c06380c100b61d1472183a71bca0a649b181fb26df37a41308dc2a6030f8c6c4806f01b2070c06380c100b61d140d281e71c861eec1d388931bca1e0414a829b0066022a721c0f300de4c040bf4759826e0f8c0f280d90386032402d87490e860d5c6c8931100de03cc3ac81a1037606f40f3804d08021ee43dd88a511261d843ba879d107204ec2a785f10bfa390c031801908ee101c2364e438176031c06080370072374c72182b9014a0c3426184d50d82391c8e58e448eb30d5c988813726a61d6401980371a5e374c2ec825526e51d661f18d9101e601bc09b81e501b2070c06480c100b61d0c031877111621d643cc80190276101c2a784c10be2391430c84091c864d56249846ca623031c060874503e607dc9885353826e0f8c0f28e47090e4d4c2ad8e48a6a711dc064847d1c864cfe207846ca6031d0c3d487a7114a22cc3ce87b702764bfe0f4854f0bfa17c2947c1650c31350e0198d42a48b192c35f4d43834a022a3bece17268e378a354c1c30192031c6e581f705b202dc11d92450c961afc71743e38386032406380c10e861d140ee86a907c64a3c3be8dfb1b4a4e5c6f2930505320a6c014802d033a13040d08df300e64e549aa81e713aa1eec9a988931a961e0497f808b1a491df606480c7269a4e646a193910ef9350e038807325bd1df69a681db0386016c3be8e071b4e03649808d43016d4c069a680c9018e0b8c9c78e169a870f8c9a68da701b24a3c9cd477da70a4a3c1f181db0386016c3be8005260204e416d92ac8efb4e1494783e303b6070c06380c100b61d0c3a2877d033a00a407681390f3e224c3c580b705b60b74121865b1ca11df60ed81c30192031c02d877d270a350c05b931d85b60b749c78e509a874a3c1f181c300b61e143c488b1114a1ed43ce813901de4dd468f92ff1a851df60d081751b2e076c0e1805b0e9201f406881c10efa0a6c13e82a1016e1e1445887b526de0ffc0fc931d25e11df6068928f07c6076c0e180c900b6022c99f877f0efa11dc45288b30f3a1e1c09f80b70a9e0b6c16e8e510cb611ca9ccd34d251e0f8c0ee81db0386016c7258db91c26036403882db273202dc9cdc7850f1222c445287b50f3a4dd29ccc1dd0e864a7694e93779846398294ec0c9018e13bc9c78e82a51f4a3c0ee834d0d5237ec9bb8ddd04d23a02947c6a90386032406380c10e861d1494e93551b4a4e549cb8de5260a0a6414d8029005a07ec0ce84c11b8606846f98073251e22cc3be808b1a4a4d8c1308de8a72f1aa49ca92d703b637bc9aa81c300b601c416d80b70f0a22c43b88dff00c612246fa5395806600d469292ff1a954e4e02d80390906018a96bc74325ad4a7606480c7253a4e4627889e9271f196c35f538d85c6385a9bdc7431846375a94ed29d269a0d340ed81c30192031c060805b0e861d141208029005a067426081a11b5e391470680d900e20b6c942529da69a0d340ba8d97253a1a249bb93799b8e09a470a5377818e493294ec34d018e090412381f90cb6378c1348e8687c734ac1f1834d1afe4a741378d7087c734ac0ee8d7b26ee076c6ba86a91ada4d346b782db1ad203640e1805b00e202dc3c5889310120f8a9b8c6050a1d0f8e0e183e2a53b34ac3548d6d264635ac1348d7e8d5305d46cb81dd03b634ac0e180c70182016c3a186ff0de61d141188383253a1aa46b48d751af6036416f9377271a4de49b880b71a2e1e143c38033116222cc3bd875d049e35ac9a38d6f03ee4dec0ce81a1011609fc598538d83b6202e3a484008d53018440586a901b24a846d446a990164a740ba8d9703ba070c06480c700b609541278da91b961aa4449879f0f764dd29c1c4f113d14e066118dae9017093c12e9385253a07740e180c9018e030402d874527020b7c9c1938b1b8e37749b182991a4607cc036880b07c54e2e9a38e14a713224c40453879b4e4d1c6d1538581b203746d95383a53a05d46cb81dd03860324063805b0d52224c3cf87bb1b7a4dd60e180c100b61d0c3a29374a7034a740ba8d9703ba076c0e180c9018e030402d87430e8a36b46e980d9268e381c35488930f3e1eec9bac13903ce03b49ba529d83b64a741ab937f84ba393a9bec605250302dc94081eea53b076c3a484011a564dc468b803303ba35ec9bb81db1aea0b7c6b480d90386016c0639379016e1e1c459875d0f0a22c43da877b02ea365c06087430e8a08cc9bd929d03394dee6958d69019203043a1802b01da03dc26080191a7a35dc25181a901194dc669581dd1af64ddc0ed8d7505be35a406c81c300b6031c9bc80b70f0a22c43da824f1ad64dc42ec537980e201b46b793631a2d4dde3a184ed184635da9bac1a103394dce70d83571ae14dc60d08d2b0386079c6b4536f8386079c6d146a985b207dc038878b0f8602dc11d864b0d521afc4f48e82a6db1d141749306a51303cc0e68071074e0d5c0bf933b25561ea225fc019016e12fc3ae47d190d21f426e5c7451b96380c03c92889017) (q (ReplayFast.packedGroup 6 0x4a8c0e180c900b6068c0d292d709de4b246bb8d5b1a6217644f68dd7053600dc0fa82850f9a22943b087750f3a00640319381080e11dc2a7846ca5af499447e5273a5be13bc70b42899abe078c1ef934d272a0a243acd27126f50a266af939502f606841f183df269a4a8c0e180bb0182016c3a180b70f0a1e1c3c488b1116622943da87a70f96208c3ce8de318461d646df87991b5e370c34484ad0512130c044829b014e347a3acc17902f606840f08da907c60f7c9a692a303861d0c0d181a50eb24e042a785f10bfa07ba3accd3d1a2e17643ac4de387c60f7c9a692a30386016c05b878511621ed46d492d70bb24de26afc3e307be4d3495181c300b64e3494e939703ca4e5413d82dd016e1e1445887b51abe378c0f38db89bc7357c1ef934d271a0f8c9cb81e5272a09ec16e929d2546070c3a185b9184636bc9398d769abf0f8c1ef934d25464a740e1805b271a4e5c0f2939504f60b7405b878711661f2c3a181a102f6357c0bd81a107c60f7c9a692a31b524a740e1805b271a4e5c0f2939504f60b7405b878711661f2c3a185b9184636bc0d181a51ab634c42ec89ed0536378a9cbc3df253a4d349cb529d8192031c3a1938f27064a729cbd38d03be4e4416d83e32546070c02d80b70f16224c40493969abf36e461181a3034a39846af8d350d1227b414d8288a72f4e4416d83e091fb1d0c47e539587be0324063938ea7231d0c7258c230b7239129c6d2df0b72384a9bdce0705ba394297fcd4325fe4e026b5cd731a2e17641328d6a9bc70f8c1ef934d25460a1414481f51bc61a249bd5301a602369a6a7cda70346353a9c3c7b503dd1d666b78d171ad627b40fa8758a703016c09d53758c0a2e9a9b7c3df269a0f8c9b3cd9726934bf46cf44b18d1212c2980c1c303cd4b5e1ef934d1b4e0f8c6c581c31a4e06940f3527185b64e3292ed2b3106d389e3448bb09b870b6c1d38015002e0614254828a9b530f7c06480c70e9227a435d800d0801350e72581e11ae927a63a386d8900f1e1405b43df87be369406c83e31b1201bc6a181c300b6201c6fd92d7016e1e1445888330192031c4f486bb0d8237fc6fa86050912143a1efc3df100e35fe12e8e809aa713b472e43df87be0954127825d07c636746de88071c5a1d0c3a28de10c2a39c461193470c0a399470a85b9074e2e6a1efc3df03be4dfa6a1c3df03be350c16f937e9a870f7c0ef8def05b60b546f28de9268e37fc1348dc293d30f7c0ef89e916b32d6417082e31bdd2d6670082df1ca127a69c283df03be201c06380c10e8a2d647008dbf1ca23a0c4f48e17053207ec1278de293d30f8c6cf806f0386016c4f480b70f0e22cc3e587a701761d0c1d381f7050a0a6c534925d03052d669c283df03be201c1f1874316b237ec7258d991a86384c1d38d5309de4dda6a9cd431c2607dc1f18d9900de070c02d8743016e1e1c45987cb05161a249bb4d43818e03043a28299173b07ec1278ddc96b30f7c0ef874908020f8c3a18b9d1b2e36245ac83e31a474d1c1278d86973b2e746918da5049e4e1a691c4f1270a070c02d806f016e2e746a9878b1126219c3c288b10ef60f8c06380c10e8a35fc69185b91c1a0a549b1829b1a8634c2691c1c30bba181470783e3018e1d243a19363268e06f451c81a5049e348a6bfc7490e8637cc6f285b926c606f469281a51471354e06480c701821d0c3a2849b098200b414c92de973b13c49c281c300b601bc05b878b112620241ef81df0e86308c0e1874307c2354c72243e1874e0f82352c68917390f7e1ef86a49aa716e4696c6891931201e1ef81e10d4b35b412e8d7e87bf1bfc379813707be1a9440383d9070634b26a5c74309de4e02696c3e31b0a093c12a83570e8a36a49c388b5874e2cc244ece05268e373a403c3df1b5a0f7c352825904aa36ac1fc8da88f33078c6d6475b916a2274373475985360a12354c8a50f3a4cea352cda507bf0f7c35286a907f237b41388dfe8d530f7c35280c9018e1d1c6f48e7d25f61d6a352c1e301b20f8c0e180c90182016c3a186a50d521d643dc87bb114a224c3b0878b0f32095411a82331b1a38a403780f3016e0064276840726cd1e6606c81c300b6000c12a82351c5202dc27692c91c3d1d660e180d903ce07bc3a486a9080a078c1f182551b1a38a40d186011aa6059471346a98d4a0d4c0f183f91c761aa41278dce8d530f8c6c7806f01b2070c02d93472692381493882d9016e13b49648e328d4b0f8c12a86a51b1a09641fc8d8e8d4b070c12a80d900b601bc079933b13aa1e7c0d081a511261e2c3e1824f0d520fe435282591a591a962ec82591b9d0f7e06c83e30386016c3ac8d4b04aa0f7c6c88e1b01e64cec4ea87990342069445893531a5e1dc403185d9006e374a1efc1c30eb2352c06380c100b61d243a282df049e09743528295260203cc99d89d50f3a06840d288a5100e10041ef83a71a4e17646e3530187c63672352cd4b0eb2093c12a81370dfe1bcc1c183e30192031c3a186a51b2e36346c39347060e1aec6cf8b5998464bf2352c1c301b20b7c12780c9018e016c3a4874300de03cc99d89d50f3e1e7444988a50f16201c2008307016e0f7c35d83a702f61df45ab86a516b1352e3ac813707c607940e180c700b636246f780f326764c044ea879d1a4a06840d188a51a96) (ReplayFast.packedGroup 6 0x1422728c07b0e86130420884bd0e8e0b9c72880cca72b0d5c598537ba59a07ba9bcc25504ba38b2250c1cf00de12829bac25d1ce1378e02d8de2a6e70bd497d536f89fa39ca6b8c05b26e604fc6b8417982f202d49b1c74309f2293a3bece1700f209cc700824f0ef94d4e17a938ea64f02d455252919bca09547014aa58e8613f4527c5fb0bee156c30c44a181e60d5c96941798e86308c0bc43e1a67635ea0bcc3e102f20374736417d85ca4d8a0bcc17d07c23a0c73084ef00de05d405a805b0e8a05e47258a4f1c260b742508dfb05e60fcc1a68373254e2a943ba44a187c212845cec3f92521293e3a2807904e60bbc5ce417982fa0f847418179269a352c709417982fa0f8474184ef00de073c02d82e3016e1e1c45987cb1bf605e47098689074e07dc145417987c237ec0be8e8309de01bc0e7805b05c602dc0bc84a184aa38a20bcc0790f0e22cc3ae878511621dec1f0806f00b61d141729363052a0a6469a829b03e600cc527808b094205e400c52ff8822394607384e29aff037473943e18e86308c1f04d5584f639423efc0db0fbd293e019808e9013295c52986a3149d0f860be85b927060744037805b1cba03741f082cf016e1e2c449880925fe38346bf8e4505e60ba46aa52ff818609cc1728d5487c316e472e80dd02fa399c9c181d100de02d402d874507c6383416e80b70f121e2c45288930f3a20241f0931d1c8a0fcc1a692fea63b0e9c719ce5d0e8a18549ba8dae87c337cc1f08e331c890f8e3a283e29c67096412a8e3307f2387a6bfc5b91cce0f860e882dd07c105f60be8d7f05d60bd471482551bf535fe27d817d271e35fc6fd5301838a36e297fc37326761dd294ec74504e62e720bec17d05ea0bac2dc874318463552939c8330a15355670f89e984aa37ca0bec0b50e861d1c27d86bb02fa01ec25e8d55098105f627d86bb02fa16e405a87451cba27a490186151b5e39f630289389aab10440668da909c51d7e002806287c701e4139875e82fb05ec0be8d5507c649cc17b8e7d1c9549ce6bd80b50e8a39f472583f3069a27546dc43e387c649cc17b9390a4e71d1c94e807b0e8613dc25e84c1082249cc27152d7853a4b4294ec3e30b7235540be817b016a1d143ba8e4505ee0fcc1a689d51b5d355605a87451aaa39f472582f725ea0fcc1b98dfb2523096471d4e7d8e8a0e9c709807904e60bc45cec299173a37ea6aac3e327220bdc05a92f50b72355403d84f7019a1aec1858e7ca4e702d435d80cd1b53039c36c4d55816a1d1472282f725ea0fcc719837304b237ca534c0e71cf90f8e2dc8745074e4e3403c827305e20a640fd83e30e8a01e41788299005a1d0c27b84c087c70f8c6f9475f853237cc0fd83e3849e375a1efd34d1c1d02d69c283df0192031c3a180b518464e3c9b742899a5a391205ac0b507c60f7c9a692a303860324063805b0e861d143af81e303c21f349ca8a6918460a246aa87a711661e1c6d480b69aab06040c180f3074e35d2144c0c701920f7c0f187cd07c64d3495181c300b649cc14480b694d34e543af81e3016a1d0c3a281a11aaa29a46118da99c864c22534c1a11aaa4e5406380c907be1d7c0f187cd03c202d41f1934d2546070c05d805b0e8602dc3c28787116222cc3b887a70f96208c5348c231b5203cc0c283a71c8a4d4c2588de38012018a6d4cd751aee370c2584d55a72a031c06483df0ebe078c3e6934d24e6378a3afc0b507c60f7c9a692a30386032406393951aaa1f340ef827b05ba369c6b7875f1b52060494887a69b530f7c9a68d55272a031c06487cd04f60b746d38da907f238146b5c1a125ad35569ca83df1b524a7405a83e3269a4a8c0e1805b0e8602dc3c388b30f4e208c6aa83f903be09ec6b58181002a03cc6b78c23260135ae1f183df269a4a8c0e1805b016e1e1c4598823016a36a43a192ff184635ac00a80f3260312c46bb4d6b8e86308c6d492ff07c60f7c9a692a30386016c05b8789114a1e743c388b310461e144588771016a35ac6b48daf096204ec2a793009ad71d0c61181a107c60f7c9a692a30386016c05b8789114a1e743c388b310461e144588771016a36a40d28d6b2702153c98084b11c6634c42ec82651bad4c06064805b080e0024236847700c54bfe0d083df269a369c70292d7834a349c2ec82651b8d35563c388b310461f2c3d392a303861d0c0f28d550306060400a8d5f074e394461184b11c89357e3c5889310ce369c70985dd0c0a383a6aac1c3017603043a181a11abe29a49528dad1846068c0d28e451aaa34bc344804d095e130c05152a58e861d14721c3a7174529a66df8e5114d20e9c14d818500260a126afd3271a9d1e3e3c780b69a970e9c3a28e268eeb35ec2dc8d768ec33a0c2dc88fc816b0f7c0e180c9018e1d0c6af81e303c202d43e687751a96308c9c79309074e4a947218760a54b36042778d769c87016c7214d4ba69a4e3c93947cda63a4d34703938f24e11dd605a8d5f03c20f8c1ef934d2546070c06480c700b61d0c05b878711661e9c3e58c23271e0a243ba817f002603cc14592a51b011dd66af80b505121e24452879d0f0a22c43da81e30baa070c3a1817d074e4bfc6d642898f0a22c43da83df269a4c0205acd5f03c20a249ca80b50ec3352c6df40b587be4d3493980b502f205ec0d08da907c6)))) (q (q (ReplayFast.packedGroup 6 0x4dca705c0b50e8613ec70581cf039a36ac94f8d749c1749ac70580170e8e1b64728464f8c9e1d6c43e4e5180de016c93582d5016e1e1c45987cb0f4e394493584fb0d760bc49d0526b802e13ec9a98e71a6f237a2728c3a71b95390e9358e378d9234e2705c2551bdd325672286891929372e0bc806f0e861d140c28b9f00260bec1424d6b8e861d149a78ba29a731d0c64d46a5a5f20b646f44289849e372a00bc0b5002e4d34173828909ca34e49c786a51aaa13bc6b546a5a7061a926b5ce511cb934e627284eb09ce4d4c47e46a99c1e4a9472343e189f639ca144c28907c20fe471b82711ce10f861448e4702f21d0c3a28e4305120f7c00b4289802e0b9c05a8e0b1a72005c173934d016a1d0c3a2828907e60d341b986a926a609ec527806f00b6384c1f082dd25591f36302898c8d530a246b58017016a0b9c3a283f306e60d341ec8d39269a05e43a186a91aaa4c0435d9203060e265413f88ec851334e400b80b505124d4c3e693631c951f369a686a582f202d49b187430e8a384c7418c23074e1a94730428980de016c69c801705ce1f3405b934d02f21d0c9ba933b05114dd669c9353002d4cee3c5889310ce005c9a681790e861d145d185dd074e18146d3529d898e258273bc5d5113934e600b82e7269a01bc05a805b0e8a4a741ec83f3275a0d341b984fb04f61aa473b82dd016e1e24452879d09f20f8602d83e08d5301bc02d86a905ba02dc3c28789116222943da879d26764dd2354c05b1a7235bc35487b8a6fb20940f74d6b802e02d4173874507e60dcc1a683f9269a369c7028d6f01e635ac4ea53759a5a35a2980c7430e8a2e8a94ed29d09f236aa94ec017269a13ec0bc8743253a0a267038d5518460a2294ec017269a13ec3ac806f00b602dc3c5889310ce05e43a18745253a390c73bc4f91c25382e0e793ac9b57073c0e88e4a913b181430a889c973b05e4952489d8e86323200bc0b50dfe1bcc3a2801705d20fcc1fc837f173a36ac95a889c9b5713949d98182973b2e746fa8017173a0fe412c8e36973b36ac00b80b502f21d0c9d98615173a382c6d24b9d9a9e0ba405a83d902f21d0c5ce8d550d76267c9014dab9b564e8c00b4dab816a36ac9b18d4e9b57005c27d827b0de61bfc3a282e9016a0fe41f9837f02f21d0c6d58da5256a39da6d5c0b526c62e766d59301173936ae1fc8daaa60301bc02d82e126f936ae12c8daaa47b36943a18e778c2a382e6fd8d538c0a32326a7c1d1260134e66d38d2d8c0a07ba44ec7431846354c736477d860e0a5200bc01726ea37d21f1c8b31045005e00b80b50e860f8c527475f80f20b9406645e180f612f21f1c4f9002f060c00b937f1bdd060e3a184e909ce4dda00bc1cf030605e4037805b1a5a2d6405b878b1126219c9db8743184601bc0e7805b016e05e43a283e3090e005c721878b1126219c3c388b31046073c0bc806f1a9d005e23b806f039e016c05b878b1126219c3c488a50f821e1c45987a702f2101c00a801708de11b40c2864b0a9e0e9c11d84a1069e093c2f0889d1cee057c6bd43e38f0e22cc3d3878511621dc40e7817900de016c9da83e3074e1d7c0c243e38e86308c3c5889310ce1e1c4598823039e05e403780b50efa17745ef85ff1a720b941f18de10956141464d4d39a5be38442558493098a382a696c179016a1d0c3a282eb0d76308c3608de11a5a34e47218de49a73073c0bc806f016a016c3a1874505be02dc3c388b31046370c2448e651c2a12ac26383a71a7224dc72dc0e70199370e02d80b70f0a22c4419825d1d024dc46de4d2d839e01bc02d80091a5a37fc2448de51b860b6c05b4de18e8a01e414a8309861203326e1c05b247934b60e7806f00b60b7c05b878704ba093c4598e651bc21e9c3e58dc32715060e0bc806f00b61d0c06280cb09ca060c72581d1184613ec7228b591aaa02dc3c28787116222cc3bd88231cb600249dc8d2d1c0d4ee63a2817d052a34bc14d84c7011d396e25884ab1c0e131c0be8d2e830713940bc806f00b61d0c3a281cf09f62d6405b87870f1622cc449882310ce308c72d81831c86353e3a187470efa177428084ab181e4b7c0be84de8efb398470984ab02fa131c69a418380b605e427d84e500de073c5ac80b7030602d43c388b30f4e1e2c44988670e864ee472d848708ee1e344348895080e1df42a784710c961ab4283861519191df60e784e5094217846bd8e770ac2353a0c1c78711661f2c3d381cf00de23f43be8dc303054ee60e784e5276f4a746fd4e5b8e86308c3c5889310ce1e1c4598823039e13940bc93b50306396c94ec6030bb9396e27280cb018a05e4037929c83071e1c45988230f4e073c27280bf018a05e403788fd0efa12ac1d384c3098a131c0c18e5b1a76068402880a2a53b4a7473084b11c254ed63c288b10ee2378a6a7c6ff0de6353c0a9815f06f5353e0e780cb018a01bc3a2802901da03d414c818503020e9c6a753b38e8617dc2fd86ff0de61d1417483f30c320fe42ae837ea76302dc954813aa5f71d1c17b92faa6e71d1c9b953afa75617ea9d6c1750e8a07149638dad06e60fca9d5c59b0c31165e2cb8618a7531d0c9d3c07b09814e9612a8df4a7470fe471b82591be94e8612a8de4a73f0d5c3448b2aa73b0b9c066539b9a6605f470753999c2e05f469d539788fa) (q (ReplayFast.packedGroup 6 0x7546dc44bd9ad2072c6bd43e1973a003213ed2c9270a05e425e80b50e8a0bcc1f98365269a1a943a2827d016a05e41f980611a8109f63a280b5002e365c1f08d8b05a20a0413e8d8d09f61aec901830711cd1a960bc84bd016a1d1417983f306ca1d2435284050e861d1403b80b5033e03b40149277034205e417983f306e60d349a6805b11fa378c05f84e500e24a1c05b8d7f1ad11a960bc84bd016a1d1417983f306e64d3400b8d932546359c05a81790e8a0fcc1a6801700b61d0c6c28d9509ce02dc3c28789116222943da879d03de04fc2fe8605112112f60bc86ff0de612f43528d2b0fbe27a69b683f906fd1a9606c80171b0912f60bc80b50e861bfc3798745097a0b3c1f9834d13d201dc6959277033e0dfc0d0802901da0fe414c86a51bc527a600b8d8905a60b646c68d231b1512f60bc80b50e861d147018077033e00a495789e91bd205e400b8d971c1609ec25e825525a9382e4f484e502f237a497d49e9802e365c6f481791c06382c17782f7097a09ec948868913d1382e3a1874500ee02d40cf80ed005249dc0d08d2b02f2016c1f98299069a378c03880b70f0a1e2445888a50f6a1e740f381391ad1380e6f480171b1a09546c44de982f2005c05a86ff0de61d1417483f307f20dfc09b8d2b262e09646c44dc380b602dc6bfc05b0f1222943ce929a9ad71b242854b9d89ee4dca598c4ef24c9208e6e18d80897b387c70186891c5d05e640580171b2e1d0c5ce81791aaa12f43448c231c8912f60bc882305ca381a0bccb9d016a1d0c3a3817916624d3417388fd07c201ec25e84c125fe4e72598c74318462e745ac8179002e365c05a805b0e861bfc37987451ad601dc695819f11fa0e0c07682e5166217ec2a78d7f1bd21a246f98d7703ee0d5c09e879f11261f0c11d864d1cc937a66958e0d1ade074c6f44d7f9c0209747434b3185ca1d0c3a28077016a067c0768d2b002e365c02d85071afe37a496f8df31aee07dc1ab8b31027209fc3cf8a6f11260c043e18b770d4608ea6f4c7430e8a01dc05a819f01da34ac00b8d9700b601cc27786891bca35bc1ab81390f3e224c3c580b701b2369a6bfc0170a0e1d0c3a28077016a067c0768d2b00b6385c7418de900e24e0c3cf88930f1635fc05b4d718d12383a6b5c0171b12348c1f048fd8e921d0c3a28d6a87c3005c9b34179802e365c3a18d7111fa4d341f08e0f0d1205e26f1cd6f13aa369a47ec0171ae2378c28380cb018a2e7405a87430e8a2d646ca8d2b033e00a4076829918464e1447e4de38196031400b8d97016a1d0c3a2936f09ea365472e819f0d1200a414c8e0e9ae3032c0628b9d002e02d43a1874509f2141c6b8934d24e2378c0cf802901ee090c611864b269a49c400b850701ba13946cb805b08c6382c03880b70f0a1e3445888690ee2225470c86891cca1b0c3564e1981ba016c6b28e87006a12240314e0b8e8e1b4470b8e150d8612246004d71802e13e42838b9d16b2037406580c5016a1d0c3a28de31a56067c01480ed0532308c47ec4e5002e365c02d88fd00e202dc3c488a50f3a37a43448df31ae235da6f4c05b1b0235c470048fd89ca032c062805b11fa37946b7807306ae02dc95492da9bc7037427280cb018a005c6cb805b0e861d146cf8c2325fa364c9a3817d052a01cc6c38d1b053602dc01b84c7257a023a6e1c6891add35c61ab8138973b0bac00b80b50e921d0c3a284fb1ae22e7400b8dcb05d613ec6e186ba9b971d0c3a3807700ea01ec68d84df253a364a6e1c0b5240536f616f8de4973b0bac00b80b50e921d0c3a28b9d1b2201dc93b819f01ee13ec64a4b9d85d6005c05a87490e861d1427d8b9d1ae336546b5c07724ee067c07b8c95992a03325cec4fb26a61d0c9c284fb18460bac35d86c1173a0b6c0388017016a016c9b18507030602dc3c288b1106635ac6f98e650912370a6b5c6c1270a005c6cb84a52396142c2448e810c0a36f25cec017016a1d243a18745173a4d346c5807724ee067c07b84fb273a325607381c09047005c05a87430e8a3644703807710452e765ce82eb002e02d427d86bb0d82378496f8e0f1bca385403984e705be12249b185071b852e7606880dd273523f600b80b50e861d146c98e0d10474ac40cf450783a6075c6bd8d2b1b31005e9c2801687bf16bc30842898e864dda0bccc231cb9005e00b850707be05e4006828882f305e400b88fd1ca237d21efc1791c8e2e740bc83df104523f612a85069047141c0bc93a48a0f05e400b8e2282f305e427584e703064c9c47e4273874e0d5c5924179802e382c0bc800d04e60a2613582551c3237b2139c0171c1605e40068e7082f3005c3a38e0b0daa05e41398e371c160a249a6875900de016c0bc80170e8e1b541398823039e02dc3c388b30f961e9c0ba850690471d0c6aa8e070d92308c64a45079c2e4da46e5428984e605e470580170e8e1b547214273802e1d1c70586d502f201bc02d87431c3638bc6b581cf18460b8c03c82731c3e02dc6f48789114a1e7414488231c5249ac2834823816a1d0c2fd856b0a9e35c2283c1cf00de016c17180b70f1a21a444a878b1126219c3c388b310461e14458877102f2177435685070a0a378c2554289802e01e41398de904f2032c144526b99321a8c64d4e0b802e382c27d92fa9c17005c7058e5189f6) (ReplayFast.packedGroup 6 0x4d1c379817f00de070c06486eb0df61d1c13984df0da2197c321846f092e1ce42508749037a202499492e089431d1c3688e731a763a1c2638c1c850b00c428386ff0de6060c1c1817f16b20a12144c05f25110a1614287450f3e12841d38e270df61bcc32f87470da21d147008d811d0e0d5c5948289165a136c33584951641141e03f8183806207843a485070c2a005c3a185f51a16341c6a98ce882ff01bc01881c30192031c06086bf0d76192c360817f1be6399402f82df030635dc07983570d4a07dc94a823a8d4b1d143be8e0c830739740e180c903c236bc2608e61030602dc3c288b110664dc423b847b090a394c72f840f0ac211b20bfc0310192031c35d80c10e8a1df437f86f30f9a0e0c018806f038602ec06080170e8e02d4473879f09420e9c3c68d6d19e237d46d2805d01e6011427380e1016e1e1c45987a702fe068435280a28f1b031c06486bf0176005c3a1878d06ae0d3c6728d73008a01a43e2c1670ed711943b5478d83ee017c06380c90d7e192c0e187430e8e1d141448b2b164a08ec26d84a70f8a0144434878d016e09f424a91c4894302ec00b874319e6383c6d38de51ade011427380e10942153c2f8806911fb16bc30c479f8e921d1c3a284df037a23f41d38289123e0d5c6fa8da50f3e349248fc7451ad235e43cf8d1691fb383c6d38de51a4e35bc26381a506ae27f2473c07f0f9b00c406480c70d7603043a2877d0062078447e83a711ce37ec0f087cc91fb18543a18e0f1b4e4e346a98e1291cf16e4980479f834a131c50347618c0a2e6a144c7430e8a2cac59284a516450a1600b8cf3074e23f203fc1e50063005c3a38745006201e40be82e50532007c144807f1b26339c6c48d9f1a3603a4066891f1b2a137c6ce84c70c9a309a03fc2890e8e01fc6aa93632722391c3688e4f0d8634e203fc06f05121d14018807905ca0a6400f8295053605f49a382790dfe1bcc3a381cf26c6239c074879f019a0e0c48f86d100fe39946f98e671cba1b0c3268cd280ff1d1c36884df050a1d843b2807f06ae34e46fa86c31bfd1d963b28b730d462dda3b0ce0106ae1d8248fc0e908c601a23b0c7431ce64e643b084c71671239e00b82731a051e7e01880790e8a0b9414c8029003e1bfc37980e902b603341bd815308c201a2139c0171a2213bc678805f04e51d963a18b5516d6129459d46a98ea6326a283c15b07fd0a2601884fb05ca378435d42858e8e137c3a187751af2345c2638c0e84e7005c6788d0719da338416f803d098e035c0bcd35f011d00c601881791b22074c28392b51acd05e60e781cd1b564ad46ba4031a5461d0c0bc82730fbe0a240188e451aaa1a241428a4f09534e44473428589f21aa2018c6ff0de60e0c3a283a7006237cc9ca8d7680631bfc3798383016a0e9c47e80e9006224ac1ab8d4b1b0101fe2dc877506ae37ea018c3a70e861d1448f8921164a2cac25385b910461a2425480f31c023a0c27c81f70bf6153c25081410f3e1e7444988a50eca1f3c3d48019050a05fc018807f053606840508d3a9257352c70048fd802e1d146788ce5273e3442144c2730fbe1bfc37981790706381c6f28d6f06ae4d8c14446a589b6125403442898e864e345ae42738dfe1bcc0bc8383002e1d1c1758273093a36446c98ce71b12359c6ca80e906ae13ec06680750512372a139c1790d4a13ec9b182eb0dfe1bcc1c187430e8e09cc07480cd00ea137c47e8e452722391c94e8d2e91fb1d0c3a283a7124224dc4a089310eea12941ab8df284e71bfc3798383002e1d0c3a28cf119ca33f42fa82728d4b0bac37f86f30706005c3a1874719e6381c7068de51ade03a41ab84fb019a01d449589270513137c252892282f305e435287df256a0a2472293911aaa1a24473ce4b1b5a1d0c30a8e47112318146444289a56a1f7c1d388911a9638cc1444891a56a1d8495247dfa6921272354c6a91c8a4c7473046a98c2a1aa47258d4b1d051aa63a185b90d524a946d68d550c0a1a2464446a585d6005c3a386a5093a364c6738d951b0a03a427d80cd256a01d46e586151b32137c252860512c51a960bc84fb256a1a946fd87cd9d02005c685825b02b638ea352d2b50c2a0bac00b87450d4a17d49c885b901d20e9c72e8daf1cfa0332352d2b50c2a0bac00b874326020e9c67e8e471b5a03a4302898d0199130672e80e11b5d12f672380e11b590f862dc92a484fb005c67480e11a0d067e3618b6c82f338340bc8e1709de379402f8d8b016a4a8c6d3819f256a385c2778e130b72357a0cfc0b701c2383a0bcce0f05d6005c67980e91b1638343a18da709f62a9406686151c2616e43e640b5816a0b6c16c8dee816b36f470340178e8a02d40bc827d033e0bcc1f9834d06e6005c1f092c7097a13d447e43e1802e067c1f08178802f05e40cf80b50e8a0bcc1f983650e9210142608179033e02d43a282f307e60dcc1a6934d11fa005c25e84fd04f513060bc819f016a1d1417983f306e64b1c13e419f82f202d43a187450d4a01ec701819f0056130406584f507e60d3425e46a582f202d43a187451c0601dc0cf8029255e380c69581790d4a005c13d479591261e5200bc27d002e365c973868925d91a960bc80b51bd21d1417b83f3069a12f427e92fa897b1d0c3a28077016a067c0769277034234ac13e84bd13aa))) (q (ReplayFast.packedGroup 6 0xdfc3a384a91b0a366468d84df1b2a185430284c70d4a286a254c749006206f425e82e90de61bfc1f0837f0e861304254876b1b7112a63a481bd0e8612a43b5c5b9119a1a960aa92e0895303147098183095234d2260c031097a03a437986ff07c20dfc0ef82e9019a13043528da68eb3203441344c1806212f437986ff07c20dfc0ef84c10eb1067e0cf8d388eb300c437986ff07c20dfc0ef82e9097a03a40668749037a141c352c68909f64a62283c7430e8e349c0d28e0f09be131c50c44c185d203a46a780730b7237ec7098d3500be0b640d280d3250d12f61f0801719f633c425e9347049a33b225ec03105d21bcc37f83e106fe077c1a684bd26c6005c2fa80171a1633a43a18d070c2a224225ec01719e6339c67481c50e92066c3448075018a34440de8ce109531aec0d28307118222ea1f0c3f900610a163bd88b10f49066e00b8cf119e60b6434482851a2104e63a384de80631d240188400816b03bc09c40318e920ffc01880b5072e1f1c014924103ba1bcc69586fd02ea08bc25e81670ade070c3a280770e86067430a819b1b5e35dc72f8e610c02154463a419b83424d3469584a90eb2208c02e83e1166201cc0cd9284897b02d49a680171a0633cc25486891a210f866d386891b7d060e0c18e1283372af40708d70816f1d1496040b58062066c722801719fa01dc3a487430e8a0f840398dad02ea4c640e38def1a561e1c37f86f3070608bc05a8e070d1235541758e47097a139c05b87850f1222c445287b50f3a1f042608e3106a61a92260c1c7002e33f40b38e49094f182c0f7419b806234ac37f86f30706141c03b87490e861d140cd83e182fa0b94260419b806234ac37f86f30706129c5ac874907fe141c0ba822f0336058469583e08ec3136c05243e187c237cc6eb82511cc90f8641181d307c21a246b28abd01de1d821f0cde51b8e094470a419b873a141c0b080e90e8e066c06383e105721b4418643e1838605d41178d2b00ee1d243a1874507c207040ce80ed0ec237cc6d78d771ab634c41ab81a914051d863c3807310462cc405b8789114a1e7409c83571bca1a2470044a785d600c469586ff0de60e0c28380770e921d0c3a284a702fa130614c8029033a4ca40e044a7806234ac37f86f307061d2405a876b07fe141c0b381611a561e1c2538df325da36bc2608d771cba356c72f835701de182c9be8138894f141c07480770e8e129c02280690ec2029424a84da8ec30bac183930f0d6d129e283816101d20bac3b080711a5605d411780770e921d0c3a387450596137c0e0830d033a1b0400e80ed00d211dc253827f260212945c544a78e86129c555476b806234ac37f86f307061d241ff876b0a0d129e3c384a7094a1df23c3c05d00be35b23bec3e10e9207049a8877d016e1e143c488b1114a20cc3ce850b02720d5c6fa477d8e9207049a88d791a2e35a469e80e1007605e23b5c049238a0bac37586fb0e8e0e740cd80c90d7612541838641044d1d866958e0d1bca369c9738d6f1c1e01cc02f835709ce038405b8789114a1e743e086a58272017c0768013248208ec06492448a0f05d41178d2b00ee005c3a18cf11a0633a4672805f05be01cc0e48357050a3444277868919e64c149a3817d053633b467080d3007a05e42528b5c850b01cc02f80170e8a0bac683827d09ce02dc3c488a50f820a1411d81f303ee0a64679428585d6192c27d86be80630a14018934d09521f7a142c749050a1002250c143020d0a2e0fc8228850b128401886a5002e33f4142828a89430a2c25080171a0600c43528284894300c414586a509420a163a386d101d20b9c9a687490e861d1c18683ff050a0b2c0228069072e059c3b5824689434d3400b8d111a9633ca1f0c3e11b66035c68f43e181c2034c699428b8516391472585b91c9636b444e8e46851700c49a6828b1cc24c74706428b80621a946d5934d25461d241ff82850a0e0f846dc80e109ce1854938874509420f847418e13074e1a240fa893f25c60a2a1f0c6150e8616e41f08d531b4d1a9625480308a0f39b41f08e0e895313ec9a944a18e861d146e38ddd1b460e9c2dc8760850b0e5c991427385e21afa0f2c04900d1067e3518c9283071a24741417f80f21d243a3874525160a5203fc78b016d00c640587450062030406381c300fe36446c98d8900e6017c16f817f0fbe367c9a3817d052a13bc6c38d1b053600f40c1817901a636120c1c4c71b2905fe6c48d9d02fe4d1c1288d8682ff364c6ca84e7018e032435f864b1b3a01cc6c481c302fe03846c2417f9b1607dc16f805f002e339c05b825b0f12363c45287c102b608ec1ab8d6680ff05fc6f7807f1c0e4d1c6e982511c9d01fe018817f1bde391403f8d550d12060c37981e50f324c245ac931100be005c67e806f0386032405d80c10df61d1c25e80b70f0e22cc3e582870536067c02280a509b6197c207849508dd067e7238e450e921d1c69784df037a131c0d28a1c83070784254407f82fe00c406380c90d7e393c6f7801719fa1d0c03f825b04a238c46e980490f8a471203fc07f02fe391c018813703c2350c6d693911ced05fe01880c701821bfc37d86f302fe09cc6f98e6703060e0c6bb8357050a197c732864d0d4a067c72e42858e8a22d2139c7450062031c0608285053200b414a829b02fa) (q (ReplayFast.packedGroup 6 0xfa40664acf807a0a8455ed29301152a960f1893e949f164428f87f2943b1a543a84a1b81ea054a50cc05708a127fe325846e93fb07a404689f5a58a1eda4f4c41508a927561a987de915713f4455493f85ee473a087c08b021e24de3c9877e926313e4236492b86260ea2490c4cb0119247e30581e891cf04ec931823a9183103c22848bb805a114a45bc7090ea12096412813a916b201c93948b38a6e0442458d1ef044922ae17b86bc914b153c3258474914713ec207846e91431d743f042c789f60332161c2c70e9e0b0a44fc8330a11213621f869923fa19022a9c553109a202244ed34500c5226e2078454882b105420987069133013c16084d901490afe16082be8fdb0cbc1ad83818fda1f821bcc3790df20e020bcc06d02f1225e09391c2912b01c499c489381ba4e5a448c4e926e112c603984b091171d148f640b5838e02d2442c1c7270117d600b85f49103014c978487f8e864752031c05b00c5023e036808e850f01c4143418180de06020c2c06f0309022e036808a895b01cc256423b80be08ea0a0c05d028104ee02e813a827b017409e413f80ba04fa255c073095512be03984ae811b01b4046419f8e12067a439c8ab113d21b6455887e909722ac425481b9156206a3f8c8ab0fe1214e45588729043229442947f7914a1fda3c9c8a50f25201e4588806901f22c44104805901e20123f5c80f0fd51f6e40787da8f67203c3d9486190da2182426c86d1099211e4368846905f21b4417481f90da207a3d8c86d0f6121ee44c888a90eb2264440482d913220b240ec899103921ae44c88748ebb22dc3ae4869916e2212433c8b710f52036406889690af20344354855901a215a41ec80d107920664068818904f21a444a48239126219a409c89310a91fe644987f88f77224c3dd401991660062405c8b310251b9e45186e690132284373475d91361b9a00cc75d00311f7e079805d24a11f5e1e3921e8f9b01e490047cb80f247ea39fc7090e7d12e603d84b8815301d405440a580ea0292321c70b0c850d1e387834686931c3c1a444bb80f612ea14cc07905310a4603c8290852701e4149429580f20a5214bc079052d0ef63a283bc8a8f1c342a345cd8e8617322e7c7430b9d17463a185d08b971d0c2e540a380ea028a050c0750141029e03a80a68c831c2c32046498e161922322c70b0c89191e38586468a9b1c342a645498e1a15222a2c70d0a89152e386854a868b1c3c1a2434b8e1e0d2a1a1c70f06851cee384873a8e7b1c2439e43c38e8a0f0a1dfc745077d0eee3a283ba8f8b01dc8d5419980ee06620cbc077032d067603b819c8ba71d0c2e94139893604e205bc079016d1d8e00b87628f831c7c90547a78e1e47723d2c41723ad1e7e02491c48f3b005c6884799802e342a3c6c0171a111e2e00b8d068f13005c6814787802e34023c2c01719f51df600b8cf68eeb005c679476b802e33c23b2c01719d91d8600b8ce88e73005c67246eb802e338a357c01719c11a9600b8ce68b3b005c67e4507802e343a15fc2bf0ea1130615484bd8fce12a644c87d6893b0f3c162445b8d321d421f0c15b0805067e2ce87210e71066e0cd81a503463cb20cdcf69034e3f6a0c1c69d09b505f612982591dcd04e601886ff0de604e469589e882731d240c1817d037a04e4352849c827300c41f082e90e8a0fcc064818324b60c1c35d84c104f61d0c0cf803105d21d141f083f30192060c92d83070d7609ec0be934703c6077c1fc813909821d942548d891ace0d4c6c7418387c2060c0cd845b00620fe4174874507e6077c3a18b57097a01140f18a6700d21abc2608c91047248f46fa44c18df61bcc32f44bd802e339467d835319e1116e0c1849d00620ba43a283e107e6077c0f183f9002e1d2437586f30bea1dd42dc8dfb1c760d4c595817b13fe06ec0918163159e1cf41c68b708337060c24e803105d20f841fc87490e8606f464c80310e8a0fcc0f181df0eea16e46fd8e3b09820d4c4ff418380620ba43a283e107e6078c0ef81c301820fe4533819b08b601140c184bd0fbe1abc034418380620f841fc82e90e8a0fcc06081c303be066c22d804503c6299c3a487430de61bf403485070376058c2b786af04f6208c0c186891bca381470883530aa22d22357c04500620ba43a283f30192030453387470d76125418387608a0f0fe4174874507e603040e181df0336032453385d925760c1c35d827b0d123794702824d1b8d12f62dc8dfb1c76096c740445b80620fe422d8d891b1e096c6ce445b87c21d2401881bd08b60ba43a283f30192141c34492990d760c1c25e45078a0e369a260cdb9034a34d225ec743260209fc555445b80620ba43a283f303c6077c1fc8747094a1dd42dc8db91bf638ec69a8353034a137c4fe419b802e339467d8cf106a6066a1f0c7490dd61bfc37983e106fe12f422d934702fa06f40aa813925c205740a5873d2506294c37f87490dd60d0c26084a5095227d450f838d1b1d13063a18a38895316e46fd8e3b049a377222dc4bd0de61bfc1f0837f08b612a426046a58e8632648e3817b14a513063a481bd02aa1aba22dc0e90de61bfc1bf874908b649f495d445b8062077c17480e900ea033402286ff0df60ae4034820b0286116c01744a980621bcc37f83e106fe077c95a8749037a12f437986ff07c2) (ReplayFast.packedGroup 6 0x187431a51759ed2472c46f8fd592ee3d8613f89d892ef01e44bb8f61034a069c7ea4f6192ee01d403c8f2303463d8269fc07500f23dc40d29098932b01ec00d8079004a01dc3a886ef0e1e45d467d85d123ba34fc48791d71329477600d802519f61c3c03c88bd11aa475e107827f1b8934fe03a807702f6346469f81a91b05475606180c100f60fcc01851cba0aa3d9406280c10c3218542c785faa38702241088f469223244446a50c38eaa26ca75cc079041e3db486a83a721863ae412a90e0a1ab43548148357217941a633c8634a0b312942dd4f6580f601dc7b250558046006c1ce81349fb314ec7e2c3311f831fac4244fbb9e960a8c83c4f6d80ea01e403b8f4720ce0a7c8344f658a421742739c01b004a4baa1aec35d004603040a98e730b422792739c0c10046054c1ae8e729cef1a5c1644e7393ca0e8c7a849ad90d618ca4d3c2111b9525de03a807900ee3d2c82a81a91f8124a63a989e0924b030c05c830c922305ec4ca48cf873a0ffa3f8c755134d0d7601180c106ba054c2cd8f692356252c060835d02b2057c3f880c307e6233a482c7550ea626b2467c17b119e0ffc1e688c787160e3448247f1804603041ae81530b36423c8e1435d86ba03040118153211e267a1eec07507ba39cc7ec81a71ec90f7603a807707b90d7630c835c87bb39dc82c435d8182008c0a98f6d1aee3da44a5835d117e24940bd87f086bb030401181531aee04dc03a807706ba056c1ce91ab02f61fc43aa89771222160c0858f1b1d2e24a47dd803301a2018c1ee937a8fe301d403b91cb1f950d761ae83d907fe0f343f891d5118e0e2c7e251d582f60e2c467c07500ee415c7a781a91f851fc603b88cf12ee24440bd810b07123f0a1aec717062a1d54467817b07561ffc3f8838b06b9473e3cf84049aeb1c3c6ba51cba0c206a47ac4f6d8182030c1f98f6ca38f211c29d4f6d804603040a9908f1eda267a8e1c75513193db699280230182055c7b4894b02a6006c7b688bf02f60f3c1e68135120a147c2a2838d11c601d400d8079004a01dc7a7907b01120a848e189229edb252c7b488df02f6055c4a5807707163db43989092a38741ac223822ca3571d5446751758046006c387870d0269423e03d80771fb7149c2e84fc58b023db2494c717062a0e24198838106b92496492858112513db603c8077211e452c1d391749ed30f4403a807703793d46390873c9d0706a40d18f569d031d4c4a24e7d879a0ffa73bcfc503523d42739c1a3034a3ca2738c1a71ed939b639085a10e79399e1768201048539969c9925f13d5397e1738a8a9cbb01440524e53840e08243834e5180e20b4498d4e4f81e6384a6d5cdab274d392e03984ed100d39261378e332255391e07382af0149391627d84729c870b941568e3b83f60a42719ce331dd6096488d4e379f4200ec8024e3384da094c1358ed49c631d4c6694e2f8ea63002714c5271ac9389e30e863886c3131c2628f2a86b30d6436f83609c4700cc263808c9c3f196c1244e1b81ba38662738e12916701044594e1780f20bbc0664e1581de03cc78d4e1380ba4ec2708c057005d383e3138e0b8e4e1c1a703c0cb017e090c00f80689c0b076407e81529c07156c700c4f908e5368e2798da29bf7071c956813e9beb0c5c1ea83449be70b9c1864def8e460e5439e4de9857a379607380a49bc70f9418f83ba9bc3027c0e04b0b96161a0c33c8b0c96172c6c33e8b0a9bbb0ba41f94dd787420d126e9c5b10e81372e30d86349b8f14542b9853a9b7f219c4374dbd8c364b0a6dcc123068936ce0958daf873a0d126d6c7230e7536ae29385cc9b4f03dc0cb47f38a421fca6d2c5210a89368e20b846e9b3f083c1544d9d90a622226ccc6930db1116631282190c85113e227802108b1365e02884d5082211426cac7eb065d364e38186469b23178c3084d8d8a42151a6c5c31923d1362642088710c661b8429c4d878a42152a6c2c39d06953606394837c9aff110428f85489af721ec3484d798e02190c3208057082611426bbc51f0a8d35d61e687509ae70f341a24d7190d21f4a6b7c4470c8d35b690c93149ad31ca40a5837c9acf1ca40a585950add35960c885cc9abf11048fb4d5b8c4a00ba6aac85d108614ea6a9c42d101620d26a7c12f0a95352e3128623005d350e29085ca86130c041844d4187921d4269ec131069134ee09285469a7312a44004d35821606ba699c7db055134c618384009a5f05940dd4d27860e1b52692c3130759348e0fd82929a3f01cc0388d1b8c3a1a4268bc5170b81344617783b7260d343e03984ef100d342e00e82249a13103c9aa4d0780a2028a681c5e1274e10442714cfd807601740698cfd016a340693d877a99fb06a40454cfb8e1e1c2c1154cf7808a028a679c5ed0a4e172a678c1d901fa065a676c5c50f8933a605f80bd0d7527d604589f503d1339e0818319032d339629385e30b95338e11383d519c3089c114831b068924c6207856b1261324606b803f0996023a644c19724ea04142e54c27805603e407d8475183b195432c8706973b18ac3834b9b8e9e1b425b6c41b08321c1a5b5c3d506852d6620a845096af0c5c1a14b5587a20ffa5a4c4e9100d2cee0ef80cc96730fec3a84b31806611f4265806316574cf40464b29907a143a592c56b0bf12c8e93d92789643))))) (q (q (q (ReplayFast.packedGroup 6 0x6a40d18f58a58f130c22852c39b1a1142960c3cb03754aee0d492baa57b01c40fb8018a577034c04652b58e520e0a958c03b034e04423d4c7930f510a16020828493fb06a44fe49378076034c49b52af8c824ab6380854aa5530b4c16c8ed8a54b0a8c04752a38bb6215c3d143db87b6143294fc3cb03314a7642487eb066d4a6e10a9299866e4a563f8863aa5231a5c3a8528b838e07ba944d2d70ee94a1e09c87889d273c242648e92a50b18843214eeb9dd63b52900c70f24013a6691683369d2f172c0cc4937835224da746c69d013e138a727c1cd1c9d3a2e7458e991d12069474b4e8b9d163a340d38ea89d1706a40d18e8aa507085431d4937811a24dc088527d8d2a12ea93cc6930c8149de01c8063085a202c3b952738a2a48aa938c3cf24d70c1c20252658e46498e1cc873aa4bf1a6c3a848a191420cba928cd951b954916405842aa47b1c8c39e4eeb84963baa6f0c3d71bc1487e1e38750a4030f543a851fb878a10028fbcfc1262947b612a824f21bd364e34d821f1b260d0a8e3c01f0481470e1e483bc850b035c0e881a70b72248414290d0a35713ec237517584020ac43e550e1817e02f435f50d5882212e2868c0f1034e0602862c5c5247d42f691b8240a1230f2c3a8508f8b720612842c0b90822015401750818b8e309283ec2d9047541e6080856702a541d625a8cf2a0e30394034506790f6217a6f1c3c51bc5415624d868a8c5f1f843f5875d115e18bc39b503d8e8a0f143a8502b8a3e40a63948706a03b148c229501b884e3f5630e86329f871b7436f8fd89f770e4c6fa4f9f884e36227c4c74f1eeb06f40dd804d01493db6310864093c320bc43b49dd863a047c1a449cb8d46187c34549c587ae1a7404f82c892ab10d4222802e925b01440544905925a272c11c80c3120a2554012824101820fcc03c8077222241dc1d3912e92b7443c8918689225925564f088c70946020c4aa89c50ce219cc4ee896712b5255634189e101061a1433689c712ce25524f0c8c709463db438f89e10d0627927b6c0c3004a090446384a30106031439d8f7513ba19f47b689ba9eeb1d4c041873b0186009412088c70946031433c89bd1edb188435d865e9ec3187431a8d959b2a21e24cfc1090665259e2d98740928b01d403c869b043e0b2a49cc5ab0e79241646384a3128a1d4c4a389050eae24e2488c6892239231e463894a920b16c40418740918f24b448888c712063da446f808312ce030c060890502f60fcc7b0807900ee41ec838834f20f92416041899f00f601dc48248c7918e27927a6c3cd06852446463891113c93cfe1088f3e9223020c73689109e7f43a4815835321892626108863a922324444c44f3b9e9a3cfc2628f3a9e9b131c264903c922324441e88083018603041f983fe9e831c7c39d49118a9e24b4041835d018a030c060802500ee24442f98f4d0e3e09247a08f6d133e05ec46f4f6da12240741a990749e9b020c39d4f419366175c4cf4f399f3e3d041a98f8892cf030c01282409223020c2a7873b018a030403d80770dee17e42e9490985f20aaa482c5d10dee23562d8873c918f24b41ae91d50106240c4b38f6911be3d943868f6911aa3da4463875091ab1d4c7b288d5133205ec482827f139d2416482807900ee41ec39a85a52109235634a8910918f0f3446a875300ea01dc4e7892712de02247a688c71e9d23563a9807900ee09fc7b68909071241ec0bd88d5124e2662484c917124e24224b3c9031ed2237c04180c30182008c00d83f307fe0f3409a8fd49223259c79c891104fe3db24b3c07900ee23541c5896704fe41ea79cc0c300ea009403b808904823ce27b6c07500f202241c58f8c9e733d3c79c83531e913d360bd899e9d7310a47cc4e77885220264048e73908e14e269fc6930ea126de2cf856e92473f5c7e181a51e4d209641281ee81070e8c4f28083124526568e387e89247248c48149278d2a4772491c7530946278245fc5a30a8922e631a87f190d61f9a251c3cf00ea01e41838e76893f0c4419840838106252a1fac089094a3de21eec58f1aed08ce7e881a51e3d020e1ae83a313ca3da414d91d5004a45d44918083110225dc8d5408381062412043c7531331020e4db83dd07ea248c0618025048201ec03a806b00f2265434a86930fe2249c8688d3f21ae3dc485e909920520b4c45f88b9118a127c2518083010e071c0798233097d26de1ee83f51246030c0128241053602e403c83f9061a2654349892721aa34fc45f4927873a47b2491c27f0fe12356462817b12c122f606280c100f601dc84785f90b9d0fd61ee829b0036009445e827f11aa0fd49758f6c91ab0a6c06180b900ea006c0128077061a265434a869312ce235411491c3136d22f61ee80c3004a090414d80b900f601d403c80771e96406c83890811ce6419c151907907f20c344ca907d0d2a420c1ab84c712450f7603a807900ee0fec75c83dd1f760fd603a807705420a747a643dd879a0fd41fd88bd02f6249c1ee89769d730f341fa83fb117a0a6c00d8025044a3db40bd8d3f124e0f761d383dc917b0a6c00d8025044a030c120807500f222fc45e820f1eda43541d38f75053e4382493c29b003600941e6822507f60fd4061824120aa05847b289271d72243a8f6c20f0422244a8eec07b00ea137a8ebc2112397) (q (ReplayFast.packedGroup 6 0x74484749a58e1a40aa490c0d71241268e34a86d8932f035c598489585b62252448c0e1112112c627784b09327080c984497d89ce2b3a4bdc1dd25ad25d61ea8db892b300ec95d4957874624e24a2c0e91be5250e1e68db2927719846e548fb85ea387a05ac05d016921fe00b887e91df1d0c3a2819d005649d406493a703b600c2474c319262d235e0ee90c490c30f4c4a2480182463eea3ecc04520e11ebe1d18e6c8d9b0774676468f8e8a475215bcd9f111a02920d6c68f13be0adc0d6806d00e61a5c349891b0d9a089c7bc46cd8d261a5c43041ad856e246c347899311d2130c36687d911f6276c3d788011dbe250c0d688d711de23c461141ad80de01b40d686151356181c3078fac91ef178425d85210822152a477c4f30bc212ec016841d1aca0a5a3ecc7d9056e01b4038891b0d1e264c3668693044e21847b8488d803e008414980cb09751f6648d868f13261b343ec82f105ca1b5a3ecc8e909860a4c016860389e612ea15bc91b0d1e264c30189df111a185407387d9056e01cc03680710d2623dc8a99151214e18144778d33134523de05e87cb052607ec773488d8fb20adc47484c300de01cc72e80a7014a013444688fb13b6200442f8edf128620a44cb85c11a2e144c2a5897c911b23a434984c3014a013c0398071111a218486b488d898602940278045003e1f2c14982e510c201cc8718ebd04aa431a414c1910b9d0ade474874b0e8e01cc03680710d361a5c15f82b71372435c68f888d105e134431891548c07246c34789930fb223a4261806f00e224ec05f85e1097618540168021082210742e686031b3e02a447881b30a9623dc48d88e9098602a4349822d1051180e47486970c0524ee47484c300de01c43668e5d014e029400f8021009e37a48de84bb01960a4c478882911ef23ec4a189db062620041d648f18e9e23960c885cd0e0a47a2414c8e900e21a4c414886121b6436430a90990c0a268c214897490c3084c10788f0905301bc039806d00e2134483f88291062064496787db1dbe2392366c7d911d201cc036869b0d2e26e468f888d105e1344214842512fa25643668603935601cc03686970d3626e468f888d105e133c30188608fb323a4039806d00e2273447b8693136a085415487d30fb2483c41784d1084210a4212897b12ae1b344d289d10a8a147c290893a93a3169c3aa89d09dbf01bc0388d249bd300840268d872379367e05e80bf052600b425d49938d1e246c474806f00e601b403885d51b3e273447b8693136a085415487d30fb2483c41785bf09a2264c2108429084a25ec4ab89018a4224026cfc91b0d1e1754474886113be1a4c6cf8f87044e01cc038806d1f1e23a426190d71f2a37a48aa804504d23b7a8a1c4f901993e56038807321ae01b47c788e90baa21842619143264e03947ca532780da01c40398f8f014a01147cac2611dbd3e1e6cf891b0d1e23a42ea886100e601b43e59327017a0a4c0fd8ee701ce3eac7c382511ef13b9e039806d1f2a03947735327923623a434785d510c21f2c6cf89df0d264c9c99c822726594ce6037806d00e63d540ee84f90ebd4cb603680731f2b3de47c3824b1f294ca627e82f101994c9e3e588e90986029400f8045009e0a4c1728ee780e64c947738ebd04aa438a773c24b049e3b9a992d0c7222a09847664d9f923623a426184f5082e12ea4edc06d00e212a46cf498789f2156c684486180de01cc036869b0d2e26e468f888d105e218426885bf084210a4212899712fa256429085450b46169c4d5875513b523de4e6869711ed1a3e48d868f13ad25b61db8400927701cc4c391a5132523960368071127623944b4c215055124062d485448d9b168c308468f91d21a3c3668d1f12021a6c4df46cd91d21a3c444885312021a6c4df86c78c3a41a2347c07300da01c4363868f111e22343ed882f0d9a0a9a363c06d00e225a436382a692d301cc03687d9105e1b1426748e991d21a644b648e9937e01b4038932512d223a434a89cd11f634ce68f821512cb34cc44748e992d201b403888e9042a25941548d711a3d25a634b869d12d14c9699293290d3a4c9c4b2532580da01c410a82a90faa1f4c3f288691a3e4c94371861b065e27243a983851e822742992c07100da085415493250fa94ca647b93279a3e1874444932590a641a298ec31f06f541a61099068a6370be420246cd8d9a133a98cc5910a894c5e1e383ba934f199c4d3531185ce091a089c53702254c3e014801d04554c261b18244a60f07e41225301943605ca97fc1e30bed41f60fb907ca5fb014c09a5061a3024624344914c9eb310a47134e719eb239c483052fb8e321c5466a52f997ee1a8c5fe4ae3a3d20ab44454a1395c62f1c0858a12a5e31a143418bf0a18b0414862493f81ca24fa67bc0e519ed4bb60fd8228a5d714842e6529183ba369a0bcc0d709d605e26c9c629005d2b3e20484c5095502b605880ad034a2b3a4fbc3f3078a47a23e5c2010f9510b61b38d108087010c23d8631085927be1e98d9287430e8439d49e793ee279c10989ee93ef083c10889f68d6f0f5c94846b58d6a032c35b52e785ce090a971c05101414b8628b8538a5bf0fe436c49fd807627f296dc1c103314b5e2e381989ca3089432347d1a65a1f4472852d583522af60698abc9f0f01b40398f869eb3) (ReplayFast.packedGroup 6 0x152a9c6c8b9066d4de6290935180ae014c2a54e518d2639429a3c6930da1431638590a78d2640f2693c6930bc246f427b8d271ca14246149902b87d20eea80dc6971a4d36266c48fd49ce7109c80d8d899ce621da634c51518d12aee21180891e55278666689658eaa329a478c387065d22363a2909091134edc58f482f885236220d8c1b118451a461e291e90de240f2268d35726f106c60d88c61279e1a5c34a88f1036228ac34893cf0d2e06c424d882f11121874446821512ca0224268842513c24fc40448bd1168e0c4455d87e7065e0e144b34abb895221ec155868b05f21a8436b49e1979e0f7c9cb49658d2a3022446c697153522263498c56905f1a440d893cf0d2a1a4c34b874f0936302462b8a9b0112187410a882f1bc62d1c188838911120cbc34587e70d4212a49e1482f84f22592348c1b115e5172613c8d1a83634f3c34a8697093623c40d88a530d2a2c642e48691279230aa348c693198d172634b8ac083634f3c34b869511e2126c44685c90d2206c410a84291eb22aec43b882f099a27848158a430a02285c7e2c3a312cd278630a93d283634f3c34b869511e21a4c0d88a4890573f1429f41b1a79e22342e4869109360224415842302161a4c5f989e1199a43140cf8ca718f2371c4228849105a1ecc0d849e1a79e1a4c3aa89e08d234f3c34b869511e2288444685c9279e042c34a86930d2e308410a869118622aec2138bc1218a067c60c8c0b1b8e21249f887eb27452aee085939b1c4d1a4630e849b277e21bc43c88690fd6346c9e593a28b934f3c34b869511e227cc9a8849b279e2aec214888d02161a5c34a88f10d224e34349874b0b9229bc8538ac70f8215c41c382131c3d429e0859391214e09e49a387e6a6a34fbc9e74abba7da4f3a348c69727da4fbc4f9810b0d2a1a4c34b849b15761a4456393f114de4e9443c87eb26a14fc618f8de307ca1c8c1cc87cb06f51a46214861d2722198c13c8690a7df1a5434b8a8ea7db1a4c34b8ab8911b126c9e786970d2a23c444693eca777007c3e3488d911a4fbc9dd89faa7df1a54575488d8d262c3a2e4c7270e8a01ec9d08de30b922234729937b005d4fb69e7869714c94fae38f93e987461cea478c2b711e1265628a8994a7cf08342108e1ea7cb08e486653e3961a19945894d5b8c92190c2258d5aa7c30c4419753df8fe20cda9eec70b20794d5e9ab86d8a6d74dac36c53db879606442e687010e0a222c32384d503794f66381888aa7af1c9c1bf53d58b921c1a9e9d3b114b14f46394814b0add4f3e30184b500f640f437785cd03264f3690189a2a79709e46f149e18c2a329a268c4d113c218e29e4c429011220aa9e3c4d113c23f529e2c6a10da94c6e02780a89113222444787e50fb60cbc155838526354f0e15582f90dad4f066ca8f5891cb0c441c4832e90630f2c47244cf8a2a14ea0d8c4cf0c1e06c2415c10b09a220ac41888430f6614f469a851302ea17329dfc67d0c694e460858ab9151e378c30e842914de429c3f387e910d6211c9c853bd8aee16046364e51805a008472853bb88520224268882b10a608447ac53b9811213429dbc755160d0ade15b83cb032206f29dac6ef0ea14ece384903c92cb2bcc6308c091536259462b53b18eaa290a9d6c7eb06694e961098f58a7472a3c59f821506220cd29d0c3c5063e0f941de4965842a02244b28d1a9ca3107c2088e508703013c051435b86b60e0424f539f8fe20cd29cdc87710f21fac42383350dca14f29ccc6a10da14e5e62893958eaa319a9c8c6330e6214fa7e7cfcf1fc6069479b538d8a5e06542e6538b8426372a9c2c631065d4e0e652857318ed4e0628084cca6ff10a48f9537b8e8a0c7c7074603882e180a9bcc4f70d7d4dde2bb8a2ea6eb1c249aa4d31879e34c26a0c7451a814dce05f93a6964f4c541988311164d4dc64298e26a6df19d433b8bfa9a9f11246a7536d9112214c7ea53698b0a15f46375367a4220eb29b1cc650ea6319a9afcc650eae31429aad35319721d4c65d53538eae1d5466e5351870e127a9a7ccb5269b1d5c66c5349960e1d5c58e534790f6346a9a2c529005d4cf64238876a677107c20886409be70b946f95339841207ec321532d8b02160c5f25327887e3db298bc37d2613076407e8198a60322a4916884106621b9429d483fa34a20fc6e352bd8426331a5e1c57b0b0a2f0a95dc60507b54ac60178327254b14ac38352198a2e486468b529da53a14f290cc83f0a711a463488632916b038c45a51ed8dd21d426bdcd7b10bd475618386d8a2a713dc36a5151a60205c2871c755176d436e18282cca1b3349490c930a8d23367434850d78d463172863c42723e943162d68610a14f0e2424f50998896423e1108646a0e34c3466d502b8b6218427ddc75316393e5658e8f878ea62c7a7bcc44b09c53b9e38491e29bf701746fd4ebd8216290a724c57f0b02285270fd29d0a7d37ce17886d29bd3080417682989b7303dc09a4bd98afe16042b98bd89b6f36ec73f86051cdd33b667685ff0c1636da6d9c2f10d75367e38b8ad49a6716042b98af699db36d43028e74984f15fc2c08ae48cc319849284b3180c239224fac0d313e9044e020811293fb034c4fe4acf81b207a24edc4fb184d24fe03a893e93a303c495849cd807a4a924dcc25923d926d602f92bc9357))) (q (ReplayFast.packedGroup 6 0x523463a8cb5191a2c1c62885190c3a31d455a8b6318321c7410a831124c23d62904d48b1969429e2bc93f107961d14a41934f26be18748538c8d0a2e48849a483a3080a0be463a8ab516c6518c38e821506221f5437382ab0fd601f419a81090381429e1e5819128fa48d43808705286e0ef444591e9279e0fa43e5828f096a13e4414457992ae15e263fc215290d15e63d793f1031a0f2c3a29221269a520c5ec94991f8a51dc2bc861d18fe51e4188920898ff2d1c18894968af32ff46158c6118fe4af42bc90a6a4131874a4b9209181613345ed52098a2e187438e8573241220242528427178151dea3b8af2a933303c57f8c6b16ba3264622842906221c742b985150c3a2022a4bcc3d18121294904534d8eae4d249a68c8318ca2ddc188861d0e3a15cc28a8809084e3f146005495a67a3d62a49c84725c152463f88e26a14f19fc853548fa67a389a904c71d0a3248223b7c76f10dd43ce21484a521e55236384818d207a1a7c3d78bd8a7df01fc41185daa63b0c7c9f7931ca917323460c85c918a150a61e580292851518e5b18c7529162c1a04dc09b03813e26a318cb897b30f2c0c894810e0a0ef41f48709207a1d145ec94831f1220a2a45c51929130c4438e8872a90b05d40dd481f903e21da904d2092349255e4ab86f72909521e1098a64a4c71c7c9315485824a16ac2a354838d2a22da346c61d0d1952060c883cb1aca17446618bd2a8ff1f6c43c547d83220f2c2e88d65096a330c2fc547b89ae06f2a3ac2151ec1194611c8650a8df055c0dd5465887a5042a30c4f50be5419e833868aa8bf14f499e8fd4a89319946e55219842a4f822e4c4a508524b8490c884502ea21ec2e491e8a827483c43753e996da11d2853c42925c2309e99e863a831b0634a2f4843863250aa0c6c18d28263144613819102ea4fc40c68bed0e160f2c1d187af080a0ffc70282e9214e0e8c9a78c8d28c2145c42e8843061a03a40b48171021215c429d4c279f8a2fb4a0983cb184d42c62b784f90bed309e6138fd98df24fa2458c319073e51ba15bc3110a2e3f620c6cbed28260f2c0c6945f056e51d49af8a9b188a30246308af31a4e22c425293f102ea2d1c1888387041e0cbc3f0920f28ca16fc0cf860717a25124858867318b951d65f682b728be1c2c7e290a728e951e659f84cd166d51de5758b19099a2b9aa3ac757185e326c9a684cd18014e06320805704491f363a287cc831b504c0c69221272d0636a3a87570eaa2fb49108c3119ba32740c69380907f129441f547587960c640c8888b02460d22a35c0bf0bf10ade15b945f0f5e1d141e588b70322330c7c4c5f9017e3e22a1ec529237150ae1ce8974831b0f2c18c943728d650ac349943d24f20634321534b89ea17820c6c18d269551ce2948706a8e3126c21084daa8df222c1a1546da41e16f2a20d20f288151ae096822306915126349871f277e512494254698622083c4784c27984e4f3c445801f005a1144322546792aa1902a32d3351816510461e49cb894a272a9ecc4450c8922c6613869327b222c432154638d4632baa30cc1928823232a2fd35528bb0f2ca2dc7452831516627a84baa3eb108c8fa42b783220adc2e754578a4e4c9aa1ec693287a4f64192832712a951563589202a8a707eca0e54518c421912a27c3971ad151363499284a8971a4c32453818a2e1d549978c030afe108c9c094470a71512602b8d79282a0892458c0571161133628b84a50afe108c2808539099a511e4168844a8870e5ca2152b582964ad2a22cd171862129466d544387ca0f2c1ff54418a2e46b2a1fc01f005a1142a1ecc271116190a705c70b0c42382aa15c6250c4650aaa1dc4390c8d3de634c809b1ef150e6628858517a150d617d82a4984f1c0c31293ce95bf2b7c5728b050afe2bc256fd435184e161456f543595c2160c5764cc38182330a5ecc1b117a713d42fc4bc397a62f645e1943498e7466485b8605233d0a3e105828f01992f4ea1c8bd318e550e66198c4f0afa2f125e9c5770b062f4aa1bc077004a4f3a639cbe70aea31caa1acc3b0af22f3a5b7c7170e262dbaa19caff0bae2be2a18c2e501ce0c32a17c3bd077e01e4a12542d80ee01e41df542b879650940179429831a4f3aa13caa9266a2a82a12c325064e00ba0dfc07700ea06fa70dc0731c35508e0e080e502d55086312820aa83f032c05f830ca83b0b94149541b8e2a1c5c5a547cd87761f3438354198e1634faa0bc411097550563858745064a1894383541387961c2c3a287510d26500c9aa53819862300c2529380a82304942d4854ca81f04940e0540d8d2622daa05c3e5072e4c729edc20f065d4f6632093d90c914c9e32f920789f611b2661c0c703c6481a5fcc699264d2fb63858699111920c68ec8224856f20c415b869927b51a0620891bc8ceb2fe433a868117d92fe6661867b17f150260ba93a0a80f1c5c5b94d958dbe3652a02c04d0141500e2d5940187461d029ffc6971a814ff63f88dcaa7f715ec2c28bd6a7f32d8c2eb8b52836306c430153f785ce1b4a0d8d3cb03614fd639386290e0d4fce02680e701414fbe3e583baa7db026c22484e2a79f47a41de82ef05254f2e386869520794f262be8c6ca7231f944298335272218e29e1c05508a54efe3498f6ca74b1c9438353a3a7be389a9c8c4210212) (q (ReplayFast.packedGroup 6 0x510c0c683cb285620a4661809514de2d7456a85c9042a2cfca0d86950842109c30a84db166e062473b4095831a3da41e58e290b92145c4048aeb0d2a02549b64e7789ea165c2fd4e2995562bfc404821507120c4490e8515084e31ac2cb8bde998718745798b471536311410a8389062251d438b88a10cf614645e8859718792aa645487368d3f217c3a9869f28862dda34fc85f0e5a4d8c3a983cb0e8a2aa438286f106321d4458e869f101250a464bc51719352aa642f872d26c61d4ca158829163a2aa464d4b718a2e187456a8b7115d520a60c8882927e125d610a897496e31c5c73b4b5b865e1fa431794929553145c404c61d101123c6393865e90bf063442f8705061e1bc418c831f246a330c41f8c671aca2c7c5548abf1852325c5b8821508524b84478884895532d6c5544c0d8852488a5adcb5b283608545634b5b8852109c47e8bbe95532aa46068b5b042a3d626b2cf69079606446b285e70bca504c8164cc390be48d418c939126c641c40c68e290b2e330c64e85171806109c6c4941b042a2b0a661cb1716362bf46618ae4a8530f2c0c8947b0ba138a62f18e2890bf217ca13d3ab0319506ea4792e0a58312246754cc38a2e362242fccc3246a217c9608cdb079632742e48c30a82734bc30c52c1831a330c1e581912581217e66192351876317c603861d27e205d40c88c43051e12948d6885d10be21ec68d82791bc62d14a44942b15e14fc60c683cb25834f3c8f492c1037a007c723928f0809330e1e59437031a48d441493910d2a18540c485fb09ea137c0c68695012b18540c4809523a106261e5818919854e469c89070a78316bc24c5391831a32146338cdd0a2a362447e8c02a6db1a5426f81b109ea340a9a9c39f07fd4d3e1f18834a46b484c0c64d89884e19dc6c445ad8b5a18628ffc0bf0bf520a61e58191077a0f9c1f483cb286e06340c891ff019a12d42f28828a447109c5df4579884e15e2904c4250af141d610a921c8af319fc4c4428f8a2e146461d418d851e06342bc8ca69af707ec91145798eaa15e2429c57b186915e61478579031a3332147c579265e482483a861d10a60a3c18f830f0e0a15e46bd9355156a2d8c9e582150712306490e8421084a15145f4859129024db290ed491065d48264299208a0eb35ec83a8853051e0c7c378830f0af24e5c9aa8ab516c620fc10a8389278230626bdc28f063215e444448539af6214a816d203080935ee3aa9075243641d430e828f063e0c3c3828579079652048168a6d15422aa438e851910e621746bd9426a05b0f2c2bc828f061e0c6418f861d20ea1c14a40902d042a4e4442e8c9d26a632148d293cb094a30c2816cad315ee1c7457e851910e6217499a8d7b82ea4872147c28f10a715e4997428f851e486c30e8853051e48d46bd902d156935ee2bc8de3274209e40ba935518ea32349e58519183212946bd91aca05b40b410a934f0c3a214c147923526db506c63a8c8d16c61464450534f90a648262bc8cba9b2b365431a4d938e4a1c1c313c6271b2543ce34a843d09b50a3e2bc828f265d22c61cb83fe851f41d481688530af20f2c30e90f3051e4e5c646872f156a4d3c28b8215114222c45b1428fa1e641d4429828f269d43ce30e9075205a214c2bc83cb26da4e5c9aa8c8d241220fc28b90f316c6202638b8808a6db187483a902d10a615e40c8828f27425204a0d8513272e20245b1534f98a24af62bb8c74a46b0a3c91a502d90a650ac5834daf886e152a429c75510a522c61f287291161214e83a921b257a15e46d78de327421f2c0ba940b0e4e32145638cd5266a217442989a69b5f4af42bc8daf28520f2c8168b1f02ea321499a885d19b6146430e948916f140b62db888b077a47a42f88c85163e336c5638b7907d21f2c2eb85190c3a0854188871d02a6432c373902d0fd60d4c19752bd8af24af464e828f879650dc0c8888b279e47a43e5828ea57b15e483a8c9d246b1484a404dafa46a0f2c0988daea46b1d5483a50f5893616ea83ac579031a33342bc9075197543ce1f290f4a0eb15e483a8ac6851f0f2c0c891e9041200b41de83e91c52149c2f685d1051e48d425d5075a57a210c2bc9075061e1bc418f8889265e4d4c10a8b79107e30c47accf5910f223c63f588f0a0eb4af4421857911124cbc10a9075193a43cc5bc93a102ea4db4618934f28894db61f2857926a60f2c41f90f58dd222c2879c57920ea32749a9884311124af40c6831121e605d41138387065e1f8487a920f288943ce2bc9075193a4d4c99792bd031a0f2c44593cf003e00b487a8c31237a115c87950f5907e36843078dd8a0eb15e49a983cb257a06340c8888b279e007c01690751862115c21490f50c1e427283ac3cb032247a49e782090f960ef41f4888b286e48d441f828f0dde41d4a40534fa8263d629a6c69509c54c762948e0ea57b15e49cb4bd98ff614224bac4291eb24cf49704957a6da1a323e8c2d10fa1229e1c2897490130c441c4875d101218bc453832f0c621cda450c31107122282458c397263920fe34a888c8af31ebc4ab8579031a329c2bc818d07961d143ab8c79198e315c6659483184220fc5ec8c8f099a3f145f9483f998e0f2c18c839f11620d140c88109107e323a2bcc9570f5e15e2910cfc10a79429ea3687e08af315e49f890a72442) (ReplayFast.packedGroup 6 0x506aa71c22b045253861e994df862e53761c983449bef073c6fb54d38e42534a7acc3d51eb1426634e90989adf1a646b7493f83c624fa4e6c0d51399116634d8458a5eb0f1c97a54938e8a524a46ac72307362352a6dc1c70999536623e803900c5393e0378e4ea9af012491254d5860a0bfc06654d38b32482aa68c3d30ea11eb602a8450835706ac3d69314a99f16942a3536ba6d61b42a66c2cd05960bfc14c54cb855a0fe41df50db8126436aa64c0c701921aea270c07500f61382a63c14f298b522c2b754c3829e0dfaa60d42928d952fe0a1837ea97b0bd436954bb81ca0292a5cc62308761902a5bcc85180615d463354b59a4e1742a59c40f0c81365e6cb8648a9634a5c3b954af87a20702a56c5170a7952ae2908525247d52a68de8030a6734ce414c54a78c4a51baa39c72928e50c0616582cd06020a62a52c225294707e491854a184fe0a92a4fd0ef1f420a848a6549d80a60892490c77d12421abaa4dc7eb115e1cdaa4cc43b0a46152a952c7252549525e03b807923d151be3498642a1c3438436b4d2780f6349a1dec1e30779515e3a1942920511f763be80310fba1d92a15c6f728ad2c8671487a4831f063c590538185ca0a52814c52720514c7e714846ca5a31d4498f81bc9ca3394425d523b84fe0ea2490d25b25a20a7c3ba4881807e248213ec3d104fa1a4c385923b207a1d444408307251a1002974c1fb052d22061e881bd0382524c974888107fd4d7638181fd27014bd618c8344a5bf076c91f52bb84fe4362685c0291a154a2602b8640a4770f4413e86930e1640f43a886fb0c8e36ae0de81c100ee524c07b92e900aa00c4693c411005d29a68de86230822191a43fc23918911d8e09d86eb801e201a266c0ef02750bf618382cc84fb09f41e886930e161d4437f942a84fb431413e428998ce32ec66d8c031862133464e427d8e161a4c1e882890ea21d0c37d827d1ade349c385869307a21d4437d864700a235bc6d5870b0d260f443a887d900621bec323843b0eca4a141fc877d0fba2c5c375949325ea34bc91d427d8e161a4c1e887510fb20bf41c28a6926ba1dd4038804f0e861b043b09271080a0894052802d03f2524c261876b250e1a9402f82d9274e21fc0e2878b04fa139495d42fd8e161a4c1e887510fb21e1417e83f91b310bf6385869307a21d44018849b0ec50a26349828907a21c2c3a886fb0c850a260278289070a0f443ec86930e161d443a182fd24e21014112802d03f218548e9928685fb1c2c34983d10ea2013c144838505fa36ae534927101490bf6385869307a21d440278289070a1f6404f8225005a07e4a4982fd0f1a2f0c5aa86ff246205c40ef926e85fb1bfc1e885b524620ffc202926f250e03240f18daa85130a2417e524b80a2365e22886230c852c5e18382c5080226d617782988b3b2c5c53142fd8d264a141e887d90e161d4437d87850eca191c6cb803107f21df417e81bb02ae16723eed257251116760b2924a85fb365c0189267292647c404f829725110a261e887d90d261c2c14487510b3a1e1494782fc850f1a2414342898fb20a242cecd9707a21a4c38587510f0a4b7c0184289a6ba0f443ec86930e164efc3ee81b30ea21e143ba87430de61bf435283d103420e5c0b2946f260e1e3439c876b17860a24858856f03c616723eec7d905f91bae17b901a85fb4d7402783d10d261b0438587510e861e1c3c287750dd60104a4b82250536027c1838d270efa00c43c482d1268610243b581bb2542499c17e80ed136a1f72a4bc3d10376524e01680290e8648fc93380c929134ea4018543d81ce50da8afc70b29121c2ca36943c9def3bdc8af8255224d47fe05d91fea923052c9188d81291f0bcc1214bd397a61742a46c2f70d7d522e27c846ea8ef51dc5635489862e40a2634d4590ba1310e1478c691885454e8a985e0a9031c9ca148706a8fb19c45fb4e33881e50e24dcce331d6e26e4860547b841e4c2aa3cc37f02021c1a58bcadb04fe2c5aa3bccdb04fe2edaa36c7292549518e32187030685046e08d802ea88b169430c543986360c740175429864250a2a1bd0e10da94e460f081709c674e447195429864600baa0dc2f504851b7636e8538a80f27741a4831b005d4fc660c84a519194e46130824b1d914db677c916104aa44aa0c3c18703714a56394852b06461c1a772d1a9005e04742a34e779dca39dca1c52318e5248c291ac09f09bd488e0a583789eb3048c1a54ee59806319c2bf8cba9cef160c2c08be896fb160c5be4e33a22626e47724cad9c6609c4136825b1d8d30de07c80fb0e0d2a46548911304ba3b925ebc23919592c8629785cc9523095c1378ec895030f9c59044b389be340c25991d294ff29fc2c18577150129fe548857d14fd2f2e5e585830aee2f5a5e5cbcb0afa30da714c7250cbd35960c68095198715c430c4b719a4623a25add295065d25d63a98b7690bf1c5464148438e2e2dda414c1910ba1202636483da8d3f103c23845c98c3a1a2a0c4d1ff0c29025604a818d0c3216940c64095a886062442185c9012a217c630940716322b045b98c99042a0c441c4851716b517260c688290e0a35920c4c095261a217a04ac18d10be1a7c04a8705061e1bc418c831f107e3594661818914de2d7456a8975167d0626714851710122dc204ac69f10be)))) (q (q (ReplayFast.packedGroup 6 0x15c41af87090c3229021afc571021205ac1888173021604dc1c287170fc60d7c11c8619147a11945084c5b910615c462d85810c3228baac8c1090ae2313ca9dc39702e530ee61d8882aa070ae41134dd199d63684a818dd098771c2461d858116f1508e371832e987715c430c8b629867182c6d0488399861c3461987ef9b6231423f1c7e30fdd1db63b688829867330c2b88109189e05ac384870d0ad630ec3aa8c32a7a303640314c4f8ae24f4430c8c4ea7a315c4084874d0a6e4f444ae84951cad4f463ec81c10c322842724c1a913cd2846384870d0e1e2b7c0858e491482160c50852618e1e1c2c024822b03f6089c3a6874b0fb21e7c16445ef8dd21bbc2f781510add18ce9308632a6af0bcc1fe4e6b9cae015c5264df9a58a2562508cbc5021628426d8c57119da36c4300860b1cd5289e3858709144e291a652c0dd29b1316e384870f18b532562f5861298db1c24386870f179e2b940858a1498b72bdc384870d1876042c5184c4f8e121c349cb4b679482042c6274b138096226a526c70b0e1a226a513c70b0e1a289c2c08a3a938f1bc43a6949706b925764ae89c70e1232142b8870b0b0219f430c8c6c938f1c243869591187525762b88b6718b6199c33e867f0cf2257408487090e961c3c6fc93570db211944e38b130216293465284610e9a32526fcc70b0e12119465f4ca58dd21bbc0a494230add257608487090e1e2b944ae8bf517fe042c50a874d0e9607043ec816b02921b44a2a86d897c31acc3694b678ae2316c385870916ce160c2bf861919492d9e62d81090e161c243878be1161a2fc40858a470e121c2c2b8874b0dde119465f8cc10b2e3294a9d93d12b1a2d9c11c8df90c0217fc851553b8e121c2c4de856b28471d34a11874b21be07748e84be18ae2316c084870b0e9a1c3438785810ce22f842b5953b142607043ec816aaa7715c4338870b0e121c3423286192a752f862b8870b0e121c345f084650c2254ea5f0c70b0c262f8262dc70b0e121c3462d8c550ce21a1cac94c5b8e121c34333867d0cfe316c2328bceab271c2c3868bc708ca314aac8c70b0e1a19f461a4a2f8e1a1c3c5178af5021630caac7c72707050eb6189827f0759194638d8650ab1b54c498886d28f9b44ac81b835722ed1b361dc86cd0f99562e38691b6ab13084c1c383111ec1561e2ad87a4ab0b0bcc85e45c3883a170c9d35583986e00ba1d4c3d9075122ee00f88baab030134054557f86360d0aabec69b0c8553062238544a237530401743bd83ba0ef2775d11b1dd63b0288dd11b04aa093c872511ba19a098488d5023839a07140e890228fbb1d243a382c50fb955ee38694bb8e861d42544c045297529de26482a11511297653b821314b955e6a4484110061359e28f8d668edf145c30e84290c6612943b7557787ba163c9eac0550a89415e3a293d523d13f7e27e956899a33f7c66881a720ad55d634c8648aae703dc07d85cca633147c98c50df8e9a06ea7efc1a919a13d260d481a31e913f4e17982409f970a842648a8e9ecf0724070878e9b073d9c7e58d8322c2092c8954fcb9f96098c12891129f97437c12b90c09ecf3d9c136826704b642fa7b3cd83049a097c88d4d83a1ca433412990ee9a3b10943194d199a3a360c0d48d189a3b069c0d18d1c9ea73d4c0d381a31ecd3d4e7a981a920b53d8e7b18f209f7f3cc47e581a51fbd3d8e7df81a51fa533467b181a31e9d32fe65f8cd0aae3083c1088b0c997f19c433e8683197d55be024883099a33344664866d19813346333867919a12dd633f8cc896372dd41c38b1aaadb0f3419f8404aad700dc031556985ee1aeaab3c02708a555963a98a56aac703cc09d556187a206f2aafce530521557627a85c721a948be2be87150d0e0e3439b922f27b5556e0e3889caab316dc0cc555791de1a92aaac03300c553e6a7c81eeaaa70f742d281730c2605ac2a3839703c204040a95551832e551e00e9546aa9f0c541d5554d83ba065a116c057005e10ec116554b86e60da420155498c7a08b2aa3c02b08a555160e3937d13d5550e40c8782aa83012411582252a7f1a6c320491f81c2247aa9ec20105da0902a9dcc9f18a61604660553989e6105c23a5537844e0a2c18b8391079a014c1a255358822516224ec697093954ce3a786d8aa630bd4123552f8216127aa96c14b02e1365636d8d94aa5711a4a149230aa53139c285422d80ae08b2a93c5932415549611e8224aa4750e40178117068954861e38348872b0e546d6551f8e9e190aa51c393062e528ca874df5826237d220fc7010b9a174420f9458aa3b1c1437c856eaa370fb42015519879a5452a8bc397080554561c88b56a9e31874435887b29e218d2a89c7431ae9544602b8d26aa1f0e4ca485211a42216f2a86c5b920e535ae0718d6aa96300d407881a301b20604a5880629327264c23a93e9005a0dac122550b83aa1544266550980f20bb406655078c02072c56755058a6e10aa680c9591a0202d2a81c1c911395406a7e9314a9ff127ca7ecfc11b8d19861098660a9f71ddc031533582f64cd244ec0d9113953e69668062a9ef110493c54ed8b5253b2a7ac7030dea0dfa6dfcdbf0ca553ce43888871b9653c6346820d04f20b12a77d2ad0c8d53b62208da4a9d71a4c2208f6ca9d3178434a8d02a9cf40f41f954e58cb6) (q (ReplayFast.packedGroup 6 0x284e56389d98eaa2ad2479c3c911e5273ea148d8082a305444e1c7290add27066688fd6937726ec80584c91e5d26ee26584c51e59264627d899093331c2c38781f904552646a72865b005a11d24c7c02108dd05e62658178931b015c22b4983809a04d24bfc70b0e1a1c3c636867d142525e6262896f0d1225de41a83e3095925ce02a813492df1314a94496180ea5654165495f81ba121c287894fa4ba018a49ec551021924767338e5f059524560288a4c921f243c877912b049e3be2487c90f04ba094475b490fa18209a47644903920643341388eb2920709941338ed491e70f040ed83ba91db32b4548936c91b34d7411348d384a2097476148d18a2e35542dd48cd8206065a461ceeb119a540c4618eeb119a540c75a48cd9dd6098c13482511d8d230e12b8eb2816b4aac05a48bd81d219ee0258068877f16c42d085f0810f19ec25189030cf6128c461869311a627644a583bf0d0e09fc399867b0946230c34988d3118e23344008397010e01ec03c8077228e41ec252817b117a2342466c67b0946230c34988d3118e0e5c46683bf003601e40128225289a23cc4e18915127a083c1c6827f21a5234e00d80251b1651fcaa648cd8ce20efa462c51f2749230e1df867d1381228638b88a0837f04c40df48bd91862fe4462466f879e01dc1cb94cb010506fe1ea81be810f19ec2518087137620041ce866f13b2233445e8902919b362c4a548bd877e01d403c827f0e66237c4b780891f1919ee49483be8cdf249c1df866f0d062662337c8cd1179021e33d80870cdd233603b807b1fb6031401388fd08d919be00d80231ed204d2043c3bf1eca234c043801b004a19bc25182248cdf1a4c7b283bf289a19244c884410cdd021e7b28087077d19ee1df867b010e19ec1df88cd11a719f44c748cd80ea01dc0dc867b119a243c1df802700361cc43aa895f131a128c49385af0b4a23b44b0894f08a225cc4698aba8cdf19bc4a7467b91b219ec48e807500ee06e446f8f652b3227641df873311a625dc9f3898292ef01dc03a89771eaa1a2448b8fce91a7128c00d80250216564c4694917818a030c35f48d3877e19c44bc48d1877e19c4469467b80ea01dc0dc83bf11a20efc03a80770e621d544af89c1136616bc33d48f58a2a15dc29d48d99eca01d403b81b9018a030c47a8917139e23644bf89771eaa042c34486bb1f9d39c603d807900ee0f0c38285d089c31a64270494180f601d403c807701123e3c7a584a502f625024afce711f7d19ee1df867b12bd3d5603d807500ee066c7e3905d03523d52acdc5a30c31234633e88d0ab331cc41df4fc780f601d403b819b1f8d4f9e9df93e72899138622384e0ab2f110498c48f58ea60efa479c3bf0cfa19c4479944d11e9565600d80250455564e112944c9377362c1df88c709462184ac986831375564e33e83bea0cf129483385baab231a54368554d878a525a8dbc69d236d4146349936a89a7022426943bf877e27927ecc07500f23f64164423384663ef27e8cf5d20a2069c7e84fd980ea006c03c80250d3608ac16143bfa4ca0efc0418f4112090efe06080c324ca01e403b83bf1fb227daa81c25d04de09a485f44bda8f612f4a504f5f834e3d7aa3fc2250e06190a956cf1f0c623caa86fd26513c93b1676286891dad423e0d281e8877f01e403b83c5077d362e03c8077078e362a6adc6991ab539ae2ec89a29ba3368c26f4d33805a00ac1944c5b8d321902627c697116d30ee08c81450b2a05ba581c447255a35ba580c02b0a5a2bd62e8954d0b9506560178195285d25b61e4896d05912b7e34d844d211d2b2e16580e701452ab631282191add297e3a68404947b1c2c3879502945f0aaca3f8638885b10b45784a2788fa39aa4e3c6f10e9a1d2c03c8075292e0b24463495d8946231a441c75515951f8e07781d502751db60fc94e4885b10a4574435f871a0e2c565435984263152086c5710c32043444185710212313c0b587090e1e0d640a58d3315e90d662b88109189e05ac4e387090e1e220c086835f0eda1c3456f853712ba1c2c3a68d0d06b210b40e090df1bc2026457a81d904c2118422e94d508ae38723b6c70b0e121c3c3b68581161a0844531476d8e161c3c2f6cb010422297a1afc1090ae2313c0b9895d0e161c3c1cb87e30ae218643878709021a1c3456f81090ae2313c441853702d61d341ac835f03810d66387810d0ae20424627816b11062574384870d15be10b45658b050e2e1c2c58089c702e604dc1c2874d145e0524230846529aa2c0c20082390c360f64329876d06b110b6384870f1b6215ac699435f8e161c3486f8de10132381422e84571479043644185370ae20424627816b02e625743a6810b021a56441af81c121be18642f68a271bc202642164a3d8e161c3c51e442d8e161c3c2168a3d9baa33fc15c822b1c3a07e412a8df0885b1c2c3a6870d0e961c3c22b844f005a11dc1158dd107f210b41624a278e161c3c3f1c2271bbd17b62b8816b21be38140ec80fd0e9a07044e381730fc610042f6856b144d17b6378874d0dde535415783bb247e17b427985ca944f1c2c6d88a118426083c55647e387f208340ec874d0e121d2c21682c5031a0fcc17b86d526a90d7eac88c3b0ae2313c4418c5b06be18640858213144d0d7e384810b06be160452c435f8216) (ReplayFast.packedGroup 6 0x13dc1d38f328f9f050c79080230dd73cd4057825704ba3c94acc8e88874f3cb44d583a70f9d073e3e1889501fa3c6c0e781431e42017c037810101fe0b4c68a8d1300fe1bac7998f2f09ce3cb42b58c1d2a711f0e3e188959cca3cba3e7cdf71e451f0e79b81431e421f0c3268f348f8703f478d81cf07b2050c790805f01fe00a46fb8f2303ee0e9c3e187cf069e2254793829b02b63a241278f1f26db0e7468547cf80de0b4c07687cf257e1eac9ac818509de16dc6118f2c9bef0a648e182928f8741f43e193891bed050e0a1936ca71f195c32e8706a6db00a412042d385a60b3c014824105a64db479b82dd1e4637a417183e51e514db627d82d3059e4e3a169c2cf004600a40578f2105c20b4c16c8f371e4a3c8c9b6829306121aea9b6cf2105c213ec79b476d9d12121c2ff92811e4a3cd4732876d2ad63c7c12e8e5f1e411db627984e91cca1de441e850f0d821b0c3b652819d123d9e1378f3492ef13ac79689bb1a5a1a242048976827f074c02e8e651ece4a043b892b324f604fc4f5854f001e38544c88f36a503399442ac85500c53d9e0e9805d1cca000c002803713d63c7c9558e5f0cb63cdc70ac4eb05c64ae2708c4770c16399479a86cb0a2237ee26186029a5b399479689bb09ce1422473c4fb015e0bacacc80871e690a1e16e828684a33cd41288417081e3cac01084dd1376239c0b38f27238a09b479248e79e5e11ec78e8f310c1618645dc425189f23c74a45846d0a9e156c2b58f311e320944790865b1e6e3cd404384ff1e5e2036275880c89ff02bc16782d709fd20360e3805d1cca182c36184850ec6143a27fd5991e49094679a820584a2095c78f879f1e4902be0e182051e423cbc73280af1e3a203479981e103c6077478c8f291e36385416f835700de1d9c27f9544901b3cbc78e860509d239941028f2100be070c4068f1903be07647948f1b05be01bc940480d9e5e13a47b38e891e3a02bc23b8e65040a3c84064880d03b63ca416f835711ce192c2398da30a9e3cb40398dfa901b3d9c74480af08ee3cbc05d880d1e4e059c798867b08f23caa406c2051e4202bc23b8f671d1220341698f250f3e093478f480d9e3601bc70a8f2f09d23d9c7448e65040a3c840e18e4f101a1d9a42ac4891e6902be1028f211b863cbc05784e71e5a13a479988551e62125cac34855840a3c8479780af09d23ccc0f18f2903c23c641ab8f1d03ba3854732860b2a8902be79781c31e3a02bc79481df03b6078c78c8e151e6618146968f310aa204ec3d1883d10aa22443a9858a9a5b3cbc7328f1d1ece3a240578f2903be3c640f18f330c0a076c70a82051e42059c79383532a8902be7978e651c223d9c74480af1e3a0814790805f03860b7c03f87bb11ce3c640f08d2d1e65239e1028f2100be3cbc73280af03860b7c95c92dd06ae08ec0098766815f3cbc73282051e420324039806f015e3cb478d841703b2076c0ee8f191e523ccc473854f0aa211b424b8f309ecf0814a814e6581c23c72708c64b040a3c8406480c71e6a19347084e4383f60ab41494e118d7e3cda6e1ce111d112ca60b38f26901b0d4c2a88f2702ce3cc23b6d1bf1e6d1bae2748f2e840b031c1028f190dd61db49268f1f02b6568a3b6c205028e3c62102c2050eda1baa102d53d1e4601c4063824104060814016801f048e017405d8d151a261bac0348f1d08ee196c9b6947f1e6a3cdc7988f2f1e520b7427586c301c2182c5948f668edb1db405d823d026e3cd44068f2504da098c7938f1f00920794a7183930c421254aa0476d818e2a2c1238f1f1e6a099c1cb8f268dd73cd474480c704d209c478f8f27249a0da478c8f1d1d121bac79b82690eda3c7a375ce890dd609bc79246eb9d1203646e18f1b03ba3ccc2788e430386031c060805b1a2a344c13482711e3e3c9c0fc924d1cbe0d341b583630cae1c1c08284151e564e4c73286eb0ee156d6156830c9b873a24adb8e431d123efc079806f0386031c6e14e439d120b7417182d71e463ca479295b526460fc4721547fa8fe3cd474495b783f256d61348f1ea8ff07e410182f30c5200b4012801f1a2a344c034936d08c63cd459d816d07f251faad1d5a31e4d56ce27d8474ab63077c0a955af86ca09c479355ad838e3c72406c0e9101a01a41cb849702d9203679a839700922032ad5c4e72b53102425655a785ea13ec35c55a1ab4207baad2c37307fd568e1338f34a9cb0f3c1ff480da9ca3c7a356cf2f05da3c8c03882e71e4a0bd479b805d059e038c27586c90f1e203435648e783a601741ab801125724b4c96e801304750046007801111cd22d636488b4ab43071c0e48f1906e63ca2acfc2691e69567603380ea8ec720dc41992ab0ec5566607480ccaa770184a9d559384e23cd2a94c1c905aa201aa81cf211c23097479a4415882a3842a72c2671e4d532e2758f36a8ff3c7c9f3c2631e494eee0748f2504c63cd29b6c4971aaa11b48e3c0bf00d1451e42a858aa0bb038c365850ea017471c0344fffa77601a27fdc4f50b853f5e2048f2b1f9f125433d4fc78b8e308a7dfc4eb1e5d3e3e0e28f1c9eab3cd412d815b1e4d35b66b693129e9704946d34eeba72e3ade444810b27a5248e66889229b033fb47fd829d1ffd35562af85570e0d31b62b28569246d2aee6ec8dd5099634820dac1b50ea1))) (q (ReplayFast.packedGroup 6 0x504744950301fa3c9400881411d124c8c0a1d59f1e3d03f600881411d12098412a80fd1e3e07e4790413f817a090207ec1cf017a0504744825504823c82008cf2905a63c847978141039e004407540af83f21052008c1411d12004478c834d027d00de30285de802302bc0a582c7015e050474480111e42050c39280368023073c78e80af0ad63ccc0e58f2f09d21584798860b02823a2424386170022033c02d80fd046e11945998953046908de5af89c9046b08d440340fd839e3c7479780af0ac23cc42b58f330022033c0a08e8900b6192c3b68f2d046e03f201bc1cf015e02f468a8d130ace42f2008c2c7015e05047448d151a260b4c79081430e4a00447988559246e1f1c0e78f2f1e3a02bc0088f310aba3ccc30282d31e421ed406795a0802302bc0e781411d120b1c1698f2102861c943b88f2f019e02e40088d151a26121c01b94d91e3e3cac99181f906e21052169c1411b8502be0a08e89015e057cac98f26858f0b1c79240af82823a2400880af2a76054a0e7c1cf058f050494041cf9e4a073c79a425185ca56d211dc2eb058d073e04381411d1200440578d151a2609741348271039e3c8478f8f27273a4c8c0fc836b06c6105479584831e5613cc23184dd13762f02102d2370485073e0a08e8904ba09a47908e5f1e3d0506102814127763c7a0a0c23b1e6a073c79b88e71e4a081405e8a8b028108ee79a81cf1e6e239c792865b028108160e78f3711ce3c9427d8f35010e02bc06682f50281073e79a80870022073c325864d1e42399c7918f2f1cca13ac361823b1e3e01240fc8a8b005e02f4203840f082e08147958f2d08ee25e211dd3bb1e6a073c3258f2f0c9a3c847338f23010e3c74057820508ee125424b8f2b1e62182c4bb84f3273a4f9a102c0691c0e263a0e7cf35047602fc2798f2f1e5a073c792820508c61e7c33d8f2b09ba0d84a2892ad08f62eea102c23b1e6a3cbc3618f1d09f23ccc30282511956185c24b82051c0e3c82128c23b1e5e073c78e84f91e661814279861527321a5c3498695155e327c6098ca9042218744dd8a2e839f08ec17c80bf01963cd412b82631e423c7c0e7846303c908ee79a808700223454689823b1e4a095c131826d1e423c7c793804903f200bc20784190836550419d938f0e0e0914394899284773cd404384ff1e3a02bc074875f2b324e7479182e91e4201c40fb8f551e52017c78c81c906ae3cbc11d8e6525ba38520e8c4f705d656620e7cf25048607e41318f1e82874c4472f8f1f1e5e050c1328f2682870d341b483651e3204fc7944037806e4f4478e413dab5e3cd207ec1cb1c9501fe2e385fa802301fc78c8011027a3c841a98f2706ae3ca41d380fd04aa3a2209ec0fd1d1200441a680290f8e074207ec0fd0c9600441a6807f1e3200a478e81c7027a3ca41ab8f210d5a090209ec13d01fa008c057846300ce3cd406682e905e63c940a0c2571e4104f6008834d00fe3c64015801d0052094403480bd017e090423691e11e4214ac2b78353165103f6797807f1e3256b401580fd08ea01fc0a18e891cca153c78c82d301da04f470d8f2d0282540a0a1c02b01fa11d40a18f330ab63cc423784770a9e01fc78c82d301da125478e8f351e56071c305880d02763cdc3d188e7107a3c947088d2c8287399401580fd08de11dc23a852b0a9e01fc78c805d05a603b42ea81d509d204f474484971e3a3cd4798856f0c2e384c3b188910c021c844e48669135d04f601580fd08de11dc23a854f00fe3c6416980ed0276384c8ef800329f503f603f8f1905a603b427284f909e63ccc7968f2f03aa01cc7328e131e5e399403f8f1900ba139427c8f3303aa0b4c2798f2d00e6201c3b8802b0a9e15442388f310926125c79594d91d11004600884f91e6601fc78c84e503aa3cbc73280ed05a613cc79680730ecd0046797802b028611bc325846d05a639940088f330ab63cc41288e891ece04f42438f250f42477c07e92590eee3c84031800704750046732802b028611bc325846d0a56153c03f8f1905a603b468a8d1303aa13a4969806f00223c6c7908103271d050e0a18e89039e3c8407e81d19ece3c920a0c07f005213ac2748f371e6623ec1918fc70b86041a07ec02901fa0b9c0a041cf9b86050e0a187a3107a11dc24a84971e3a3cbc7958f310c1634b47088f2501fa239ca65414380fe3c64ad68142827b01fc78c80ed0a9e04f20a1c07f1e3203b44f540fd80fe3c6402e82d301da00ac0a182e705d20b947908f291e46074c03880fd112a4ae20a1c07f1e320b4c0768023015e0334acc80cf1e5e3a2478e81c713d61d9c8ef80030eee21520a0cfbf1e6e196c12140fda5564b740a088a520f901fe03f80fd1e4a0b9c7908f551b8503f6940807f01fa3c8417982f907c103f612b8f3480ff008c03f81430dd63c8203fc1431e42225403f8f2309ca02fc0e78f2900be03f478d806f05a613e427984fb1e663cb479b81d10b721e3c3ac84b11fae3a2412c82551e4e0e9e1fc8f2480ff03f478d8f8f09ca073c79481431e42017c07e8f1b00de0b4c68a8d1300fe1eac1d380ed005600a414c8293074a0ebc0c285b7236246f21d3c0fd1e3601bc16984e502863c8402f807f0f5603b40148f2d05320e944d584f91e65073e07e8f1b01fe03b401483d90f86073c3d587cf09fa) (q (ReplayFast.packedGroup 6 0x1314ad552e58b524b929d2c6ed274928be1cd8a2e8ab31a742ac5431855e50c26bdc2b31af5532e32d95a69fff03a47ff436587a60d920e8c07b03a124869468920a96b1a5426d54a583fe552264ac59b192952160689554893b0c1c24e547f872e546a6bfc5911afd0bf634b82fca8f3147cabb546d89f61d0c61195690061518692080f70e9223bc03b802b291207041748e5a962f1a5c58b542f864651e2a15c3cf29990c0634b8300a84714b4a154dab8e9236aa63fc32b18fd2cc617c8b30a0531d0c81442fd879e0bf29fac32127e94a8e95184cca1a31e9426f49d1878a50ba3d4d0d10f52274274bc51f24363a5a9fec4f31b461e942ab938f263d1bae2e386eaa44b014c912508f81a6423a9f3c1cd2ac54d3e27684c50c0a25f49a78892a7bf014420884d508a54f660ed8e16a7770fdc3a851d38b8e474a178c2f11a454e9637a87030df634b29ccc2f3048d4e4e99e91f2903f04ac2e1448d903e12329c6c7212a4d4e2634b958aa70b19fc38e861b0472194a9bfc2f9058d4d4e1218e5f0c4a190a9a2c30b1b313cbe34b83071e5e0bf297bc4a905554bbe1e8957a91630f4445852e58252110c2a4420b847a082a4d6c9ad218d4b762198544a59b169469d52ad8a2e485c2de929f82125212940c7a5030549ae3108d6e9a831a746a0525f8c36194292cc69723c549463868750a47b111c9df49ad935a211291ac6d109fa4daa904c84510d64822334c3cf0cd147de085853ea3ab1c1418f8321032e52d28d8c6350fe243728b5cc9b02f6295a8afccd519ba1a8c66d51458726548c0939228a20b10fc93c407180e24b92880cd0b25f9439631093a4a1bb0c4c19a493ba7be24ea834c21327be41a2867c2130cce4ff419b509f86fa0dfc1798204a0eb0f341cf873d86861be439e503b862e457a7ebc3e5063e35a27dfc12302e522960a59249114a50a4a524f93a94654627c7c03f0856550c0464f67842a21c49168f55a84618d279bc39b1cd93cd617a865e9e6707842fc4f31a4060b1a797c22704561a5c9b24b339fe2427c7c0902f220244142638d00921f243c5994bbb88f62eea796c4fd03c6558403b83d103823f7c816928f09fa0bdc0f1956107a23f7c03b902d25ee06449774f2b805a4c9a2aac5550c313ca639693549e4f1bc41cb92309e4b17ec0c883f29e47071c0f446cf8d9e1d42790c70306460c8478fc95524f12d6e1898b5a9e3b0f349a94f1b887e55d2331c66324a11db627a876c9e33065c0ce81dd0b953b0678084c71dfd3a3679d903a9d132db42364bbb899618c45dd4e65805200b4a1f8d5b08a9392e26584c922d5387e0858e1e9c370e747a64e15873a4bd2709c4811c23541c96693d091d7247c47588b281f703ec9a24e0787a60e74935427384e652341dd4df788ba1ca428f870d08861254a148507187648c491b802e9b870f3c34b957a9b0b352c10f84189a7f03dc0cc4d3d809a028a696cb6d08e13456109867d2719344e33e8bf299571d5460c4c1384f2378c5d34b498e1e50e4a448706921f243c12d89029667243c4818259049a3b02453c213114e0cda594c029003a08a2557cd4b0c891e863aa87a10e6d234e469913f2216093c78b48d391a63b5c13490ce945f16cc91e49eb8d2e47524ddc3d328720d224c9c4490a95263e1e68d8492ef18849ec4953879a546402994de91f70c5c1c98d6891cf0f5c0dd48a78fe218da452c053009205ba44ac02f022e538a42ad10b0d124402406c317072648c23d0c7a119191f3e1b1823d268655e4a3684148f87084c7b047ab862e18848af944c8f431c549d58c6a8edb10449d347678f96563a14ed29f077508de11b8f971f020a747c947638e9e0ff23acc5d719051c461e283fe8dd70774a3046ad8e16497a334c30707f918be1e883c5032d09ee7ef827a875b0c4c10a83ad04fe25a40d383348bbf147ca6045c38b2a35da2aec10b23ee14fa2acc74309ff1c3ca6844b1887a153220dc4410a921c0493c44198d36191a1f0c3d51a790ebe2bb937e86e304546f043318de61ba438f833126aa0f4469f43318dee1c9463a83710e4e2d8c38f87110dd21bcc653833118a214541d78b0706220e241f088a90e6e1064317938487c31c9c5b183af160e0e241888ca70e3e1ba4379922d08364d521d7c6f9114e329c37b872518ea0dc438883e1194e0cc437b872518ea0dc438f88a926aa221c3928c7518a214541d78ca7084210a460c869509b63a3465a849b156a359468d827f174d0ebe420853918a10cc63928c750e4e2d8c38f87110dd21be437986f706622c1c1d788a910e212c21d7c3d502620d141c28371075e1cda258c7110dee1bcc37c86e90e3e1c943938b6306622c1c1ea8131069208342a584210cfa18ea198c3310a96108420c441b865e0f4410a87510d2e2ad220cc38906224d541e887510d2e4cbc83a8ab486630e241888c7506e2042419887eb115e0f8633e8736875f0f44098854b06921d4431f83a78cfa329a1b8c5710aee34ec628436b83c617e21b2c21d02660d221abc69d24690bd638186f506f50b968d985d885a7135434042c787a2100211bc237228a0a84872423785460a7c86e423583b606e20e7c0e11691050e1e694de82831a74271413d80a2349a008c1411d1200441698f21027a0504744924f028503f618c95208023) (ReplayFast.packedGroup 6 0x5e247cd433160d238e1e794d50cbb0fb41ff42f3879e04fc1794657829605b2179d5a502d9003632d82f3001a067411e813f0cae197447c8a5f11c523e60ce82f30fb204fc3e7834106e605b432d800d06da0d3432b88f9149a25fc8b08fa1200a40dc85582a319f925fe526897f04be38ac8549001206a459c9fe8e4b1a0129366ef93fd166525fe7cb825f1f0123e6a28926506c5238e0239583017201a2179c13f0805067609f8fff0806197409f8fff033a11b432d88e311f20d043ec953d0586195c1798241003e00a41018069118a3d3405d8a5f2b7a31b42b383f30c2e05b40c6813491f3155c2018a5f2b09238e0069488833b032c05f900a827f197432d8167027e007c0ce83971ffe0904065846d0aca482c47145ef8fb652821b1c3630cfa4bc43438bee86c70d8c5ba8bfe86c719e49784339a09a42e47d98cfd202d0bb685c860b2335080665b932d1899067609f801d003e0674100874f0e924e3c1b18339207a0ca2100c19d027e007c72082010e8e4e3c1b18fff080108063e787d90402067409f801f1c8200c43a8419d827e007c7208065003a006c3ec816702c20d043e794510e1e1d2c3a686f103820bb42f782cb0776308c0ce84e3149a34644f38dd51bbe376c23f897e8bdf0e5ca9e42ed8de21d343a588f905da54f42f78af50b960ef48a145ef89e61e942f7950891f30eec57a820189c6180a09fc20100520e5c09f42018f9e059c0b08069017e11b42a7865b01d21b5c05d80b90fb2056c32e8341005e080c10088f90ade35343a185e326ea4e3a6a6c2c30cb6514461184dd1ab24e3c3a692db1a99356600680309a9b06e43878a4d1a3204344f38dda949b35346ac80111aae3f2c6a248f988da196c2b283a311c71b5ca4348e18372063491f47cf8682012c24a840f0f9e01a405f816102ce11bc49c846c8f9f1254025840f06821f3c7ff88e1234e1a7ca45846f1b46031406580c9049200a41018e651d2e27dc20148e1892a1f3c7ff804b0682471c207881d0cba196c526846d0a3e165439f89390256046479d9237005e349c03c8075010e0b0c11b88e111f223fc471838920c13cee0069578927335dc40ec45508a21a6494247cf80961254034840f092a012c52680b9017e50a4237846d047a195c40e4341809207e44cc893900d204fc05c80bd017e2a2c39386570682103ca14846d0f9e207693f902686831c9c05c80491e76207418b83930682451493f8b6c903b0e4c40e94e29e7b47dc085953a945f1a5436a429d853a48fa49ccf3d02c207e449c8f3d00924124145816124e2012479e81f9092a3cec08b8161208a28bc832892992522792820d09322fa42ac7d081cd2081419622f802ea09307e424a93bf1e7a3cec10f894502c20d04202504582c63cf2820c03f034a2af280fc3c907753cf60fc8f3d092a07e480f839d1e751fee6168679183d023e27384c70a121fec047503fa352152a813d4732235407e24a81f900923cec81383170482030c7dbc45f28713d0ea6c85489e7b523c98392e72a2d25ee0d0897a970f1d4c5c3452f8ea630ba296c7430e0e14bc296802e821f00ec0874f3b809208ac3109540850b40fc8248f43203e3edc826828520893a3679d8e8d1e7a132c8205027a04e0d143a78f6ca04f07e4145822b07a60d12517c73f145e4c1a810c4fd0bf5320627586c90a1d24e6973948f080521d61e78404903b48a43a7864084f709ec0184637a5fa25cc323448f90d6207443a8637091e093c329472387361c8c49c4c39987232dc640857318c50f0e1e19027038a40821e1c1cd038e419214ec29d07854ca627b84ba983701e49944c058aa24f9a1dac1db076a23325decbbd180a109c60d55c38bae2f6a9b0d3610e6d56fe1e283baa39b06c46a14a77a3023e848a6917d21de418453b50b5a9164732812c1cb03aa4092808d0112b7e42d2ae0c05d00be40caadfc5ff18e556f67148725246d04fe09f8068a0730d4c81c5583808e560aa43c61126a940667db8537207d40463008c72a0130844a434179a022402480c803f02f156ee60195b98aea321245ac4eb116956de0ef83fe821f03c40d3810eab6b071c077803b0352034c92a55af8db2137c07392e2ab5b235c9488546ab57077427a924100564ea2ad3c6f90e06197a971c4df25c6136aad1c5a50a893476332861b1a395686a6087011add128619184a0ab3f16a425855938b521fcaabbc51f0b2a1512ab3c51f0b2a1514ab38d66a8cf167c0a5816d28ce00a407c84652921559e207948aaac7147c2e1859529b2103c2a2554f8036559aaa4c1a50021551603a82c2aa8700ac0108134a8cf052c0b6952d008e04d2908c45928cd429e0bd8517214e4c528a3c17b0a2e4844aa747a3a28e1e8a4e7c0c32852273a506cadd141a042c5c95247a3e225ca4e7c729248e273a969c4ef25a53f0628f854495b31c0c84f47c386261f0a504c74f083e191a16fcb8f1412042c56c42db85be0b6c887453f8a7e3f0486e553b9f820cd2a93c5e30c2954863aa875318e1546e07f95b0aa071d5c61654fb8eaa31d2a6fc71d16f1536608c8129005d423e0e2908ea9630714a584e138072384a462c70d11892c0625b8b008fbb1d143ee4d6b89d635aa86dc3d121b5508e38094229b571d146d54d658c5a359204ac62d01292cc612a8b30a9a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf6381837ca10f1c0c843508b8e16021c6a5841524f10df637a837ca10f4d743215083822e46e283fc79f1b3141be1e6906d843645121bec37f06fa02b4a4750678c4a53622efc5950bbd419631190b4a0c702b49184c3b98764096343947c987740e439693bf289a015c31087270d26021c61d902529724c9c11e8853265611b2812d025277e513482dc057118140969df944d00ae1884393870b010e111c21c85b517864c9c11e8341005e1e3461b814313d6089261dd025277e513402b8693010e0e5ca95823d0682416ca5c8c3b005d416ea2693bf00ae11a4228502588d64efca2680570872021ca1483971ad20fb481250558c3e419a826d5910d2a4134ad74c898e8a3222268d5910d2a1344ad7504d8d424152824c02d004208a2823c01d014941161e8940ea0834bac27a900a83170f440c58f7497d719f43438beaa0730e9c47e8d12a04b021c901953308092f8e9fd8be2a047361caa892eaa02f021cac894551345403e18b83912a3254dc1bd500b8a422bd407b85d09fff0c2c36c4ffd810e480c5f080cc9fe702eca354f2f879e3cba3b3c31f07ca4e846f193090ecd3fbe38687430a421c1a7eed28712410e9e3aa83a690a71c348d4948087e3214c62343ef87de0fc40664fd186f60dfc1f78b3a9f9b1d2c36c4f8182663e027e5c40f240d3f0629191a929b211242a64fbd8bf207742e84bd5858a3b041644bc797aa15dc5e34d138d0e344a7d9d3d50a8d3eb63588b3a9f3b078c0664f9b863e0f9498b93a09beb0e446fa4f99a9aa10027c0c11f005d3dfea118af49ef70f943884f6b8e02197a79ac72705d20bac79a4f5b864652fa7abc753199524aea508d391255364e1f680cc912f1454085953b0a750e4e1e9831729c20e4c44b83428a5314a46c9475b8eb6300a7a9c38524e13d3e2c78fc09e8f1a54a89475b8eb60e2c59b4f4597ea2d546ee81e30c291d6e99b94451e762cdc38b8b8117e62f4418a8cc30cfa1d6c573821326c11d6e5fe867d0c3a1cdc41788a917821d6c34a85172a262f7a0dec3d7013e06f279dce2f18053b9e13f8eb49d83013c1154e539ca60a5a5f5c67117d53ad6252851902f64d9c2e04ea1a7120632749ce41111521a643788690d19346e13f8d1a8a4b0f4c2a58b330a4a148c10e91c09d230c4ca3a4e8f9d1e3a4426384c51f313a468bc84cb1f3533866708e93098a132c7484e8f9f3a45fc264917a9d1b48fcab04e65a6e21ffa2f6d42906fd0cee19d85ec9a6734cc7444e4b8e0a3a22720c1991a7e2ca407e4d5f81ce029a328c87d0ca1322635b809489ff1a7427f4aa99912173a417c82f1551356634e8ee69a9b1c3c18b8e889a330f44a414c0d818e02ec186947e8bdf472c2f78878979f2f3c6068bf09a0301d44c1802f235233f621b854488eb0edc93a412d8ada1c9c23a411b825a046a478c23d11e133867608e8e99af087c34d946299a31a646ba4cc18d2a49425fac3d108092fbe084814296672ccc1a443e182622ccc1f04bbb821653fa0f8c6951ae907ae7f98ea1049e3fa2055c1f1015607aa4d6c4270c3626b25cdc2f916eb02241554b338e0a152a56bc69b2b1529de1298eb4949b1a5c27f435186a20d3c81949c1a07244ba4d5c86f10f24b3c3ed87eb075925fe678940b1c09250e38383b92abd238e4718cc10cfe2fd2471c6730cce2fc233ac39d0256263c33a85a9119e0f3491489430b2a238a467c3cd119d238ea8d84050f9f1e7c0b447a9a222096477146758256250c38285468bdb015c670448f8d32111c9574105820a06ea20dc61b0cfe123a1b0c6f70b4e357a119c70b0e8a5054958413f8b52106a056c62503f2190a006c13f001a08cc0564285808e01a2119c65b0dae3ffc074846b05ce01a400d80cd173619720cdc59b0c2d02b623684f90c2a11b405f865b001a01a402387d91736070409f800d08da02fc06484f90cea196c36b8069008e1f3c3ec8fff24c60d045cd8b5728a21b448ba869711c602b49e980b502f328442f640b582f208ca056c7a50f9e1f6426e8fff06822d5c32d9451016a29dc4bf89c113ce3dcc05690ea816b1e942e787cf0fb20d0426e834d16ae0ffc1b9816d0b6a14cc05a89e71666066c81182851ef63dfc3028f5c850b02b487e8fef220616e43d440ad815a427430290f883370d8483680ad20dd02d626e819b149a0d8414280b51f9206a482f436197763d5a142c2a1210641fc5ba9086833713740cd828502f6069c1b08c0e834f26ac0d381a51fb926ae00881a31ed50a160cd84dd15ae3a341b087df01e61e6c94b89ab1f5a02241424ad795ae2e221b0c4c51ea60d8256bc38d15ad2706668954913810a167d69047216633f480740b5977602d482d8605212902d626e8c9116ea1dfc1429063016a3f325ddcf450c0a3d6a5bacbbb015a29360bc8fbc92ff3d3c845906b21262eec84646758cb61b5c0348047003a3ffc3ec8675032e1b44471d1751bc519d65cd81c0867333dc196c18325e50bce344915c833b19d4662936f19ad05e67e881a903463d1a056c47b0996283a006c13f0cb60d043e794510fb206741a6823d047e0034074830d00d25464932829b079e006c00e804706c60bcc0ae88e3019213cc27c846b16660ce481294e507ca07040cb828520820174a1591750c2a173c47c832d00223f847e68ffd015a) (q (ReplayFast.packedGroup 6 0x2e363a794ee96675264599844d280d2dee5bd857d171930d67798efb0d123b6a5e3cc35178d23ce09283c9292e23cca6c52bd843e21841e989ef068610d422294389f8313845568fc1298118ce30e8632a55f111c6c348f3864a0a348f488f31a7d48d621c9438a03b0f5c0e080991bc24b342d2901d0a9931a62908c6925d50d9610f844106c948a629a8fd4a0cb084c9f04a25865e1b7c39b412f8c42231208ec12f023a352a4eed24f2a7a23a21b2c3d313ba289420c870306c93cd6310906497d70b9c79a48e397d6238a640c0e31901483638a94de806f13a401b4a2788ee289a6add1f71ab50f860df83e091e318a4478447583b611d28fbc62323ed47561b7951a9b5f148c6d740b78e921d1c16680b705951b361db86cc912b2254115497989ce25e287cc32323a934561c68d14916b0b5c45a4b17879e2c5a86cc2e726a539c606f9528839f072c0e74037839600da513c489144d065673881949b0b0c5ca874a2590c23612511ca250b0215ec5114a73a3e629ca820c6990c85402e04e805509c5369e80584bb0192369c82050238192408a85ac72d26c615dc64142018e5a080261ecc3d17b615dc5e84c3d8afa160c61e50b3a95e03dcab041058e8e1c1c61b810491cf0494473418b8176062a7bfc12b07b90f8609883e10a96088c7bf50598fca51a2829c1e31bb9379615c8de4a07305c481c95b09f6f021c7db455d9906146464d411b823623f42ae411b8e5a046c9aa4b4d8e2a1c5c5a6503982e603d40b84ea18e8a3a82812c44128953ff68d48f6b8b52151c2d492dd29b1314662885812579064e0c98f6b0b9e1c141de4f6b832617426f9c3cf0d2e37cc24e4cd787a6335a08dc9eb02353d8e185959c9ebf124c2b74f499ec63d247af905287e34ef41f84f318e0242d46a5431d8e060c6c18e8f1e9d27145c82c411b8aba23f408d4e0da46a0f7a5cdc7a706323a4a338c04f2165046e08d86708e670ed40ed83a79b4e0d1208dc55d11fa046c2ae94eb074d14c6349870b23650cc63018f308237157447e811a830f2d8c2c08b46823730ec2ae83a70d2651340438733031a387c2318ffd277e10d45cd8e5d02364d74685818b08ca14c425d92e90c421c2c3968755265e0cc45d38ab527e21c1c13f8e0c8237086c8dc811b030d3cc62e586f71ed5387e05e80bb017e0fcc7984b9b8aba2fe41d347338e6640e42ae944d277e111421a839d04360f3404395229467014c0174a2b824e50e2415c6e10c711cce2ae903929d62fe49df944d084208342328c3b0e6629bc1c58a65153627cc188882a8e671a4c399838b0e6228ac4fd8aeb15e62be436c808923e60be497b8844945751a43f387e90952211c5cd8a2b23e628ca5cdce1f18122e6c36c473398761ccc3988b471406387c56a4d1381123dca3f9d0f30fe6308a415c7311055285e6f982c49057042c415455da04a021c2ae8a171a261a6c22c862129722b7c8d490f9255d3dfe10d91a8942f1a1c50b8e2e97c30c5413f920c942f15746898a170d0e30ec5f093369ca3402c6c64a1798761a1c689855d24524efca26820d166e1a4c396827d0e1a40f436886b11ca211341c582251a1607e47bf8b81142e2a1c5fe8ae717be09fc0bd90d8a55f1a1c99b52298c42469a7c0d4d90b852f8634994b9289a4efc043821b1aea2f847c086f307ba470283fc6992a25405e0ba807d2ac128662118e1e8abb15743438e2e8abb1a1c4f58bd11a26431461d8d130d2651342ae821b17c24efc50c91c10de635d250ccc3b1a261a4ca26821b17c24efc83f80570c421c2c043872508d211ac914852d23724e9c29587070ed64a1c12b877c8abb1a1c2ae85710b0218645f4455d9a261884349944d249228649df86d10d621084396827d0aba405c85c92aea5e31cb49cb4b71818e0fa45b852db8626225a5f0d32317c209022aec72d0eaa1ccc44493b10aba2e9a958c75516c53cf61898f3ca55f1a4c21c93a72b5d30d62be8583186949d602992638c4e197a91bc3cd073a0fa48165229810e11a4a1c521182ca0ffa8fbc43918b5440e7339102a38f013c02981c0a38318842079326a12b14ac84a4d038876340a8d3c44718b5466e3969362a2c30c5c09594dc98771a1c3419161187623f4600517f87d60de28bcd45122eb18644c38614a2c330ec794515d8d3648428a2c0c7228702ec186511b817a341a881c24305ce0b12681c621089a214a100c585040130ee61d88fd1a0543f68d490f9a9b2533a681cc3b288a340a85cc5e70c29340e68190b9204a40e43108a192072103c9df50e1954a185285cc3071345340e396903904fa340c81293bf081e4efca2680570c421c9c349870b010e4c9c50c9429047a56444d195af0a5a1ac42ec94e89a071cb481c827d204a11a4a2686930db217649df80570c4211ac38580871432515c68195aea16b04742a54c3b987619c63aa8671195d4236121941b27ed41be22085a921193c861cb83ed028e0de261dd03918761a4c7b68435289a021c8378c3b1e4240e2359c7270d6608fc32f4c5198a215ec61e416f986e05ba512d37714493c863498f6d088a118ca2680871e424d144f58ffd044a0fb40a380ad2b1d42ce05085d921c14276a9c84dca12b1ca4a634a198d2649e450c86429be70e0416442939be60a4a846d4b9010e190438086251e85) (ReplayFast.packedGroup 6 0x2dd41ba833d00a61c3c5e58c358f4a481c32c928716d92f2e36886150d2613e4114802d08d90dd6185833d00a61c3c9918e5f05160dd41f68693277e3344ad78b590f5a4cac013939c96eb06741ce927100a616d47a08e45268e08a4016847096af4cdc60142f380a6476438392250c4608a20bec17d04a6095461a417d82fa4504179916282fb09640be47f59dee1fd412982591dd11fd6768826b222d0f0e1e687f8833b0e740ce83cd1c861fd40ce43a7979631f462f857517f50e861d38f12833b0e840ce83cd073a37bc4ea43a1874241c20cec19d1c360c6c1ce9519078506760ce83a1261906761d0819d20e20e741e68f410e761be46eb9211080a0ba4650419d841a0e8410f8b5717f631f462f8cc5033a450a5abc21f073a0e842d88f4117fa31bc66c4b21873a050c18b953702b20dfa562c4e30bc12a7e991924f07f92a0e3a98ac493ef47cc54f47f98fea390a1d0c3a1073a0f3472183a10feb0e7477f43a1873a0f341d086b887870f0c239c39d1d510d261ce83cd0696049c7a6831b0f4e2d5c1a443a7a30a0dcc78443a1874e186479483a0874f0e9c10f83cd073a0e8439685b5080a233c174830d1d9a47ac19e84732646046c05d89f719d2185469f85c70fe911ce1d3821f079a0e744678ecd022e1014174830d044602fc10d8ca908e51fd63d490608faf3bc48c443a787420e741e68405119e0ba476680531e220f341ce840502363bd21d0c3a1070a0e9c1e6834b024e1f5c03483cd15051f5e1d083a7079a0e1435ccb571e9a0c6c20283c38f8e243a1d3cb7507420e141e687f919ae086c1118f890bfa101446791cf05d23b348f5830d067a045c05c80bb017e033c6a58b211cbe1ae41d381590c310e9e1e683851d9a1c3c8af83a713ee1cac76c43a7870a0f34195834d1ef63c2c1c783a70fea1fdc1e1927b0f7207bc13887d696430e841c287f919ae0f3420288cf05d20c3405c91cf1d9a045c1118d4b23d6086c654932319d22c843d44ca9879a02e4a918d4b19521d1ca594f8996ea4d52654c72719511fe65ba836307420e141e68eff0ff2101472f915f0d6a44fc12c8f169e2308a4186802d017e11b2785c385079a0cac1a68f7b071e457c35a87330fee0f0c85d8f170f723622784c25922713c1e15694529dff0f348e747f987420e141e6840516ea0d8c1d08385079a1fe499188cf05d23b340298ef504520c3401681ff017e33a498f4ef58a0e3b5e3878ef48ff30d8c28383850e1e0cac1a6814312a60c5c393838f022e27a43fc87771dae233c77f8fdf11e232a277fc507062e1c3c4a98727028605641bf828b1deb0aec8f14ed7978616d48c78f13194a4662721c34b008e2a0c0344349aaea0d2421c88c72a4535365b691db1d1132a618b870f1a9a2db48ed49d582e256dc8a847a98f5227525bac3cd07420e14654873b0df20d0c1a2805324ca3d0498386b50e82045c908840505d23bd476b8b7519a2390c4ea4cd19e0e54424eac9d504b638e25bac7a508e602fc12889d516ea11ec6684ed78d6a3a9478b825b1dad3bd635a8eff23d63bd2783c4110436115277fc2ad1deb1e943d4c27104b21ea489f868922693bc612c913e99530f348e78ca89dc309ac1328259217d3b765ef95c317d13b662968d3e9d9b0d148ea816882fb05f477686891db13b161c28ea9879a1012488d10d12224452752d2f9180138e67628ecc9b1303640f74cd19dba3c1c3448efe997b015402b834a995341d40b1834a96eb3c4478486891dc127567858ee30d123c5a3ebcea51d5e2754754473d9dea1cf4244847b1de11cf677c847d22f90f9e1f38cb887430e8439e8f891e761cf43eb95b918cd1f5e1ce83cd080a233c39e8ca91b120be471c8cd118ce29646428cbd02121f5c5ba4d89a6c656e46c44fdf9fbe185a7c4c3a10e7a3cec1d08ca90ae21cf46c48a590ae21cf446783cd073a101417c8cbd0212058c3c28cd118ce1f5c6428b758a2a14ec42284a91f121e9c1068c3116ea2b1a7c4c53b108a12a46188ac728ee02241534d89a6c63e246c48ccc9f1314546424ca98e7a33723ebc3cd0d591cf61e6839d080a23542d8873d0f3e40e21d0c3a126a91d662808c2c87430e841ce8740874349941ce8f4107410f9e3ac8c9a87431ad41d08f89073a0f3439d91890df2386c1a28163080a3bec991825d22590e861ce83cd07421f5c18c87a7242210141f38ae31a221d5c1e68405180232a435a87a520c24cb6665866519a50e861ce83cd07421be41a2921108e64b2e06592caa46b01d48bdc07b09b940e61ce9039119d32f697a834b0e6617644914ca999ae328618680bf08e531be63786770cd632f2637c75718de312c65489ad1941450e2138c27218d3bd68c18ef5090645ea5e6c40507fe3774174914284034cb41008bcca07f1d0c3564f3189c2111c7984aad9606138422386992932138c027903f155a028405f93a723f1172643888871faa51c42e4501d824a4072707ce0f19cb189ca4049ef8c063392329c2590ca521862708b031ade04640948d4a86930f4c1a48861043e27bc1a1812724694c5e0858336a5fb16d489352eb8dc214f24ddc07900ea0b2a1a4c21f0d3a0d244dd8703287526ee10f8861069226ec3819098874f339c1d349618d2e01e44b052dd91fa09f2966c0bb01453bce62b857718f1))) (q (ReplayFast.packedGroup 6 0x187c28b86e69e0315c464bcd91190527bea2884211e02325c4f78c8295a31d4c1c6838b15a13c0608592212a5d3bfe1a48fba84eb09d48128ef684eb09d434d83cf288a1cb43aa957b1dee513417e849d060e1f64a9e8a6925624cbc65793f104724c921afc75506bd2d7e97b87e691071c5ca4d946884eb511413a838d06920e2c4414275a88a1d5455a9445266e51143aa8c1916be3bfc08d94451dee1d5439692b1041e51a43f39331105a4f4ca268f0104ea08e46574f018902121c2694b5fa88a276477b944d288a046c77f875516be1cdc454922d28d24ac25afc7130e2e2d7a77fd44506924eda77bd4451e513bd61c58ef1871a2b521fac20f07e93ba60858a0297cb1d543a995210afa2f926a6ccf102d109ce13983090dad0d266a683489db350ac88d829886930d0ca8c83489da350741fc83ba86930d24767c3191c350d26650872d0692344e689838b1db1344e76887551a263b3c60c4d139dd21d544c7839d1d9e56049e98ab50422344a774cecf13c13b6676792b0854f097c1534ed19c360674767831d26a93b3e1ce83cd033a1014766c8cf20a60f7a75fc1d525453aa63a98bb49d3b352c2964ba1971212945d0462b804a009c3154a558cf2295220fc41f15ea065c06484ba982b1d4c60a4e8b822e049c017486990d2472a721c4392ae92e768ec8b9c974b2e945c88573172d390662a867918c50f561ea8123073a263c20281c11bcb013c6f24e398eaa2ac26dfc71b0472199c6df89a69c672a6455085731565194633386509c070914983957e8ca31874a79865099d333a45a24defa7063152674cce916a128b628b8515145936163a98b8e9a9b06741ce92bc9a5733c483b4aada55e2ab2679c117197b086c65e4ce98ae62d8265ecd4b1e3d29065208a290ae628c260fc0c9032d301e52a875714812f86a818c1697a708e413f9110979f4b3c5f0491192222f3a4f4c9e919892d6654c8c07011228a207dc02f01f603d42b74acb96b208249e78acb1a7d2d668f4902b1a7d2c8634a843d09c52b2e0639090958b15d45144a0ba72245424f4cba904fe2ada47bc6812a6a408c47b492398ca435c630446788ce32ba490cacb058924464888c550846109c60f4911884a109c60348fb91fe09fc4a34505a346141244acc650b0232e23fcd333191d1eae6558c308d5f2f4c2e644679926175c63d43c3997632742eb8c84833b0e740ce42f3808e47120cec3c305e60e740ce812316421fe21a1c39d1eb10bce17993ab03390bce0ce87af08ce0e7417987ab24e21d141e686ff06864ba43ba8bcb0d5e555c3b081a50a0e30ec52889f104fe282a3d5c467079a0e7417986ff06860d140ce8def043e2f2c47d81171f262484492846923711d6e3a18747006255e45624467879a0e7417986ff06862f2c3a18c2300621e24490932302710bce0ce87af05e654643ad821f042e119c0ce8729062e254c387867513d248d4a5183170e1e4c7444a475b833a0bcca8c94a305e606744a9951926aa11cc3d58739a1862792239c28b10190bce179847288ff0e74202417d82fa24444ad826b1c710bce9aa8467073a0f341838ca105e6368c39c834b068a176423f473985e64d5418384670d2a4fcc6d18ce909b911fe39c84dc85e74d541838ca1073a06741e6846b240656dc3ad9355073a0f341838ca1033a11ac90195b70e4a119c38793f31246014c19e82f3045211fc0b84923860e328434a83cd1e9a1ce427142f3867a1c3c8dd811705e51f3e3e7892288cf06743d784668abf157c132825921912c862b081688f9f3a2c12c8f488abf3afc1268ece88cf4d540ce87af073a06743878473060e119ca8c814312a60c5c394855f16b21f3c39495192a5a3e4c3d58b208f9f009411493bf1b09157e39483170e1e147c08f91d905e608a40628693025e4daa233c39d079a0ffc2af80c908e606741838ca106060e741e68ddd177e4bd402984f308ce045ca9191b923de33cc720455f88e60c1c650830b06060e741e680cd2b6e157c3adc7cf0695157e1ce83cd07fe11cc1858307194219d41ce819d079a1c3c54094190d9e1d6c22784550abe155c09381171a9a498c2379049121d1ce665e8e328d4b07140e386a51a561ce26f7c3630a0d375e5418ac69a9b0b9c85e4ce9881e228c23786d1283d32a60789254890732a4745447f83fe355222ac4550906122c23f84851e012dc64458b711c812f9e55286d48a534a94294802e84973a6c1258e9c88ab120c22a848108f23c3a22acf05090e46321bac02b08a906760ce839d06ea0f348e7834a833b048c0ce4bbfaa321e9c1f947f9873a3efa241c7f9090611ec23e8f1289073c3424191988a0b2ffc5df850517cd0dd60ce812306e9067633a819c99af19fc55b43818d0200c49468a670701334696c876a995302d41278f489943362c4634c6f954e397c1fe4c3585d20c325e5c5d908092dd68c38f1504b244f24eac3cd073e10123fcd18f2316122478146b9873e1cec37c8f4c8743196c722419d879a0e743fc839d079a1ae40ce8375873a0f3476683fe833b0cf408b8053073a06741e6870f2ada0ffc1ba874102e227545ba83a10e8218645e143a186ee1d043c683a111c6086c8454b758c320ddc1b98bc30f1a30d44788d4c86eb2dd41ba8e030c290dd60ce8117073a49c4ab683cd07fe) (q (ReplayFast.packedGroup 6 0x1064417887710f21fac9859443171521de8e58c2a905f106436e8c7f187620bc978875508522d6ca218ba6905f106436e8c7f187620bc7b388a910ee21e43f5832f0dbe2a6e6618736905f30ec54d842916b6510c53e44198dba30ec4178c0914421b9c2c1857717821064605482f987631fc4178ad90fce21ac43b4ad9a6160cdc50689f3872e3dea43bc98923ae10a4630482f953627cc214810b25311b7661d8af314ca2bac214875513122c1c43b8847198610a436e882e94d3041432b951915722c3c1078c3b072e43ba32bc11b0cad220e3418cca8caf195c082888312ca1d545838b632b1232d24f7c71716c51fc63f892829107511432b81051106402456c88fd020a113c53489ef21f52b665378a8f15361c5c417858311fa2a1a441cb0f16d22ae46618882955f56246304a69967e2bac6048bc10b06220a4f7c429084a2f424bfc4290c7524767f595811ee5202616b880891c3160c9b1485398fe2b9a32bcca10e5a263c70d81230632344a1fbcb7b0aee2df21bec14f213d023e06b808e85eb4da45f142018b2a080213ac51f0b2a3d0a082c27502fa0fdc1e882f50c4251444bb92850e4e55f48bc818d1162495c1058f69086a1c2ca14810512a90476380811d0a950bd60be88fd0e5a4d541fb8275072e05f447e83d10e161a4ca3789eb268a512ca5382f5297642341be86f51cba0fb47ad88e102aa243a1fbc853123a0fdc32b8ef11e5125d638086fb15b1247632b8f1086f3378c9d08e6706f1214e32b872d10a651349aa48538cae1cb413a839726aa0bd6349946f294e423417a4657a88a09d40be865713de0d2420c87678ea642d232bd44502fa0d2408d89ef0c8a104a20cc39728cd08de7288d8d1b4a10446d342018a3e359ca458189887615120bec2011e520624100827502fa5134ab38f08840351140bec1890ae209d4396817d1786052c79a875328de08020bec18904ea05f461e839705e50626396818904fa08dc9aa42ffa08e3a3211bd445031230bc11b42cb87a23dd211bc72d031209f49aa817d0e5a062413e8275124a2abca0e8de306920e5c11b418982fa09d40c486210cae0c1420c8d070cf60bfc34d83cf059601e431084190e4e1c2c56f843b10a650a46f48fef14d24a1c78142ff8cae1a6c1e781890c4210640be83051a0e0b2c17f8275289a0d2408d943f05323dec1c284128caf0624a26872d26aa062438582750c421d9c4ba865688271cb42094657a89a09d40be8349046f0bcc11b46458e5a0e347ca42f38296195c2cd82f302e1120e1ff874f0c86436417a418983125114396935504ea062434986492ace1a7a1bcd30906f106260be827503121a6c1e782ff1e260b2c48e957d26721bd4a05418989061cb49aa8975031209d43858693294e191c37d87030dea5244696448384ea05f40c4897512fe0fb41f584830c8a2494a0f86252b32523c487497f87fe1d3c3244483831209d434986470c463c34238418992ea120c0be818927020d246af811b0e5a3e54541838d293d120e4ba943f02fa0c2c181867b0486243a209c7531f2a4d8c3738a56831305f413a8de3283a50fc312864482fb05f420f827482fb09d40be862106921c2c0c4869b079e0b1416684191fb2341c0288413087650a43938fef017e120c8f38d6708d9214e3a2828d10a5120e30a86190b1e47fa209d43f08a23b64209937a831305f4a26872d26aa51140c442378e5a1d4c7ca8a831e76320c5da8313245d06260be944d0e5a4d5413a823702fa1884323892d0692491c8f8817d0e1609d4310876712ea51fca8b8657032e120c025867b1e160622241c27502d20dcc4dc8349090515562aa861484170c8410542978e4e495c3e58297052a394c10380cb2b1e159c72547678e4e0c7c1f28de327421d9c3e5902912fe563a0becd991dee05f278ac51f0b2a1ca40a590b0955f007c014943f155d3c4e92586489e233664794437d86fa190a787d4a729221c0ca374e8da1663a320bec275046e05f43244f0d8296166c79a4875872e0ff20bec27502fa107e1e8926c82fb09d40be839710e905f613a817d046f1d3c936417d9b3209d408d841f14d250fc385903d052e24b46cb823700960e5ca8b948f0d6a05f4560441fa3e21c2ca5d83c5083d3c2e8f8943f08a2349c2098af4883f365c3218d790042107a32bc59b0cad3c263aa93370afa31d2781d3bb16720dea780c38d11113bfe1cb952c9d270f44a5d4483871a120c4fd4975872e09d61a482751e022b4213ac2751e0225d271cc72d192f27ac9aa42758e5a3c0413a8611a88a4d5213ac2750c2230be34d870b23661becabe489587ae40fa308c6111e023ca2308c8951e023bfc08d8a8328d2220c3f08571241e18443a985d5185d22567808eff0236325c71c8895110538e664b8f010ea638e264bcf011dfe046c78188830ae21d4c6328577192d30be6178c6519b23a4c64d4f039e022a0a44ac75311293bfe77f8f0184ea0f44778c6930e161d4437d946e84eb3c0413a83491de10a9e15382a89e030e2c13a4c5d84723172373c10b0dcd3836210944a8dcf3f0c980873684eb1b9c13a49efa89a1a4c70646e7a89a1a4c36884fb26d509d63a98b7704ea466c1a48753163a1d4c66c87531e52295c08d87172a5e1fac457873702161fa442388f5062227bc7808cd31936) (ReplayFast.packedGroup 6 0x13e42ca92ff24460d04a964a79a836397c36a40c7818e032435f4147828e05a21eac0792a89048e09183d494df061c0498a6f07a913fe04f869d09fe36ac2714a6f8c5a061c049812387a2048c1ce8f590136378467140938236024a4e2c5231dc9024e77a8092822b0f440e09561022a4b7a32bd26907fd025623684f90c29024e0c380930cae1cb404a9355013e55841838d311a2227124c6c69523f9195e04a8187031a1cb432b88888b931bcc8f6409b8242026a04ac1870126025404f869d0c2a12cc04f95610d3a171c26f4095998602542e480951f75172653788a91ece2a0a04ac1870126186430a8571131a172453788a910e248b47b3809518fe472c9858a7894df1cdc38b8b7314dd263604f8d311e5a406a2e4c187012618642b88d9f0e6e22a443886150d2a3da41e8809516323d142e48fd51a5e1a8421081dd0daa2634a5a409381262df40498fba94a74c5494f931285ff077430a42b185960bfc91f4093830e18b4049870d04f2280c98783071b864ffc16392df11cd024e515809305624eda049ca2b060e061c16382790c5a0f444b091c71e5e024c870901a945718b4501c22704f1061e0c3838b1406067447e92b094073bd40c349d985f2268a0c3c11b030d08be47e9354830f061c396822f192d1d7670d8a2b131d061e39681870cfa18b4117875d0eaa4d549d892b1156a3d1c4ec91d7191a2e9c5e7886e8ebb4c0c117cb8b030f08bc0c3875d2b124ac23aed3b7030f5114501822f0e5a294c9cb81870eba4ec2529d3b71407280c5b8822f2b122d1a501cb71045e294cac48a0294a72efc3aec3110e2e1874a9786e70fce1f8443592290eb908be33e872d15361a745e48a53045e4f2c838422f8e1a2ec41e791e3297608bc0bd8c9897932c649818c6114a6330c37341879406061c3738b4695374c0ca228a9a96e708546ca4a9ba6062dc45b98ac10e2e3d9c4548a9a977f2d1c20c88fd166d2dc66cf8cc315e61cdc4548f9f11fa2b9a417c307105d227e407889e93b33d1c18c89d91c35263627a92028cfb18b433e8bbf195519f633e8bbf07164ac233ecbbf0e5a4d544f5867d0cea26324ecc3cd16e1263633e835f20924c6c5df89d9131a1cb49e9939701120e7475c4bbf8cfa2e2e47e819c96e30c645b84b178eaa305233ec67d06be14bc56cc9eb044d2abe4d591ca8cfb2abc1af867d044d2abe77a8b17155e1cb49589589265d2abe1af8aaf15b22df63a9872d16ee56248384ad9844e0f3c1838dc30d2e494437e83812b452abe1af820d15b22abc5a34b1786be089c396853d93d63e521d7c4290a790d7e13c838d075e0d7ca8c93b686bf09e41d78b1706be381c39683af26a92c5e13c83af162e54645adc38d276d11fe2128bc8875f09e423f95190c8a09e4a22838d08fe54640828b0f08fe546413c8385275649c447e8af914ca2bac5798ae724120eba59fc7db055511fe13c8385167e2b441e6819d0f4e3b3423f4acd871a0e2c5664b3f962e3d4c13c4b1784f20e1477a872d19421e9c689433b8676089a51ec61b1b7d2886333925e935b0e1c832462980564252105c6290415148e2918cfc86c30d8491949798e86308c01884f925fe078c9d749698e9e0702366c3b10d990cee19e833a92af01346804943a60a250a441c40912f121de1838df28cef362c91b46698cee26b224ec5d520210b9651e82e48833160c37342ef8e2a1cda13cc105083219f413c42b185de25a213cc2b104f21064082849d12ca195e109872d14d20c4c7b0932e893b04144b282ef8e5a1d549aa932f2b1219a45b142b188320414158887705de0ac458b82790832195c29789571d510bbe1588b1704f21064177872d0ea641c4ac489f316ed0bbe24e92711a620edc59f42b184f2106458b888305621cb410982ef1d520c4c7b0907085631c3481e93ff0e5a1d4c838958916ee378c1f282b12a2d220e58b82790832084c5108b5b11062b641898f6118c12d6e5108b5b04261cb456c9362944328846048c2b0216187468a4b5b84262b6463095890cd22d1a56cc32b085218ec43c87eb27c22b647748336962f2c5c20c4b3f879e504a58bc1050ea627ac6654969995625a4534c755174d25a6396821316b610a49cb49578e5a084c5ad842926c5220e1958a0d1726084c214929890ef566c80e4669872e0f94334427990ee1cb49aa84191c0e09e243bc27908320f3c43b467d93d619f44414877833a0e74467847f0b5e0ba45df81e30c2d09e6396888904f2106439686571f2920be80d86a129e109e60828b0f0cfa09e420c42ef879e1a5c183849d05fa49446f48cf719a21df213cc105161e1cb47ca8b1915d60f3c183849d05fa34c4936827905de20bc58b83f3003e4b32417c697079e1d149288af3203610a435089568dbf06744c78e1b024e3eda36ec4a50f11195e7b486971a62185486d8aa52035106608286572a3230ec5348419105e31fc36e8a8f1ece22a43aa8c1910ee21e43f5832f066e1b7c084873711fa2cfa36eca69105e195ca8c841918761cb436e89d90eaa4d544b48ea1174e3a4465a4969905e29a432b8c3b18fe1b744ec8755148602245be88790fb61fac4b4930b18252df63968c7f16f7472c9974b3f8ae2151c291854d08a6012caa9482f8cae546439688890dbb195ca8c8a69288a106661d86dd18fe)))) (q (q (ReplayFast.packedGroup 6 0xbe41ec892a8c4f02d41c28f7b17520c4c5f88c77288a291c62a8575112d15ce46a82008a0347fc5be4491a2be33746018b1f190a33546338bb719b64bec33585150626187c327420184020e9c3aa8201983212443948201070a052c2cf88a514621c2c2b9897528dd124660c820124ca0e145188cbb0ae64d1c350850109061a4c38584911d260f0c6218c31265e327482a8cd48923120c2484573a68a118ca2693bf0c42342c3598955019a08f479045018d262fe421f8f1b220a268c37d82e5213912464448ac727a64e5c1078c850ae6225c1898f7b176d120e34994f7027e52e483342018402120c3aa838d15c1120e100926518050e9e1c68b06840308049328f00854f0e3458742a594ee18948d34201a4ca32ec9328201111109ae39393bf289a470402b952484033064518869304021d0c153852704d6513446c8e0a84d7499460c8477146209f410082a7074e0e1429387290d261c2c3a1814b1fae25d484f9295061e18dc7298483041e2964a3b8c6702160cd47f387e72ade12a474f826b0549120e9328ac6854f499460c8a31054e11dc5e1827d0d261c2c563820f207a29646428c6725b62eda153cc1924ca11dc518827d0d261c2c1008385207a189c5638483046e15c452c8c8518623354a3b8cdb0e32140404486730c3e0a9c3ea881b10da194c24844838e1640f455684831e961aba313c72710625132241c3ed08063c8472f8482874f1d0c144c70d14510806932888924ca08041d3847705110e9e23b8c19146208041d383850c4e1a4c9df8a792899189e1d3872924ca09f43498385029627c492488a52202189c2f6816894f3112c21c9063044927c61c28f0e874f499413e8385184e2f0c2da85f1078629e44f89107074e44049748bcf22b209fc5064a7984ce2ef2100cc1908ee28c41c28a79153651341004a79870a30649328477146209f46138a7927a632749978c31190a2edca3b83131d6929e623b844710c24efc924847093e32a6455089f125b629ea518d265146129de8fb94d9091d28c605a89e0906314844184a2994ee559a50ac6c126a920c63a1870d26f220c2447d3a50d3e19022f6c04902ba17b229fc423041e14fa3e9c69925a10996605824d04ca3aba39aca490e6a2c3a3b7c37302ba097a21cc439089650a239ac10b18ad02d605a873521bd1d669a682f3a7e6268a05ac0b517160bca313c1f914f10eb6129917087571ad48af917285e702d41588385016a06741e68c1924ca1cd417983ff07da3184231902c85e7306405a8143079a06744a99519062e18b41c28801022e0bcc39389eb0c4e403c114828b17961acc47893d71ec63eb2179cc19070a49c405a88010e6a4994a8c862d12a630641c283cd02862f2c8248c6f0cea042410693d3158e4e5c1798f4708ae30c404484290c763e1443c8253167d0bce9cb83c3188632741798c310ede4cba179d32f23ae517c4378421241e43d426e42b1833a11947c940b5a4ca1cd431682b100ee006c01180751232565410987d31ed2236c05a944502690ac639a9265163e1f4c93287350c5a0e1415883cf24e251142029363042623f41b18f3b05e6450c64242b18fa6499439a838505621d641d588fd2756084c4f9862d288a0e9c30e888f209a244431c83ad10f1223e44783ad8cfe0eb21d5d2650c5a23f41b142b193e62fd45aa83d10cba0be41ec83ab0c2a0c2c8168aa50bca56441584759a75623f410989f3288a1d641d3c3a714291d668e58879075a28a45188759172128c630e91b1155e3052514ca3116e228a250acbaf14a231f496d8c5e8fa749943e988889357129487f47d393e61f4c39a926526aa107c45889eb05f20f641098ac7265e2edca3b892a8fa727cc39a9265177e26ac3e943ad900a1fac3ed8a15150a2fec1d68b7e9357318433f846518051f4e9328c970e6a49945df93d319764cbc5638213176e3214a3b867f04da26ac1528c031c4e1f543e984210fca483c86e933502163274480939698c3199c66a4bbfa4ca222460c92650e6a0e145df841f24e227cc10982f9158e2edc2f7932e977f30649328735070a49c44f98bbe985f17c48844c2ba35e52aa613c3e506f30de43938f9a983349949aa4c159532042c4f84c138b66067220dd0c70836211253bc51f27ea558a12fc25f14ed302e84b82591d5929de7708a771d65097e12f824d04ca3b1a1d5c3d11f2a2b1c5db82150626302c86e8109295e06ec03e8175055634e41d54c0b8fce1f8425492cf0556405c9894be382f62bf25e7c5f1179d2f4619194c2979f0f0c80a4bc98e9e1012554c5e5096a2aa25dfcac719b6296458f8aaf176d19761e8865c977b17c41e1919e972f21c4a244b7ba92a0eba246c425091a3472557c215155d2dc628a85751ce51d668a18b9681370f4404d447f8c5a2ef4214847e8a0b141465b875917fd1abe29086ae8e6b2efc0ce88fd177e54640a1867516e21cd461d820d02121cb43aa8c8d272e485c422886b16f52dc65df8b710c5a5464a9b880d028630ec3968bc91e8e4d525e4c20d021219d43968755272e31d460c88f50852309a5dfcb7116b623f4a2293ab18760e345798af915ce40248a14b7da56e4b8a5b8cb71171638e25b9c07900ea0b22473c70d208a0494473809905720acca71949328fe378ca5593f496e327ac3224a9b9ace) (q (ReplayFast.packedGroup 6 0x4b3c1d483fc86e3197c27d8db285a715d4939417f8df642641ab88ef0e861d1434d957d234e1904106821f084210fc0bf85d905a61f646cc877d0f16141c3658c01090a1e344c385f518822e7c51a8f3d15f505fe3a4837100d222f405e817f05910dc63a18c2300623f74927934300b21e121abc37100f60d5a098c1310a491b763ec86dc88b7116c13e4a2985f651a41078b5e944718e4504c84725d5280602c8b7885fb0f4417e91c71e5d27c638586470e8e1c1a4f4c477033927961ef819c939f4acca4249c59402042c5a249c1806600ec75149bd871a2b223e6c38707162bda083c7010e06041a1a8c7cd06a227024dac93f1e59142e361850a8f33352c62d476b8f6e4a5c3dc92ab01e64f9c0c0854f0ed316dc2f84761898e3e82369cc1514c51a9611383791bbd13be8e3822480e3084c038437980e255c41098a6283ef0f941cb837880e355c455b4027804200ac013802d0e8a1d0c00b875b00e21b044de876b00be4b240188789250e299c96589b525be01cc3be819d25521f74924829b03ee0bdc5528b3b0f324a9c95084ed0ed107de3a386d280e351b44e780210eb61d0c4e280210eb6273c3b5879d05c2017c3a2802d0efa4b240188789136a13bc0ce87750fba1d8495081f70d124924352829b00e1273e3a1802d1fa6308c01849c598464a1a4dec7470f8e52f4120475b8e8a1f6403480bf14b61d6a4dcc6f32416141c0b3873a92eb390c0824947833a2b9c1c38059166d1fd60ac87f4928b0e647bd492b8c421c7c993924d019611b2489c9871ed923ee10f834891cf1f9c43586670c69225e820810490db083c25e481b80b2206a418cae726162e0240dcb35070e2b923fcc221043200ba3fbca2314811f5612d82711d951f4e777911f04ba45da3e7c4c512de10246a9476f81c207ba12fc25f137110de54a820f15dd06de3b781b714de200421b862d00b2239c13c443794de01645154297831a0a520dbc69525de263414b8d4f0d2a18b48ee8a6f00b21f3c4e287d30d2a477414b8d4f14de1c34a4084371b5e4d340db8cc08fa7141c0b38e3e8f9f1c349fa8c2300b21a54018835709be43cc92d87d9041629d43c242978c5a29bc61190f30d2a4fb48ee91a90dfa1c341ab888d052e082c90082268edf30ec537473d8e1e40f234fc7f918f11a368d586d08cd709fca508d710d19194e28a8dbc87c311041f0464f9a6611b2324c5690aca4762322cc3d296d189e27384c5112517b62b58e048b8b032468445738072018c65280d921450dd600e83748abf1a149964549a352152229fc861020914b658181048947559452c40b58d3e1cf202cc059171602d202cc0b5072a1ce402c438f91f6274a05ac059016a01dc9d08075003601e40128385071e128c6d682251ed2249c082896b128e24644e988db11fe022413f820f1ee10e3e02c8c1911aa19144f240b580b2031401380b512260e344de92270f5e16cc236436f81823d9478a4347868e014c10d836f20750d1e18b870f068e0d1410d82230e920dbc813420184b6447202cc55f0a5a016429f8201044633cc1c7822f0abf067402c453faa320162296c059070a0c5c6b9438f872a0162100c059033a23f402c80b5072a278202cc05904020e3c1e786ad12f21852100c38f11aa02d4100449187b200c2153c445086a0a9c4aa445b88820474320437d8e16116a1b8d1f706e20df20d3c1a720be069c7418fc8871f01641c2927118310dbe38587010df6188c1b7437d88b200bc1108d5a86df1ca4a14837d005d0a9e0a78189139e090a132c70115be46a2100c2a7199906263948bd0828f169487e91a90311016610093ab040223f41328059071e0414100872d06de4b741c28693288a440413584910f3e051c185881a892350dc327438f840209941b7826b00b21cb496e84d086df191402c426580b202d415340659a16352a02cc6270e1608042fe8385069a15cc02c81a10c322fd45aa83d10cba3dec2b883eb0c2a019496e88fd0b4a507c186836f0bf6039c3a194af2ac21f4c08481210b8e17142488e0b27ea0db41128d0904ca157c05587b925661fdc1c7852d1586318c5ff8bb30a7e30b2296cc3119c2140c12c8ca5290a3e12032c5e30bd2396c746405984024eac47e82010c4e15cc329838504d651143ea80650bda507c60686190c2a0dbc02c954308d90dbe4a2959902ba45fa02cc26b181a17ec3358f7b02d233c402c924908d901663a18f7b0c421c9c385805914120a5c1ff820b06de14b22f6c26b070a3dec92388bd02e615c42108f95158e4d8c5db8a59041e3cf2032c6270ca609ac2b987d5070a08043359445181a3dec3938bc900ca19249248d0b2202065c3b783410bda18623b7c1692a961f3c52c4065a4da1d24a8b870b070a47c4923943f00ca05a43b7836f0829019633d80bf00c91dbea8b838502e61dbc0b440658e16185407585fb00ca43e474e47d58402189c329826b0d3230341c28f7b0c2a14045548b0108d9194e10093ab0ca6080431386930faa193c4188f21103520c634990d89037185434991d08c9f193ca8b47d58c4e194c34986af861650da329c20111fa0e1410094450ae6194a335cd5f263624b45e486488ca73dec248464f97ce1852313c2012756080447e8201016a0e142b98b0d156e083c7bd8ba9198a27a43138bf516aa) (ReplayFast.packedGroup 6 0x4484058800321421b341d9808f9d9200e444e400780024484058800321421b3489280cf01ca3e0c9498880800300044c3912680030b4476480e51f0603a488980b10006428436683b3224a033c05d860b053e06840d2856520e6448c16a88cd09ce023c1d283b90002001c3e8910e853f0b44764829f081e176a14fd125214202c400186cd123e1edc962860b05a23b240728f8301d2444c06789f5011a0a7c263841122451b360e481c7223e475481845db81ca3e0c05886f90e0a02e46f58ded007a00ec8608ff501f2535a168c06105a2261c0b8456583521b5a2abd4b120e50b4603082d1130e05ca168c0b1000602ec07f8153062e0c8418f91d5223e42848928159210a449c891807309ce0b440d089731ca247fa168c1c9224a247c06d87b922260b440738f82853f02c405e80b905360a8c14f90c1221e07f402b942505210b5605887030df21c1405e8deb05360a7c4424003a24a000c89082d51d9232943b8927b0ab615ac893856520610b5600191210a9e02c41d99125019e02ec07480e522263e0c850806d0996156c2b591272062182c02e81c7146a22d47fa912d008e0b543bf8781255620843dd93e70b0e3c8c83985330342339c6dc42d581621be48928deb110232440d081a505360a7c839910f0d9a4a42001c54f224a000c05984e72246261c2b591272062176c2ab82d5214122164a1910e85ab3b24892860b05aa1dc43bb927b0f7622149f38acf01da25ec83942d59d920ecca4282d48bb744942b59031130e449c067889f1d92159485092ab0c161ee494540038006156c89340038006176c44fc0b10172012c20794252852296a2edcec90bb615ac81845dba24a428430580cf038e4df42b2d0a1038e153c1d99125019e221400283da8007428488f80031d92155e0748402800707240018f830766449406780330ab60f6c89340038766449406780e501ce3b2488990a10392156c89383db0006036a1edc60b29f1036e02d81c91ce2036a058c56501620b5616a8f8281d7139c89140b1a1421594764803301d6449c05883b3224a182c9e887730eee1de496287bb107a423c839855722420f6c26184c70bb50f6e1d99125019e02ec4ac808d0a123fd427383da8aaf159476480eb224e00cc1d993d10ef220f43b992c5224a182c05880bb0996220431389590aad1b5e5158ff48acb03ac89380b10766449406780bb01ca3e0c850860b0aca448426586d7034206a40d28ff520e628ac69f91230b6e139c44f897c8daf03947c191250aca448426580eb224e428430583b3019e22043c087830f7620f428480b3123d1596074911301620ecc89280bf1bd637b42078495291611b42b2912b183a1b2c36b8c008f1f34fc839478ba0e6176eaae912285e30bc489240eb81d6129e7c180e505ab039c47640eb817e02c489589872242156c1d99125019e132c075911301d23b2416a850b225a129ca9c912312de1b048df450b89d6142a253d121224a132c05883b3019e37ac6f68c1d1ff6448c27385090bfa3fca075c0b1224a01f46f68deb017e44ac2ad83b305f21b2c253849701d5129e7008e891802196436b40b1a24a44a405884758c0a4282178c6cb22550b5641b82d18766273a12fc771290902c689485db05aa448c20b80b11f060394073911305ae0b44896910f2652025c178825e816344a489284e9076602c43bf8783256620f43c7911301d21e2a058d1290bb60b548918417017202c476480e92226428416b82d1225a443c99484c3184627344ac90c11fea55cc0fd8a3281630b5489180b1224a13a41d980cf08ea1dc43bc8865107a14242618c250b6e177223ac3b329090b5689284e90766253441b883525660f8c96282d52226039c074878b1f050b568928deb1bda0b5416b82d1223e44b488789511f06131c4e690c103f611d4890805716623b2452084a7214111d64be88810b6e16e40d0847520e5290605f80b9081e1254017846f23c2195461b495181ca3b24137912a929b0ecc89280cf0a12131c7c180e712a2444a2edd125225213a42ed8f8301ca039c889878f1d92428489283b3019e016c41b88332566073c00180628f1f0ecc4a891248bb7449489484e90766033c05f806d129a40c402e81d5100e1e3c41988570a12130c26584c72242448c61285b70bb6153c2a88d09224d25364a690a092a34174895494d80da449489484e9076602f44a6854f12a2073c02d80011d9203a48898a412246023c14d82a3053e4304691910e9483016c76480670f4925461d99125019e1dc441985090996131c89091230f4a1254aaa8ec8929b44a40e5806d224a13a41d980cf129a201c9f788330b6e142426184c714e925361d9805b1d92019c4a689510ac2185a1d9d1250766449c242912a8aaf3fd41edca2b22450ece23b9125017e02e46f58ded2256122423d8ec9224203a4072804b081e34244c391131f064284237854f0ac2155c89486cb0c0a072c818805d07b60b5416b82d1223e44b48878655183a0ecca408a4087b74494274806d019e0f6c9f784c3098e16dc53acc252245290616a8a5b223d28d60d48b2329b528c60ae9030945706840d2907301ee4b5a3c5d4851d91129e4ac8ff481b71ed406d84a68efb358c6b087508a4b149c912409380b2024c56643a9862608548e5827f0bde3d8443782f9070a))) (q (ReplayFast.packedGroup 6 0x256c8898aa501b6447a002cec9224a428409b9129006e448400c800308ee068409d8f83000a05c209dc0e1006652143b98777258a1eec0468e23211e130c3c5400583423b2409b91290032449c892800308ee06cc83981c5123e1ee43db92b3252e4f4400281810b6e479209bc019224e449400184770bfe13a409b81a1027640c40aa8ec901ba4284a8387b90f7a4acc41e94852ad614247c190c109863794476413b826e06848928019224e000c23b81d50aa20744764819724f604ec85080051c21074601b9121092a000a09bc1372141065e2a884772256037427485ff1066213c28786830b1504de00c80372242000c09b849502e104de0e5912501c213a400c91270bfe00dc890800308ee00040aa8ec9000e14242618d071f0600cc1ed40078396001c41c40378032449c892800308ee04dc89485ff09d2428401b903102aa3b246528e130ef2068441e8135112500de27485ff0aa200dc070882310ae20e43de850903e63c8a09bd0a1026e40c40f084f9164904de09b91250032449c30580e1251504de8928285026a000c09b8ec90032449c30580e108ee065c6f58ded0f721edc3de92ab258a20f4284851109d6139c360912d224644ac20b86cb222607440ee914520e60a6c9f38c910a9e3e0c4ed95b30bb21b7c4c14285838e449400c91270342247c3db92c511023e0c0d9876b20e504de09b801900c205c200cd125000611dc2b8859f02c605648508ec92062124c890912b194a1dc440782852252010c839801911d90a166528779107a1ddc3dd80e10c0a13a4791889303e7068409a404389f21bac0ee912305a217ca00ccca50ee6202c3b8927b010e00e40e3805b01c200046f58ded00de03cc9f387df0e3a0a140e78807225213ac273912d22462a944ed8417223e0d5414c801903e600bc0298121218204d40214299881610342a94285994a1ddc3dd8039038e00041678285223e1dbc302912909f23e72142c00105b6556c0d081a51f060abca024199921e226417241358002130c2658d3d1f05000e00190a0811f132c8924003826a023c14285a10002000c8908ded224a066414c94051ab234f214cd121224a3e0c26587a509ba2f02047c13502c63b2400191210342449404789971f05023e0cc81a1036641cc0e28163011d0a165ab8135000644840cc9124826b000c890912707663b242408b570006448400081351ea2449414285f10b6e3b246528771101e25f489184f5272217e209ad1291ea2449c850800322421e9489181351d92120476e85b7269e449209ac0032242055481891250aa211e45ed400380aa065c6f58ded1136103c22884c3000641cc09a81b5005203b407c80f52062061431092a5186e1c7c5e192fc830b07342078da308e211bca4588a32246153c06584e522524f9c2dc879b252e0f8c0c284af074a0a644ad41b5833a25ca09ac19700aa226c20784510d3237ac6f691b28007065c02a889b081e114434c8deb1bda03dc14f9127000606d409a400380ee352c2079439237235542e28002853f00040cb80551136103c228869900ee03dc6a58571053e0b5431b8cf123721e9a16ac19700aa226c20784510d3237ac6f681b4853f19ec0b84197832e0b5414f817083af32943bc883d0eee204c2c386270a9e075a14fc29f0767000414242d5832e449c89282d5090e0cb60aa8ec885ab065c8939125053e0ecc89485ff024a05541968ec905aa1e921d9c9311b4a4792196d1232252350c5ee93092a190b560cb9127224a121c299854f0ad644a42ff8587104242843dc81cb1b110a9630590a0853f11dc0cb9127224a14cc000912b010e049414f8a4f1a7a3e0c22e94d9054a204c3bb94851d92125498c42a58a9e37ac6f685870b1217fc1af864922510a7e0cb8741024a44ac0438001053e0a94a768441090634f4612811b1d1e2f8214fc1252256065c8939125053e12646d290a10c160b54611832d09b90b5667b8c251d1e305c6088c3b0cf90a7e092912b08ee065c8928001087a15042198d07092a3e0c76480d7290a1de441e829f2a7256cc891912d098e142a14fc4771d9252143bb8813010e3dac89385331bd637b49fa8a0b225217fc398858c832f16a42ca819683af1e94891419988fa058c76441978a864484892853302c61e94764912308fa00e465284c5081249143b9410389963e3a058c4c70a11000e5b587a7032d00062538001225242840e591250c0a13a41d980cf0162142441c87bb03d2040c7fa90a1000602ec0d081a50f1d02c689284cb01624482081d125000244a4850860509d20ecc067803b0352040c89080b117b20232058c003224a02fc26184c721aa448a001c00101621c142db80030b99001e3dd8d88800702c400381a1076a447c000912903ae449406790a10c0a000c0f74007800e4282081c4cb17b22202003c0012252072c8928605019e07a4001c0012252072c892860509d21ed443285dc800302c41d9800321421b340009121000e3b2401c889d094e000489083b3000e3b242b98771101e0a7c85080b1224a02ec0d2856520e6448c081819905a316dc4be4007853e000485080b1017603947c18007034a06a48398ff50206339c0cc8047026a058c6d2429f800244841d9912503420a7c07480e522263e0c26588810f0620f46b5912d136a100a14fc1a10002) (q (ReplayFast.packedGroup 6 0xc7fa80d71f0600dc26a9121224a130c002907301e2000401d800f014100ee0018ff5224e14dc0208479008a013c76490c1194a1dcc4058791085e084c089403780063fd4a9a912109ea001483980d71f06449c01b8021008a12e476485b7090252c48504037aa6a448406b8f830002028c007c1a12142000c7fa9127000a41cc07881c511d64492002c0051f8e44a2002d12501ae3e0c893849b00063fd42ff80ef2142072c20b80e103d21ee43de92ab107a542c81881d9000a448426a8037112200ec25d400581c217fc0e581e90f7a20f43dc87930f6a01ec24d80031fea000423c88b31122002c007803b000a073a077c0d71f06126c8928015008a449c2ff84e900f6000c7fa8001034233dc26184d52242010429b847901de142441b92ab102a2084a85842b085e16348188407030e13cc678812d28523f42077d12501c2428200acec901ba005206bc0031fea023600490a080c7000c7fa80098352002201fc4f9082e4e9a00ad1272246000c7fa8ec9006a449424385ff09d2257c01d8015224214dc24c81d68077448c27b86c52259005689391250bfe3b2424384e900063fd401a80630ef220f428484c321aa16dc7649127224a121c0018ff5006a018c3b8927b2a1640c400a8779107a17fc2748137225500560018ff503b2155c850400980063fd401d8015007e00dc0468ec91bf60022046c08d0029010e20892c3184900fe01f801500063fd401d9125224e448c26380431d9202360008fce8087121c004403fa24a000c7fa803b007e0054850815d2062071c89280031fea261c0469129030a181489184c713f9005689280d72242265c4408ec90f021eec00a8479224e057485090310c1e3c8a00ad125224222043bd880f132e3b2426580031fea01f400a9127092e023407c87a517b6448c26e897d1772283c2eb81b9008644a200ac8810efe1e4c06b853711660054081408d81ae000c7fa803b092e156c2b09129206204ec077879b258a1e44440808d0222448426185330096230201fcec9132e44840c18009098e448c01f818589261e920c1d1251d921224895413b80063fd42a785610fc640c206dcd4b0c8500fe24984110a9e000c7fa80372b0e1584894903103aa13343cd91df258a1ddca428ec9009642842ca92c712b100de23b8001007e00dc06d403fa25211dc20887a5027630942db91250a9e000c7fa84e9007e40c423a8ebe807f11dc0018561007e35dc0258450827711dc3d2854f0002130c26a8f83027640c433d803e8277000c7fa81d5099a1e6c962813a806f11dcac38037224d060606f81e6826b36643cf946e81f3000407c8fcf01f2103c2fe912500063fd4764803501ba04d423680c909ca44ac244894f026d04ee4ac90a0826b449476480dd00063fd401a85fd000211dc249806322561ddc3bc80870f7620f409a813709ca13ac066912d05d623b209bc0870002143c82e86c3222608ec89641358bfa185c090c0031fea07840ee9031214241cc0d18f2281f317f489280031fea448430c80f9038604847648ca501ba1ddc3dd813509d244a40ee90a120e6068c0f44135a24a3b246528779107a17f407591231126130c85c8c248243070c89085fd224a000c7fa84970f4a448c03984e7098a42840ae80e113fa40c47c1805d0672068479181ed0f6e1ef41f1883d29a2143435386c1299244b207cc619224217f489290a101f23b2407591230b5e1e9207cc4970f4a28c4890912522461314273807301c217f40018ff5000201740e389fd1f0601d419c81a11e4607b43db87bd059e0f8c41e80cd29a2143427d86a7225903ae652925d0c4d01fe27c807e803300e49e840038032186400140db8cf63b22047c0011bda12548958199152100de2439124803300646f58ded01b6023c01b912100aa150c20781b511361eb407c869921a2374431092a4806f449404781631d9200dc27484e72252561c89140dba24a000c00080191a7a501406d85a30b1e150c94040db8006000400c8d3d280a058c76480db2242060c01b84e9225216bcac340db81b6000400c8d3d098601342078493036a00a407680f501ee40c4839881d0309036e0008019280a02ce6f58ded057d023e2d78002806f006400185fd026a329492e88928033000c2fe81a100323e0c0d990a120e607140479121224a03840f487b92566329401b8ec88163130c26a80eb0a11023e8ba80028033000c00c9175224100fe8928ec9090e158489340378006058c30c40198032034c85040198032449c0b181a11d92265c8924019803240c401b832d20e6000c2fe8481290a1ddc3dd908f214100de8508077003240c407a803f0342000c2fe80011bd637b401b84c3011a1e043dd81e903960724894911f0ad613e42f691d506ee0fbc09093e916da235c6724037a14201dc01f81a1000617f4000808f011a1dec3c0880f0f7607a405981cb039244a488f84f921024f64552912312b656a200cc003007e06842fe808f011a1e043dd8f2321410026a4280d11655001616780cc8007449400c9127054a00dc8908003092a449485080e1026e44a401b91210032449c00184771d9200140048f83290a04ec0b8877903c220f4515912309ce02c2004c0e1000201d4a028d3d09861354891807309ce142441b883525660f8c9e8956b0012430425685d90566) (ReplayFast.packedGroup 6 0x2c685869b13d6001c08d8ad10d6a00048c49185230640dc8be82e1124613ac29b900501ee42ac84980e11c9d001e024800b1a1627ac35a8341031233548af8007001e138c30180130cda2c6a009d13f23223ed48cb823909922cf2007c00b1a1627ac8af86b50572003c1d58253227d003e1368200800f342c4f5915f0d6a0d04000800723120ae412b9162801700ac011802928723a2c6b9400799aa342c0a089eb0c06457c35a8e8f231219b461640058b3e0e5c0a2846108ca414429580070ade1184076802b004600a41a084650092067c2a784770d6a4db410f954104ea019c0b08107000a03348e994d5059e002c08d95c1001e004c491913f18ba2d1a009c581002a406400991670a6e400200ad0af0a6e3f82009c0df038e2092007d1a12096464c8c790b722da46640e38073098a22d2005c6b519aa457c009800f001644ec12b916e801f400c7dc90131fc6003c8064013a2be1ad41d59197209e42ec8ce800f81be01cc0e38e188017002c29b913104ae45a2005c66d18c5001e0cf86f50ad249e4a43400581820774083802e80070f3c3564001a142018c7c180132242000400184c31a0e014405283d7001637b420786ad08a5000e0318f830016000c02d800e8007001c892860501c2001489181cb00e6000c0e793868007018c7c18013224201440058075000e175400180011bd637b416780152062006489682d7006a444a00cc40f114613ec90387250caa033459d85610ace2d243838151029a24e4a1281fd0651005600391250c0a03840e58019222600d4896937d00063fd400991210016005201ac0631f06004c89080511bd637b417182dd223e443c72384d9277500660018ff5002644840058007224a18140708005224613b40e58073101244b4178850d106e4aac00ad4db0a9e3f2a009c00b00c63e0c00391250c0a001489180eb001d002e00391250c0a0384002912309da000c7fa8477001644840208409098a03ac2848ec9106e125c40a9505224d002e031808f1f05001e0029123000e139c8924007800e44a401d8013225a005488f81c9000e449c8948005224601cc0018ff50002002c764803501b24f4401b877705b61eec60d80430241002e009912d002a447c00391290006000401f800b008a0b6c0468c1a8017001c8939129000a448c0018ff500ba002c81891250032448429b84c500fd02360f0816c808b005488f81c9000e449c002912300e6201c3da81ef0087182c892403780b600da009c0072252004c01dc03b2249004e00a911f05c60724002912300e6000c7fa80131d92016c01a80d9006f494c9e840138026448400391290006006624a80368027005488f82e30392001c8938005224601cc0018ff50a6e0064764801300ba002c81880451f06010c03f84c5224901fe00291230812000c7fa80410856204440b880f0f2a12ac08885b70342068c9849072808b132449b4013800a448c0398007224e005488f81c905c6006476480031fea004c0218f8301a613246fc9358808711dc3ec4013800e449c00a911f002600fe070912480270014891807303920b8c00c8ec90812000c7fa853700824ae49ac8d0f0f26205495f87b50856130c2648f83008a33dc54481a10536060445991130026391c143910e8033016c24080d924a6006200ac007224e44a4002912300063fd4000912500c603843058f8300ea2a9489680151d9200d4075848727a2257c89087710ef21b2402887c9107a444c05880a51c8e379414d910f218207d41434015800e449c892912900c63e0c01d80e10c16000403a8aa5225a078c002912309f200540668e17059e0ba4887911319021b2441d8883104e4484355840f092a27fa01dd127000611dc23c9121006f24c40b64007800e44a200ac005000224fc0f18e1712b5003e3ec8ec8800f001489189872242102489280e1098a001c23b84971d9244ac65292770ef220f433c896e800f156c07c855b09f211b4010800680133ef42f84007800600040348f3302d100160018ff5214200140048f82800b428401f91290396010c892803f09ae003c8908deb1bda00ec0d08005002a1dc46528ec923c64bca002c043224a428401f91290c0a13a407084c3000a00dc3d28509092e001c764403fa14200140018ff52b0e01fc23b849720e63b24a5885b7007d00ee85080e1225200ec30281e880ff156c0ee807e80870014021855b0086428400280031fea00dc61287a5210216dc24b907329623b22021d0a1224a038489481cb0c0a07bc01dc00f224200143dc87b5256600546528ec9092e1e9201bc4770f490056002927b0ab604ec894400f80063fd4007808d1f05003e208800509aa014400780150b52115a00ac00109aa397422c813d002a014400084d5014613d40c78680802b1354a0b400f80a2000426a80a31cba10446f6845115ae4f7a002c00301ae3e0c00a8045000a448426a84950085001600780d71f060054022803722520014839912700063fd400080a309aa1534892912108f217fc29b803b0b0e16342a7872d01f202cc3fb403b80063fd407888510f2202cc4594015806e44a424d8015224900de01b80d71f06000c7fa912709aa448429b8041224a11e4261800520e603c401d90c101de22cc3cb8819225618c421740ef80063fd4059c1a3214100ee06b8f830166))))) (q (q (q (ReplayFast.packedGroup 6 0x20d9c213066e229c50487e883635684082406ba77e124c03540edaa9a03b20d5c6650919067e58b8be083331c348f1400b873a002a0cbc3971fad06563a1838083270fec768418f8e062b2a0c4c161239d06161118cbc830702e470f414d872e4612090c743004e52a2035c693029a4efc090843b00d506063e987d51dfa0964897417d9c5e00fc99b416d97ae2d820a8c41900810536a2691f7125505062d58040827b19fc8a140858d26116a040c4a502f606ac6b6931503921f9c3f087e910f6483c96787b1235a16fc69281af0dc2146c28e828105060214040868b09e212fa09dc38710d904de3ab8ba6826730ac0dd412d8d425642090c92b2509047e1098b96823b0e1c11c800082274c449cc84028223047c0998cbd2049041e6b7810481fb27cc53740d98a2618ca01fc8fd007e1a4c06c810701fa044438594bb022600ac01094b915ea365c1e393ff2491044e01f869301b2041c07e85cb0bca4daca2693bf00ae511422840fd8d264cec07e41118e161a4c749803e820f14846bc40fd81b2516430a40f994a228dc2528a1e807f00fc30a40c7a512190a062c1670c2500fe01f80c5275600fc810901a818b078c698403fa68e4eac8ff9021018e513401f88fd03c900fe9d5902103ba031c06c934b007e47fc55280310596511434986d903c25134349870b1aea2ce48808168807f03649a580c529a600fc13e80b900f221dc07c403f8d2600fc36840f980ea006c012819d044a05f44cd896b13a6246446d83f511fd031606280c10bf5036630a80d929a616b49a391f709fa11b206cd2dd0c2a1a4c38580f9289a03f4a5d87510b921bf437d86ff02fe27c43b680d881fb03e4a2680fd09a1040e4e28ad281fb1d24385925881f31854493869301f2137c25984f521724f3207cc6930bb21b6207bc71526c103ce5d08bae81bf188c323404f87d247ea026c04d009e03f204bc70b21c901ee03d80970d2a1d0c06f93dd044d03c60fd829281af402455c820f161d025e34a809701ae1d0c06f81b1096e474c34840ef86f23732076ca812b7d03861bc90ee81af1a5426f807b012e035c6d492e281b31a5426f943d25c5035e0c8888d0e9a1bc48f440978d2a025c06c80d681bf1c3c90f40d98e860ec42e387510e1e06c206bc695012e12d403c80d701b2179c9e640d980f6025c34a84b701ae0a4c00f84b50db24dac06c846506d6274206cc209040e007c3a180d90ebe17e407388c5103a4d3206cc3c50779035e3a185cd03621bbc90f40978d2a40f434a84df0dde20a42e8807b076e1a5497180e70e9a100203dc6950792036403d8193060e035c16682c5012e306c36a40d780f61a541e487430ea250642ac80d901ae0acc26f40d7860e1bc41e489610d2a0b2480f809717cd01ee06c83c90d2a1d0c2e384b500f61d441e486f1060e0ef48e191e91c2e025c06b407b81b212dc25a85c700f60f2434a8029003a0c9c0ca83bd23d2385c1848097059a1d0ca0c8559261d036606c874307921a549da85ca81b315640d840d787921a5416482cd269a0a34a88400f801e11748dc40d58eae2dda068d1a7088e138408e40b383c63c92047c0d301aa42a2046c3d926fd01fe27180a126e6136a031c7010c7a152a02ed5b102d901069cb926500822a4c1e7806300fe311c0468aed0426023c183805c81635634866408f9682023457683870622018c624807f188e1984626408d80864e5a03fc04115264e5c03f8aed043e1ae203fcb41070e2d04031887f00822a4c9cb83a300021164122406b9eda416c9424063a7d64e5a02ecc49272e2754200840515da0f641c2839916821c6c43f83110fd9011635a918880834d7c9cb804124ca2d02020c041188e3f145e2867f00862bb4ac48c4a80834e5c0208aed00873f140ce4041a72e3f14021832b272e4994349829b178a19cc62487c1277e5134489804100ae49246858743265652249d4875b24ce17d461f404386564e5c14d804313720102021d39724ca2d041c3869310fe56341d1800080834994349870b0e3e1f04310944d0082492446c8d55125501069058493277d00ee52a8a46800b052c01d8059000a1e14232800f00820d1c0c4872929ea0dfc8ae8321044a014c0b4404180760164000834d000a153c03b807900d601d403d80871f423be48a691812126034416c814b007e40dc8c481cd01e64b4a01fc0c50186119435f403b88ca003c9838a8b018607e41538aa71cbe00ec3b186408077003c9838aa70e0635a2007c00f289a1a4c230936a801f11940074037a90242f2007cf1b020a067c8af8005001e230ca658014801f067c00780050e16507c8df88d30f3a4c441738729040a15549aa4015802a00dc78b8261221500de13782631d8500568b98eed04d2439a007c19f1e36001434d8459079e55f43109103020a457c35a88d2800b067c002859f001d001e3a78bc9186a0ffa002c005092a512a002c465002a245c00380050092352c24a9278806b2c141c38b60803312741768c72802b4d1c003c495000d004e02c8ef4801f18649aa400788ca001c0248341004a003c1e7821f1fb25504337870324625534482400f804a08946c5880d1209001e385819f009200146a586410e8e167c22e802f0c92521a002c495028a00ac014802304ea167c1a0800503121194024819f0a9e) (q (ReplayFast.packedGroup 6 0x16ac039885d109615c47a0922b139106de039885d1096243448381b712150746039885d109624cc49a892f036f175c1698f41139101ce03780731a2e46944b84141826e01bc03989af13161ebc4c2851900862c1c0d685c12766218c5d388051dbd04de4f18137008606b49d94137a802304c0db81370e1205040d68e93123601bc0368edf10061ec469a88dc828350040a08757036f50040db8c1312925004037806d1236237476f88030f6216ac69a8980836f277c1e88709297606b43a18d1907a2313c0c58395073e195a0d3c51716f503de07b819580b229ba07bc0f714de06546fa872d036e069c4444195832a4ec20dbc0f70e5a1d549aa81b7195d069e39682150cc61d54188831303a227cc5d340f794de27cc0d38c5103da29bc61d80590e5a1d544448ba718ea085407b41ed94de065440093b0834f0a6c3168a6f034e079ea8c895308e5069e0ca872d27a629bc4f983d118761cb49db8755174e0ea499741958eaa06840c38c3b00b232d48eb886b115a065415881ed05de31d20cac7550342061c61d8cb523ae21e43f5861d0e5a4d5402c829b0c5a2c1c113947b1a2a0d7c5d3810b27964e5a0b5cc3b00b21cdc51286db1171052e537896481870fac6c940b783de2d4a051c1e7160d020e20793c280a32f8c56d404ba6ca0b3200ad319079e008c00a804b00a2066c2f585e91f31014600a8591280234c49aa404b81060ffa00ac4330882147c972921b0b22293c0118603092a00540258c9503c6077c0b8816b1a8654747af833f11e61c8405193548097005424a84410a3e4b94219804b00461c3402880b723b21c84a228c96816f147c972859129b200bc0a2816a80a3009406183f31b1608aa00ac49508ca008c00a802501860f5412483f9121d00560118a4f2436118400a805108ca523428f92e51ffa11842328a4f0a3e4b941e78433284a09cc90d835f092a180c025870d00520a341e08e97271a31b48af88d280a3296c6ee8d071c2e0b0a00ad21b149e0d7c2308465291a125428f802303c6077c7af872113d6457c00a404b8b22293c01183cf0a3e1d1c3a1868f0a8e4c647d984330d0200c4533921b1f02014469e8921059a54f402540518e861a040ca81f90097125494340238046027402883cf0b2a359c8b084f90096559c23481a708d21ca428f870d23b25654987841504e9012e6b384f90b2a008c04e80510e52147c386846508ba069c5ce4023813a3cdcabb802308ca012c4f58cbe809755dc28f802308ca1c343948051013a02dc1cb8df68047008c2ca814b013a22ecaa3954f081e5364017804b02d5008e2ca814b0a3e293c34e95770a8e112401140b7804a01d431580b70e0d008e1e789bb00a2147c2a189c3081e13e4a458023034f1d0c14394888047147c38680231c1d0276028809d134a565c0a585951e6902762ca95970df62b7c0bf874300b2147c2a286810062559c02a836708d60a1c4e140558f0a49fc0344051aaee4eac028832106460dbc207802e80a30c8c190831f0e060f3c28f8adf28f2027402a80570886014411b83010b26070447b835f1e3214140d38c06813b0f3c28f869d013a264c02994cc846f147c7d9414fa71a4d5208bc32f160d03ee34a9354804700ac00e802300521ca408b94d90502053c8f88375046e08ec0b2828301f508ee2958323005201646e7824a846f00740118029046e05fc685414f822e14ac0a78323003a00a439489b70b3e118411d8285256a4c3c67d863d20520a1e30c92fe850b00a42328323291e513a11dc39704750a061cb8280850714ac19183750c5225e47054281841a08ea125c097292108ee191802b003a00a401194d92922119440e42378e1610e431e9026843f4834642420983f23b0200ac8d326220052103c20f0426284452e9501152908163f892188403084c21483330fce1fa44358a22809f451402741f3842607ca041d42d010507f61e78c4e83ef0f4490241ef8cd22d1a0f5c575099d067e25d8af4827f4e6498883fc8267109c20d4125954a100206cc0d9288a020206cc0810e5a23f4322408198a2020453789652186036203fc523155a111c34c81291b4a01fa06cd4fb0af61d4c06c848319710366a7d857d02f9020678487530eaa15c404087f319710206396932f03da1d54583805901b20424092835f041a0cdc3f3886b0236472c099872d0eaa07b4583805901b20424092835f041a0cdc3f3886b0236472c09f87e1259e1d4c2b88237174e3b7c0cf80812186120a040c9a114760204643419f947e322c4d48080827f067c6088963090504ce0fb94ed12c903662b881ef026607b42b8811b0eaa1cbc5838ba7062604fc258854d155a151c17a842101b207aa09fc1330eaa2e9c0fe820103da0d7c784813f044d08060f68755160e0c4c3a985711b1a1cb45f28c71147e32c46458ab12b3e3b9c0cf41fd8eaa1d4c65c81f5872e49c2099c571026634ea0f9c20f153904ce1cb83d1026507be6f183e503de063482282af2a2d07be6c681f683db19d462841eba7922fca0f3d315174d07860f5824b04c209547f241d78eae2d3a0dac23903690756179958083a329bc5b040a39a623cbc52d80a2837f2c6408d91ca826306fc09841cf80b226f45a841cd86220d6a0e1c19d08ee227200dc025003608920dcc61b135a084c47341b59c06) (ReplayFast.packedGroup 6 0x4b2c3998b3b02721a54079927d0bc210742e640f381620354099838b0246049c1858307070a2e2c1e68059060607c400c83ff20a64b2c4ae8b3b02721a54053873307b219d40ce85cf199a03cc1e1846519aa28f456340f3816a04cc1c583851e722d640ff80f3228e03e20ffd04306a644ca09cc3cd033a1c3c3a885c90dfa1bfc3a18139136e3d341e19049274e39820f8d24d0482080c70d41279d8a02c200cc0b1070a38543d3956d070a02c40a2867709f202c41e6874501aa04cc1c58385028a1c3c3678d750f4e38540938a4d045207fc0f8812307d22e6c124819d0cee01644ee831917160cc466a801902c609cc66690570f5228f455f4019999a199c51e8019156505161e6814507f909ce2cf84630e5504f6acd8888816304cc05b838b070a02c47a08b1e816304cc05b80d5071601641c2813d12ce2c3466a89eb0cce08e41138379016243343a7813e827b01641c2813d273254c4988885907fd04f61c280d504e61a5c113890f1b0603a40348047117a1f6434a8133016e0e2c01a8d8712d204f466a8b090e82298423f815d1e7d09ce09980b701aa0e2c1c289eb006a089c139881b06f233549f193e484e727ac1138d83121e0c2c03480470fb21c247498b15027b08e409e86670ce62fca09ec227219a3e2c7fb8e492149035609e819d006a0e14139940301a909ce09e819d04cf099c099413d807e02dc7e28889070a27ac3498059079a002c650818528c504ce0998a01027a09cc02c803f256109ce02c81331402073e5378b68835729bc7ab413d82664d5409e88fd128d04ce7e28132828b1e9c78388e8816f0e3405b413d88ee04ce0ce805915aa004c05b40fd833a2c1a05bc2811f8a0e1c1958059070a02dc3d7940301fa03545b48b47166e2d4c109813c81ab3d0438486930e7627ac74986f70dea51bc93c80c72492342c228807b15ea12d49b540b7816e0e1c02c80d481fb3f1401a40b7a8020e1c02c85b116c500d601a940104ce00d4a00805916f200d4a0080b70eaa051205bc0350c3101ce2d89348806b15c40998093016e27ac07e881b06f206ac5868a630cfe073c01a859515e2109c2bc933d00e5073e2d2859b04e62bc20d5c133012603f4140403580b2024c01a89eb06f2089c05a81cf0bae30ba07ec0b500b20e143d785b11e820efc07e88f9070e4fe205bc13300b20e144a381ab0f5e16ac2d88f41077e03f434f88f907ce119c1c380b681fb01641c2811301f906ae0d58093140109ce8a181ce826704cc2d0859b16b609cc140c387140109ce09985a10b362d6c58f413382660e345ad826d807e3eea099c26d02662802136c13304cf0e1c1c58b1e83570e1c7ca414580b20e9c5b04133816a01641c285b11e820efc09980fd08ce23e408e93f881fb051412d824d01fa44220a2d13d04ce09c413690cb1da61e7c88c4133870a1cec37a8f4100b24c1ca8f813e80170074005411f8292195a07ec38516ea44f43cf83ac816b03f464e80b51f8a2f7a07ec14501fa2aac05a8bdf11fa03da07ec1450ea6326c0fa8a6e816b02d408f8c9d0d0e04cc3d088a9245a06ac64789e915fe084c98580fd174506ae08f8c9d0d0e02d409987a1115248b40d58273041a27a44728afe84e706ac08f8c9d0d0e02d409987a1115248b41a4810515fe51a45558357050106ae099811f193a1a1c05a89e915fe06ac0828273050328e43738861188909ce08f8c9d08ee09f435441ab93d22bfc5ae811f193a1a1c05a81330f4222a4916820d261627cc5d14133823e327402c838b16b9047e9f58477192609cc647811f16ba23541cd8c8d1cda31ac0d58c0f026616ac291847082671c6405a81331889047e1398c8f192627a457f811f10fa4e143d78c6a84eb0f2c45b427388ee09cc64d86930f5e223a139c75724263232125c105030f3de47988106816b092c64e85830d0e16142be8c45191a31ac7bf83dd1e9e486c57f80130212108405a81872536008c555424b8ae250020a2c145191d02d605a8c8e828b1d5464680b5807e1aa2017c14508d200ba022c9eb079e1cec7a086f5008a101418280b51f8a0794abe855f180219e45f940b5879e10147a09265262201144f58fc50002097435a8efb1d4a19343428cd2808b1cec37c872124ca50047a083cf008a38140ae840507fe4c440ef865715c6243a022cfc528020a6c81b90ab038e01143ec81631f4238dc96a9004808b3d047e2873b0e4227ac02280b51d49092615a92ec833f4924685819e8477042ca7e8336846f0164597838715b5073e3e681ce84370d941f0821b1eca362c27088ff11b6266c4b5838f1281086e0958441046e086c11185a90a9108de5c68b3283df558417f8e8c83db199c9c5404d809a02a20e8c20f286906de57489f90112298a0a0c6f30df6141ca36811b0cbe457c3ce407395e24b8457e406d836e26fc036811b028201cc4eb4141836e01b40a0820d2a320744109891a83a326fc0dbc1d1007e06dc03641d180da1d4c4ef41b78eaa26c20d6cde32742254c9768f071af60ad44b6414194de26fa09bc3e51bc60f14783887480e7472c6ce8d1e80df083c260406d80da484c4f1406d826e05044f1940118262674a0085ab035a16cc1d187af0e1201bc036807310c61ecc40281b71dbe07440f689711a6a223446441ed8bae14641d187af2802))) (q (ReplayFast.packedGroup 6 0x2e0406ed59b1725033e3aa93ab174d02e6109816a816f0f448d981bb292613ba036c06d101102c603688b4815f30a4546827f171100de0588621015e54fc320874f0e8e00dc043870b0e4e02dc1a0845f01720db41b980cf23724d040b440cf986e0d1468540b98e9e0ffa05bc621015e49e432087270cbe118cab486bb17d61d8a057c463006e021c393870b0c42124c02c80b1092a1e1421a84452852382c05c895511e202bc1bd82f727ae077c06693452ad102c601b80870c421c2c393946f28a24a144bb84350e8e520424984950172255411e8371041500de02c8bf90c0646048c184770c5a00dc249849722fa3be420484c501ba49da01bc059016200dc5fc86032302460c71f87270c421c2c32d942f0e7e02dc8ae80750ec225aa05bc0b700b2192c24a8ef908ee00dc32d8001069a093c877863f08c638fc31080cf0d66348c476914d05ca41f47d087bf04bd033e4768beb0d7502de39f8059016200dc5fc86032302460c32d845f08c61884393945124f245f424c84c5009225aca14956906f500de05880590c421c9c32f88f1047e460c22f86210cbe2fe430180b70926125401b40b7a3022fe4310953f22fa1f2c26290611e8230a201bc6210cbe38fc385873f0932111405b803712aa02e6080816e816f01e483089d28163001402c8bf908c6117c8c180d908ee18b402c91850926125c8be8ef9097600e406e91810ea61f3a047c615154a28ba039c5290c4208a2023c4290426006410086e30dca18e499e83ae805f083c95d4019870a00bc00c8047079a4d5c00c802f00b20e14926957f0481011e00c802f00b20e1499187c706363d3200cc267016e010c00c803580e65002017c01902660e2c02c8385008e096c129824d04720d3c017808f006a0d440c0916502aa03a43cf9145061a3f141758cd52b4e11946b981d8806b0e1400c804704b60934099834f005e023c1a98253006a32b481a81550162342c07f8d728163011c12d825302660d4c01a9035070a0064126834f005e023c656823907160164ad880b11cda07942328cd481630e1401a804704b632b405c825302660d4c81a81df1c5a38ac00c824d069e00bc047823907160164ad88e6d19aa1c94234907929ad00d61c28019008e096c1268133069e00bc0478353047209641c5805905d24514a0f8925061a566493780cf01ce34347538e95016203d40ac8a1b28023354232872508d2067429280348163011c12c825b1d6202dc75189c1035202c475581c5195102c6023825b04b204cc1a98ea700b20e14702856102e5023e6c1890f21e20ba4921402f8266011c1a9824d04b60e2c05b8385005e243c8178155079e0d2c0ae9401163d00be14d8133008e0d4c1a7825304b602dc02c802f055a0acc6569165206a3e5c0aa808f2002043c6889088805f04cc023823904b60e2c02c8385079e02c40ce821d042e00bc1a888e900860d7407c8cd4805f085c10e83cf0266011c11c838b070a049c09c8cad02aa010c5e48d7319aa2dcc01791d48273049c0ef805905761cf46ee4127842e08741e78133008e0d4c129825b00b240d409380c11b163772093c133008e08e41c58385008633540ce80f988be548a058c133008e0d4c12c825304b6006405b80b1206a3a9c3cf8fc51f2902c61e78385080a02c40ef83cf00b20e1407c873b1cda377437c8e0523d103e61c280b103be016493782bb02660f3c023823904b2096c1c58cd501f234349dd40f983be01643cf84651c0a47548f48ddc816304cc05b83cf008e0d3c129825b07160e141a8818122ca05540ae82b9215a401ca008fa50382049a023c04704e242940238061070a02c40c0813304e20d444768903039203e405e80e7060a3e2c019813902a623a40e181a1034a34aa0a9c38502660e2c0238061120623b405880f9060a02ec1388351016e016468581531cda2c7a09cc7111c7503e61c2804700c223b4481827102720a6c15c80f91f1504e600c8385008e0184476890304a204cc13880b106a201641868007228a04e4a00873b1e3a158c0eccd0b02a504e61c2813307160064023806111da02c413882eb0fae04e448180fd124a45148888351016e01640ec86f50b3a457c6b98e29143507662ce915f1ae6002c93a413985d61be4ad3873b22bd03f61e288e911b20eea07cc047006601841c280b103020724099827106a24b5455e8ff7034a03d483b81d90c5e0ffa058c385008e0184476890304e2006405b805901621cec07e91370e42429407c92cb283e0aec9d940fd870a3f146e980fc81f317f4302836b227902c600c80f304cd011e0588ed502660e2c02c8385008e067423b90a501f2263c70d87a70686360c0aa816306a240cc89c83b520a641dc89e85510c021e8c60240f9808e06740588ed5070a019c1e68dff00320ffc20282e91dae0c32023c0b11daa02dc07c87d91f16011ca00815d02c640cc85295b51fed011e0588dfd1daa01641c28047017a02ec07484031792539a023c0b11daa03e43ec8f8b026602dc1c58069008e4294a578ff7024f06a44fc40f99f8a099a058c0b104ce02c400c80f3845e0672058c019016e0e147a08fc5128e0674339868516210066058819d1f8a006206ad3a71e8e12ea00cc0590032257406a80b102660e2c5c58123079a0e14093830706060c2c0f883ff20a6) (q (ReplayFast.packedGroup 6 0x1c2c387802c82fb00e4012870b0dda1ba438488e3283a1f2c7954173807200943a5807d0e161c340b990d1089d05ce03e8039004a1d2c0b990d100721c2c384870d12220a6c387815882e737541508e0882bf0fc46f7403988ee0094385874d0e961c3c37781730126036408d8e3d1cf216bc24b849302ca057c6dd8d0d1cde395c3be8d7d007232940e387770f7622746c481a31b6e366c27c8fc7001105ce0b988fd02fa067c385870f060e1c241bc80250e121c343878c85163e319c65d80190475067e3848a5882fb1c3c3858709060e0de411388fd06060a5c6e2818d0e1251da0b9c8fd26e900ee3858709007503be38587090ff5009600c8173072e00940b9870b0e1238f461d80ef060e11941b140ef8e161c24387822701dd05ce0b9870b035605cc385870919ba333433c8e3d0e1205cc66e870b199a1c3c58f82130cf205f418286f107f2377c12895bf176e1f0c66d417d82e61c240cf81c319ba19e40be41c38e161c24666419f8e1606aa0b9c70b0e1e0c1c113870902e638f46e6811b06f105ce18380250e161c3c113846502e6046c01641738e161c3c18382270e120de40be8dd902d212242428ceb02ce376a0b7ce3d1c6a122467c4025804a1c2c3848cbf02de00940b9417d8e161c2438786a482e71c2435a915f1d0905be012811b0d6a3a14718870b0e1e05bc3518ccb163a29bc04088a910e207b20b7c70920e10096183870b0e121c3c113802511c600b606b8dde804b1c2c3878307044e00b401287090b3e23f40b783791b8237646ed8c3302d905be47e8a6f0e161c244f0416b88fa395a016cf27004b00940b582e7048600b42cf874b0d19009617392e701d2007c0128069048e48e423080c282d70b9c77f824682d305a49f58bf702d205ac035817d180105ae0ce816f00322b9c5f9816903da06e443c8b370fd625140b5416f82d250040b78173180105be0b7830717fa4f145f981690cce006418383cf02de1944a7887e715ce2cdc109894510610606325813f023905fe3a2827482df05fc0c08bf70e9e1d1c0b486670cda05bc5f94181a7d605a20bfc19d02d205f4600806b17e61d1c0fe8853044e0e8c00c90ee82fb05a4a0081738eae16c45f4416fa81a30020b5c853106105a66018e2f02d22fcc6018a6f02d2300c0b581f5150d05ae04088a91876067402c8bf31ece2b9a0b4c17d180505765838151147502e62c180b881c3089c0704117a45a1d5408b41598126280a0a9c2b904f10536583930b174d043e084810e827310f426e413380b20532093c5212492342c0cf8c1f18d1043e3aa80a280d749943d789eb1f8a0674349810f00d611c2090c78507f20482035c06b0f81043e0109249297247dc6cb4107a29e455c8aa80eb1dc504069588b7881f32c1c6598ab3097a2e9a06fc43b01bd0376312949c819f4edc9b08a68802f27cc06c8016806f48b498a81090ffa0f441be94af09aa1244529401781f21a6431080cf00b20204454922d02024c2c1068647084200dc19580dd06ae09ac00b8841041e1d4c4fb8a968203033c06e80f906ae1a6400b8621010222a44208101041a191c210820f14e629c2080c037019e0cac06e80f906ae09ac00b8d85010222a49168059019e210406e80f906ae0cbc37286990e1614e42109575010222a49168059066e042419580b681f3005c0678081115221049168059020a083498580f917062e148f98421020a083498593bf170d03e60678059010222a49168105041a4c2c06e8017006e2104396827d0ea62e3c5ca91f51801037600b8037019e0cac04088a9108248b461d805901ba0414106930b07ee03e419783370dca04043a982df007e4bc2080c6e70a72108c50240f997061b9c50340dd802e00dc06780dd01f2083c07f8a7e81f3033c00b80dd041a513407c8753041e2a5c07fc17f000503e634c862101ba0834323844b084225d406780811152210461d80590dce1884385853923e6144c51688cb0e86520206ec017019e016404088a9245a4c2c1958a0d066d005e01b80cf06561884083801704d603fa00bc0cf00b20204454922d0c42041c106930b1296188408382190d36005c10680cf010222a49168c3b04ca037447780d901f24efca5c8e7b0a8612843fc40f980b20204454922d01f1005e3968037020209f431081070432033c02c8081115248b4106930b115a4cc461d8e8104ca037400b810f05f209da087c10f251a1e94018410f8fb2141a06ec6210e161c9c02c8d0301ba1c1a080c037019e0cac1358621020e03fe02c8081115248b410680f9a6163aa206ec705061e267c2a54037872e00da067c0cf276e09b4067c19d072200da05cc58500810206396808126aa02043a98c3b00b251149d5885f0ece1cda040c0b90102166c30c80b981021d5439689b313d62ad407b89e1017215c41cb80cf000a39da067c397056222940d840b98e5a1d5461d805913d62ad407b89e113e602e439b8713195e5134974932f04fe0e5c8a640818eaa30ec02c80cf18ea1c540408736819f07d402c8c3b019e036439b8715154603745c58af881bb08540b540cf807e31e438a87371de615f4acd8bf281731d5461d8059174e02e456e819d019e1cdc38a8713173211945d640cf833a0ac45cc857701b902e63aa8ba70ea62ed401f8bab0172033c5cc857d0aee) (ReplayFast.packedGroup 6 0x1cd4593403182964eac047809314de026c0ce8031178e1cd405a8a6f03561a5430a85d523fe4b8c24d88d118ad026ea22814a81270034047809b07a200c40ce822703561a543a8875b01ae1d92047c031033a0562018ca6f0e5a00c44f0404b801a0f3c34e804b1bc246dc04f81bd2016524c11594cc806300c45378f57001a331c7b483cf060e1a5ca5d86b7111a34c405a8183022a4b2c04785e10dba3082018c00d079e019c537816916d2331c1c48f57060e1a5ca5d80b501620d7c6109153041a1294049819900621e2453381e48163003434b83cf297602d4524804b143a2eac477817b2aae363c0b3861881272da45248c5718420e242c18a1880cf06745378b0e805b10940164061801a20fa02dc50302d1015e2138168809700346a040498442086434d81990d1e051a01dc67f02d100e6214882b075d00b6acd8168804b04acacf40218d263c6c5fc843f0ce2138a006c021007200ec2b881610c320094006874b0daa00b438587090e1a012465f8465187219e40af4049804a00343a586d500761d34384870d1d0a38ac737877d0d9204342a78c38805b05a401d8025001a1c2c384874b0daa00b41b18e5708f239ba01dc025001a1d2c36a80570e1239e43858cbf004a00347128e7900421bb4374865f0682098c6ed4025804a018401080390e961d340b0816702b61df473c8d7d127a39fa012c02100721d2c033870b0e1e089c0b0800d0682016c01287090e1a1b647208b0b09f6125402486031bc200ec0858d4904ae3542024c061001a1d2c385870f00ce0084113874d009233ec02584db012633da030c02100721d2c3a680670e161c3c113804919f60034025815b01ca56541a0805b0dd21bc4552838300c1024e0338021009200e467d81fb0e961d34385870f044e05840dd800d0096039498795950de21bbc2e594c9019a0bdc14e4067807200840b3806700b60094010870b0e121c343878093016212546ef8e570a6e0d6457840b19cf2024e033805b004a008424a8093021a153c0588991018902c6006874b0db21c2438685370162318c6e486cb1bb103160068df104ae3872058c70b0e121c3429b863118a9024e006874b0db21c2c3848e251bb639a472a86cb0c623322033c039004200343a6874b02c235146a882630ef9016e010800d0e9a1d2c033805b0fb20b32033d2610041016e01087d9004200e40b0816702d200943a687090e1a070402d8067012636846908ddb03522b140864093804a1c2c384870f06f1019e0068d451aa20a8c008405b82d2008438587090e1a1c3c55b8a990da6109c5898d56804b009402d8061072e00e2030c02100ce00343a689c70249016e08d805b02d2018401c802102ce39e2030c57d0219016e01c80210e1a016c0b4816702c2357430c80b880b70094010800d0e9a019c02d80870249016e01c80c50e9a1d2c3be405780c200e2012c0390042015c012816701260084386816900c202e40b08d5c804b016c010874d021207043ec80390042059c23b805b0212068402b870d001a1c2c01280b11c4a36d473a8e6901c6072c2748ced008207a43de883d0a1210a4653405b807200840b38039018a016c02b870d0e1e009404980b11cd233b40208ebd160d02c638685370fdd024e062870d00421ba43778d5d02b626dc62840258e1a024c6d88041016200946ab40c582c20082058c4950041024e006870b0e9638947348ced0db239e43658c3b14de328a02dc0570e1a00e41c280210e1605a405c806100b62c4c72a406182ce008202dc70d01721c2c3878e6919da11ec020842702b9015e01c80c5004100e60068a5e805b0084385870d16250086010800d1f9900962bb810c80430084016803904de0092016c00d0042379c0168e2a807333bc0168d0c804b09546fe4021801a1c2c3848025197e399c6868e2b01260034385874d0e961c3c0fc8020804b018401c870b0e1e196c6868e6f1d0a016c00c82611c7a377c513805704124d0c0128e571a6e39346be84cb03a602c2049c2611bbd018601c800d1c5500e6006870b0e9a1d2c38780611c42024c0fc80570412089c70e84e31a5200e45ea4093801a018467a82691b91015e02b899880c309bc682800d0e161d343a5870f04c633ac0fc89990412089c02b84e319be2f5467f8039aa7a132c61d80ee805b003412e825719e90096006870b0e9a1d2c38781f906d254f4010cbd5044d0036006802d007205a4385870906c60c1c08d8cd6801b00e4012800d0742018401c80250dda1ba404993271a1a00848e24093801a00e40128e44801b018401c80250e161c2400688e31a1a03a4034802108e1003603080390e161bb437487090e1e197c0068d0d06c6046c183822706f233aa006c0e900d200840064061804a00e43d2874b00c205cc86840618126009401c87a500c200b40b4870b0e121c3422784550b6a17f40758363060e2a3a075ce631cde03ac72b4093804a00e43d2870b0e121c34261844f01260c1c1b18e631cde131472b40938e1a009401c870902d2018438584c3089e11542da870f044e05ac03e8abb06f2024c1af816f0e9a4a3c0e0402d8e161c3c14d8227005905ce48a84da805b00b414d816b807205a40b98e6f1a6e1f64686891502d505ce01c81690e161c24387811b06f234846ec87d9258100b614d817302fa)))) (q (q (ReplayFast.packedGroup 6 0x342c3cc4049802e000c0188699007e046c00c872d0ea62a0c83880c5176a01247ca8413005e15c406c8d9122d501260ce808b00b9005e00180ff0061000e01880170e86000c030401780620414106803f016a018447d8017009202547dd8031004e23ec018803f02360064396875320e24d8c04d8b770a2e05a445084650c3e38c204ac1050092006408d80d9004e23ec01f8412802f00c403088fb016a0414106803f010222a44438095002e14bc04e8b1d1632272c58a409d816a0204454885b245a0064985875319b215745da940923590256018810500c20834018809d010222a491688fb007e006439680270ea63e549b1931714ad018601881050c3216bc0ce92490129017634c907f087e138c05086150176165c280404b804a02b2018c0ef0236012c030803100ba2924074859701a501760258c568063018401880d90236020445488410032012c5248c5718f21b9c47a8bef161d00c60308019023603640258b4d0e6e22a442080311492315c63c86e711ea2c3c0848965073a002c46785af00b903a60258169033a03a458740efa88a034a074c019083101860258f57009601845d583d101a6009c07480b501de0204454885b1082186430a85710baa4ab404088a9245a00640258ab918ae51ec6fa8b0e81d30f4406980ef0e8603f408680191ed2062c501819d07220f7c2f2902c80c3018407480ef003209e40d68a0281df034c47e803081a71cb402589e0815721841af4099804201ea045c2230691012e0ca80ab0cea29bc61d8081115221c404c808b06be0834025408b94de02044548871187602ac04583d701a6045c31d8421026206fc74c810901de0b040e04117841a03ba069c08b01a61bf4ac580aa81df026413c40d394de02ac33a8099015609e40778c3b010222a4438820d0c7610842128169117e18d43718116809748b402540ab94de034c0558081115221c461d809901161cb4077897f041a0d7c07bc02726a903be05580990a5d034e8cd80ab93d6022a04cc0990e8a02aa04cca6f010222a4916809901a6084c98540d38132084c5378c3b010222a443891cb176102ae09d808a813302640458a6f0d3a02ac8ee8392815729bc61d8081115221c4045809907a6545410691cb261a0f4ca8a88011cd60674218934c813329bc04088ad1876022c34e8b19013220bc7dd4099879e022a049c9fb15ba4cd457c408b81162b040458a6f010222a44388c3b0c5a03dc049819d2a32050c1068dcb0c76108466780b902aa4f02049ca6f011630ec02c808111523d9c58c408b94de02044548871187618b48e5820d2a32035a03fc5cb0169012e7aa81be807b024c0b44033884605a2013c3d12426511447e8027009600cc4888019006209e41cb926d0cba054c15d80ee8067009c47e94450096113c0ce92130bfa0a6c1e881a102b20d8c8578e59015603343db92c500fe52bc7d380d3011600f401990fb03123c1203fce590fb201fc15e8f0521f609848b3402791fa1a6c0018895018a07bc04c815b004e186404ac59b0129056e02c839700a9056608682fd0fb21e1a0a8ce652475052e3f4884711fa07ac0b44147869a00640da8cd4809713fc0254145873a051209dc69d019904e610a8336816f0f840ce400d801a02da039c00d00e504ce006864e824b00348d94115801a3222086c00d0d6d03f60068a1c81f70034a6b40ef801a4b42075c00d186d03a600693fe819f003459c40cd801a478a03fc00d057d01c600691d880a300343a84025804a169ca004025ab3603ec2d4959b28ca0094028807f14de2782028c0cd2b3e04aca3281092b36564c05a8a4f00e22c1c4fc8adb15ee014499a88630f6606bc03e8b2126a901c60749593087a567c06784db0936033409585a90a8a144c08480b500e203ac2dd885d0fca0cdc86e823681d7566cac98a4f078503a6a3285a900fd039658f8313176d033e21e85a90a8a1bf40cc40cdab3603ec062c00d207902e618b89532a320e4414593d6804b16a421e941100fe009405c82270a8a567c48080c5019a082c6118139280a27b405e87c527420a52066c523023253644ab917a818b02e406285a9087a504403f802500b2293c3918cbf072e038406c8132818b16a43f940b9887a240434e8c2309b502c600691b3013501fe7e0807e815b111cabb87a523f1027e99180ad2a7a090411280bd079e285a01bc07b1ded004e0188105013e061c018809f00f6004c0ce816907a2041434c811b0e5a1d4c7ca936317da0df42e491fd236a210c2c18bb50dfe27c439b80371151027e0188105023601ec009819d0e5a027c0d88b0324d615c40848b6f0e6e22a491687531f2a127c5bb409f823601ec009819d02d2026e39688e1082501ee009819d00621cb40b4803f00f609f408d80938e5a1d5444481512761023e39b875513dd01ee01889eb0d260674843807b0c4251349df811b0036342c11681f9026a141c09791c10cb21b4203dc03113d6067429f801b1a1601ec38093511a9501ee018869313d6067429f80f1023608345b7803f002605a409a85070db20be403d80fd019e16145d38b0716c62ad409d8cb480f700349dd4067aa9a231a009c19d002500c604d803114de05a403380b92a4e2f1a033c031033a29bc049808f00ce073c38b8389035601ec04f87eb115e046c39b409f8712) (q (ReplayFast.packedGroup 6 0x6e4025406580ca009e0138c96819b038c06640a591fa046c0b480a30d3603bc35a8e870199028e0528cbf014604ec07786b51d0d029604d815d0146046c05286750032001c867853c814b057465f80a30032001c052853d01de1ad41ce9188814b011c9b140a381de00640518cbf014a012c1e6839d028d02964678391231222ac4f240a3800e057408d861b197e035c00c80a31f0e186c49d80a38146029458e40b38102128a052c215117204e2040cdd70112026a017c03d02160202003c8fd288a484c00380a5021600bc9b140a5833a484c0178f94800f001c909802f094502460cf819a805f484c01f815d0076186400c819d242627ac01f80d701c2166c2b88007033a484ca2289eb024e00fc0ae8397020600bc02b808e805f081431d8af327262be2003c615021252bc00380e7058e02fc05e861907a206ec2cd841f0165001e08480910c320f440dd94af288a029490985af02ea009c1e887d9020e001c1fc859b083e009c7b4819d0baa00bc0d180d9007a012402585bd20b22172017c061033a2a0401e8049005e0262083d3052b5609ec3ba87890d120182052c61916aa059c909809107a204240dd94af0c32009c1e88401061a0774a0f946105d60b9ca188b550bfa23f42cd839d116202940d881a1022a1bd43958061263e4cfc924945106c6035c42a8106822b009ca0f8132814b07740d8819081230f4408494af0c2a014420282c71ed218640528091154a4852052c3d1021252bc01381bb0c2a014416381ad01fa029405f81c30ae2077401f8115032205742cc81b083870f4408494af004e06ec30a8051080a0b1c0d680fd014a0e5c52d41ad83ba00fc3a39241260a56ac59487dd127e1b52028c3d1037607747b4920309fa4c841e881bb0c3215c40ee8f692406068c185803f004e52bc07e80a5003a06b408a85b102b9001e202805101ce0af400341c182ba084c29e80d6837f05a401d8b648223024c2eb8094805b2bac01f815d005a04420b4c67302d106f62438168836f122c0b441b58afe05a20d8c5b70bf506be2db91bc835b16dc91f40b58b9a02d20d5c5d1016906a62e980b48347179405a41a18b8e02d20cfc5e3016906460c880b48333149c05a40e38e8602d2036c0e300d9065600c9068831f00643e1402f803200ba0c5c01910d9062600c93da830f0064a3d415386c2054a0c2c5f91fb617da036c4eb00d9060e836951482fb06741354145833a3d8c0a28463150105ee72e81c081170c4c188808a82e708549d1813908421f9c9a684a900fa2764155416fa73652b431c88490dc64eb20b6c09b007a011c047416b8d621b420afc0990f8600f2082c5d5239a0412001c00316cd051e001814682bb000c66640e58006039207cc00301f1056e0018e3282b3000c67440e180060382057c003015d055600181b682a7000c10d414d80062d62081c003020504de001821e8263000c0b6412780061b4a08dc00319a9045e001859c8223000c216410f80062e92086c0031221041600183c281ff000cadd40ef8006457a074c00328ed0366001828e81a7000c8e440d1800625aa05dc003123102de0018b508163000c56d40ad80062d12055c0031531028e0018ac28143000c47f409d8006337204dc003186102660018bb6812b000c6424093800632ea047c00318cd022e0018b2e810b000c53640818006296203dc00314c501960018d6517da3332030c00319b5012e0018b788093000c563403d80062c7a01bc521016900c601f8888805705543fa40178056061482440139e8e02d2006c4370216279a001c019006e00c4006803d016e092c1068003010222a49168013002d00f601b89f300061cb464b803d001a012401b8081115248b400180310032012c087852c80970034018804b024d0126009803d000600dc04088a9245a00c400c8049020a083400b4049800602d401b80811152216c916800d0062006455688610bbe042410680a3066e024a01ec675001900de001872d192e00c40068037004a0414001872d007a02dc00d808526a900f6018800d006e0094082803d0882000c02489051e5249e4031805d888249e4029811100c90126018800d006e110448083c50062003401b8025020a11040018f2924f2063c031403d8062003401b80030e5a53ac9aa400d80061cb49aa8031007a0034001807b277e1084232811b00321cb406c808f11521d549cb884123e631d201ec03d001a000c018872d192e1cb49aa807b01322634882403d802600340018031020a4c1c79489eb25d21d545d38caf02361cb455a92b117a64cba009c0030e5a4d548628030801b000c39693550062046c00c8693001a0e4471f8d74801b0204454922d00060064006801328f627cc5344013801a00c44f58003023600640098049004200f2024c081115248b400c8105041a04dc00bc7550299004e4f58081115248b400c872d04fa27cc4268105041a4c2c53e400da76e000e5c588fd000600c40248f792756012400b800300621a6406c805d0026049406283d1001a06241128f450f1a524c697405d809201847b4805c80c3005c01880030d3200fc0b4804901a2046c00c8d0b112e1bec058405d8e5a00c401f801701023e5400188a9245a1a6402480191ab6083419b81090019012600b8003006201240558025088e2ab4270819d00a6) (ReplayFast.packedGroup 6 0x3c862809c801f0014000809d13d6003c880803f272e3adc00c92e901d23fe2007c00f000a0834000809d13d60f44113803f28ba018420282f9142600640c590e301f1003e04e8001006202740008ad9000b00040028889000a02744f5800f041e284a007c019013a373c007801307a203f2009c09d001e1a540028019000227ac9cb93d31d6e3fac1798f73018a426c0d2906b252243b43038092801f001400c8001013a27ac0078a13272e1eac9e98eb701122472007c0191b9e0274298809d000a1eac9cb83d1003227ac0ae80470852042420290e9061605ea005c001004500169d58061000a000404e803f038200640038feb1b9e002c57c851513d601ec0ae8b7b15d61a5406280b1022e013486982f924ae100a005c001013a00fc0e089eb02ba001c00c804700c24e8c0058421151e1a5409287588017000404e803f0032001c0ae817302d90016000809d007e070400c80071fd627ac0ae8af3015604e43f384a900c205cc9d18c0921d60014265890917e900164f581d5029a3dca000c09d073a2e2c000819d13d654646508f4d063a05741878005026e002c22f875c80170f3408d81470cce02b405b80850422194a000c09d073a2e2c73e83cd0026003c1e68013153e067423180190002002c4f5867725d203a400c914b229a097424b8eda801706744f580131942005c1e68005026e08340ac815b0016051c8dc846302ba0ffc1ec8677021e0c540308151247618749cb87ff0a6a21ca009c20d000a0f340ce89eb00b2050c4a98739002e004c0ad880121062f2c3fb815d2a6e39f49768f6300020f9439980c300be043c2318061023609fc33391491f1a41ec43485ef0c1202240bb806c802700140a181090e7206744f5804900822ad463a80130a2a0574a9b8e7d005614ea024d395000a050c0848739033a27ac02480950026371c0ae95371cfa00ae42283ed10d6269c08d80b908c6480c0154013833a27ac39c8017079a060a007c147009500164f58003033a002c009800f000a2572009c19d13d6000c0f388c7002611743ae401393d6000c0f388c7033a167c00583cd2092004c38286ff0df20cec07d8498802706741e681231ae62f2c084859f00aa03240a483ff02e2076c0f1849500ce004c0cc86030351019e4f59049041a057403080d509ba4e5c0d387aa80ab0f344f581e70006195a029c00702964c52027c0cd0a2e4a147b6820d08424a72026c12d0cd500e6037818680673c640d5402f93d602949aa401d8356516405a4003a84e000c00e869501890076001802f032e0074048809b000e00fc0ae80150066011c0554033800e057400a821500660c44056842902dd00ce0ae8215000e00540478429066a4e6c3f48847007100be01780150e8a007400183c506564e5ca0c815d01ae008c02a87e70fd221ac42380390f5500be3a28003078a03f2016c1b500320ada010c02102ba0364232811a800702744f9801d0e8a0f14001804900321b0402584a300c2127c3f3886b0d8228a4363808106fa0572014c03309a5000e00e8015000e1d5c0014023805e023a00ec023063202ec016801d00521a544d1816b1ffe3b3c78380ec805301340a2401d805a008c1e3831901761d149aa8091009e3b3c445802900e60074aac402d80460f1c3a2802d26aa128c0518019000e0df4040804d002203bc35a8ecf067e3e8a016c023002a014c5c5815d00c2046c4f983c70e8a4e5c50993d3020e199c4d3886f10f2219c3ed80fd0f56022421493c705521a240164053878e516a016c11b1442012a011c745002a01ec4fd8af3078a3e54444800701fa0244575802d295a21144168053277100569c6802302ba005401d938d00460574033881f2aee170c2108109288a22249aa80750d2a031431d80e5273d01d64449355042a01c64f58a1280cf008c00a85c3010655da029c4a500c1008e2ca8d7700ce4e3408c9577087601c401189290ff1008e28f938d002a019c029921b0bbe55dc038863f0256008c98d908700ea07943ad80bd017e025c35e811b01de05a40598fb480eb019cabb863f0256147c9c680152436177c038908726824c6c2ca8141012e046c0b480b31d2a3ec40de8fae80e3366400a85df2aee019c31f80c5003218f409a802308760484038868c80cf036c03a80150b2a27ac28f869301be5134a6286f90046031403394d923c2032cac68295284101d690d812910c203d49c6806100f218946a5807700e901e60609577087604a428f807900ee15b41194079a71a0184060812910c203d428f80750ada505203ad57708764e3428f8f811a4e01e406888df0356129403a80a10d360f3c4904075810e01d40448faa818304a406040dba71a1842060c02301821d3c1ae80f501b503060ab8023023d01c6011851f0e4a04bc0758071067a0ca2014c029064a47bc0fd902b2ab1005600a80c10206054c6bf94f701ba4092081c4650205041e1088a12820719d49c6811b0046057406c813c8183053c2c8861880ab006419b4023aaee165401193ab1ace13e490d81972b5a0e5c2ef8441089a10eca2c805501820612011c81f0e46008a02ac05900aa0a22011c197004655dc2ca84210c322224509815d00b20854072921d00c1039e214815c815f129405740e18032083c19b936328821f82013c027031902ee6c580ba81b3))) (q (ReplayFast.packedGroup 5 0x35c0ae80710f56222400c80610126438c0c3831304fe1f9c90e803910f6132468d400b800a1a4c00089eb289a53ac00a817d01e2000c13e93bf125a1884063809f1a16470436880c50dee1ac4a0b803302221da40084005805e00140018001002a002c00780132492006c02e84708027002c0028001204a005434980df08e1004600b80611f2202bc7d4400f8022000c002800b00021a4c0098441089a421ca3786250d5e0a4c84680690db2243c0c9800e8023002c002800100061a4c0098441089a52949ad8135018a003e005800500021a4c0078013088209f436c85070002123c34994b9007e004401b801d019e3532008c0610002005400840138002512c0319278802306bc0888769232a02bc8ad400f82360004349906f02d1002e3088000800f00dc03f4005800a000c08d815d01b200f2002c05900060574030800513e6057a002c6670235000e33a8001800a000c7c38000800b000436080f28007000c50a80008007002c00080d3000e02641e2800301360df40ae80610c3a0652001c0010d824d8c007800b0132000c04a85151bae0014251800711fa03fc02d853b288e00a2007c00b0002034c003832b0d82029409d816d26c6057400c869b009d002e00c8001000a0cac360808f26aa128c0118053012a066c2ea90a7033d001600086c101ee000436093551bae001c00c820f05f60cdc3f384a903a20aac03e956101d205d400086c126aa001c032819100c2038404d40018022003c0008027000a0e5c045809d13d6284c0c487e1259e0184013808b0132062c046923a8003003c0028001013a27ac0058109072e0594880801114264e5c00995810f56005c1078f5d1efa011c306815d294e513412281311edd0046000800f1111002e000800f1dd6002c0088013813a001434a801f01c6004a00fc09d0002003c444939713d600141c28101012600b4a7f8021012900461cb8004801700ac0058001013a27ac0078005070a222400b801f00220f145448d5f263610041ec83e5026e04040e6823103c100ae005809d13d6000c00fc00f013a27ac50993970f56005c008892d1abe02a4053931b003e02f41488d811c1a039a00bca1327a602243d5400f813a00fc00089eb000a089c06b8007001e0f4400b80fd0c3205946a34017801e027401f800113d6089c06b8007002e52bc5448e9b1fe2001c1378fe900a2185200bd28f0009003e47e809d007e00044f58005044e035c003800f0d2a4a3c6a3801381fa033ca99400f813a00fc00089eb000a089c06b815d000e0e14086844f1fda56040b081651eee3aec87b814d02aa06dc0d94005800202744f58005044e) (q (ReplayFast.packedGroup 4 0x1400487e9108e371c9af40098002002c006800300d60064008800f078a04fc00980110012001c5bb80192a5e0052007c007262a127c596400d8002003490980091486000c3ab800100d6003a00ac11d14950036000800300d60014909800d000d004e008800518b2001c0c08b42801b042c9af4003800200649098fc50f5e00440048007000a005493280450006004c0b481bf18f629146298bbb193d000e00080070032484c3d78003000a083c0bc81f3086e0034a7f8207128a29aa006c007000600140064015800200647e280070076084c009c0010006011411390ee80233d04000400f8012001c0028c650216295a004c00100120064022400980020024005d265000100261e88009242606345e64009800249940fb89eb00d63d049cc8003044e243c00083d103ee499400594010fb2058c11a896902fe195a003c001000e000c004806b161d001e004800b001e27ac0008057000e50042b8800315f247cc422886b14ca015c01d8988801f00140018af280173f1400040098002000c01a40078f5e0002002d4030001000e0218001800251149aa800500060004003923d004a4f2c030815d007622240c78098800f00044f58003002a002c06b8227001e018408287ab0c06001c3b4803709f20022003c9ab000d003e4f580030016) (ReplayFast.packedGroup 2 0x41d1800124261ebc001800b000a001c0078b4a800f0004002800b242600245b140058002004c0068019000a484c3d78011000e50042b8811d18f600240208995093d004e00580110225003e00087af00d6075a004c75700020034001806b2426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41507 : (runProg 6 (evenMask 217) (s41507,get4 s41507 0) p41507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s41507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R Z7126 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z5706 u63 63) u127 127),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2461,Z6448,Z2461,Z2461⟩⟩,⟨⟨Z262,Z3789,Z7337,Z262⟩,⟨Z1038,Z5249,Z1038,Z1038⟩,⟨Z1833,Z5814,Z1833,Z1833⟩,⟨Z2683,(R Z6704 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4251 u63 63) u127 127),(R Z7555 u116 116),(R u65 Z428 65)⟩,⟨Z1212,Z5397,Z1212,Z1212⟩,⟨Z2041,Z6000,Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z6858 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R (R Z4587 u63 63) u127 127),(R Z7757 u116 116),Z621⟩,⟨Z1392,(R (R Z5531 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2254,Z6232,Z2254,Z2254⟩,⟨Z3376,(R Z6957 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,Z7187,(R u65 Z23 65)⟩,⟨Z909,(R (R Z5011 u63 63) u127 127),Z909,Z909⟩,⟨Z1712,(R (R Z5742 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6514 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3840,(R Z7413 u80 80),Z294⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨Z1876,(R Z5839 u117 117),Z1876,Z1876⟩,⟨Z2825,Z6737,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z477 76),Z4316,Z7589,(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),Z5419,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z6888,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4649,(R Z7851 u116 116),Z652⟩,⟨(R u76 Z1436 76),Z5564,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2278 76),(R Z6294 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3428,(R Z6999 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7278 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5040,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1752,Z5765,Z1752,Z1752⟩,⟨(R Z2607 u116 116),Z6568,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4068,Z7491,(R u71 Z324 71)⟩,⟨Z1121,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1121,Z1121⟩,⟨(R Z1923 u117 117),Z5855,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,(R Z6804 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4408 u117 117),Z7633,Z519⟩,⟨Z1331,Z5466,Z1331,Z1331⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R (R Z3123 u116 116) u128 128),Z6914,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4692 u63 63) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1498,(R (R Z5662 u63 63) u127 127),Z1498,Z1498⟩,⟨(R (R Z2320 u46 46) u61 61),Z6350,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7303 u80 80),Z141⟩,⟨(R u20 Z982 20),Z5203,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 Z1796 99),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2667,Z6664,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z343 7),Z4192,Z7513,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5356,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u110 110),Z5956,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),(R Z6824 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4524,(R Z7695 u116 116),(R u76 Z586 76)⟩,⟨Z1366,Z5492,Z1366,Z1366⟩,⟨(R u99 Z2224 99),(R Z6162 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3321,(R Z6934 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4728 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5687,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),(R Z6396 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,(R (R Z7080 u80 80) u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7150 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4976,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2471 64),Z6462,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z267,Z3805,(R Z7351 u116 116),Z267⟩,⟨Z1047,(R Z5264 u117 117),Z1047,Z1047⟩,⟨Z1837,(R Z5819 u117 117),Z1837,Z1837⟩,⟨Z2735,Z6713,Z2735,Z2735⟩⟩,⟨⟨Z440,Z4272,(R Z7564 u116 116),Z440⟩,⟨Z1224,Z5403,Z1224,Z1224⟩,⟨Z2052,Z6016,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4620 u63 63) u127 127),(R Z7768 u116 116),Z628⟩,⟨Z1398,Z5540,Z1398,Z1398⟩,⟨(R Z2266 u12 12),Z6244,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7203,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5019,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1729,(R Z5748 u117 117),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6524,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,Z3859,(R (R Z7442 u80 80) u116 116),Z298⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1888,(R Z5843 u117 117),Z1888,Z1888⟩,⟨Z2837,(R Z6764 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z481 76),Z4344,Z7594,(R u76 Z481 76)⟩,⟨Z1282,Z5426,Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z6058,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6892,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z663,Z4661,Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5575,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2283 76),(R Z6308 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3445,Z7024,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R (R Z7285 u104 104) u116 116),(R u65 Z64 65)⟩,⟨(R Z969 u67 67),(R (R Z5046 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z6588,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4087,(R Z7496 u104 104),(R u71 Z331 71)⟩,⟨Z1126,Z5318,Z1126,Z1126⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨Z2888,Z6808,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4419 u63 63) u127 127),(R Z7647 u104 104),(R u76 Z526 76)⟩,⟨Z1339,Z5473,Z1339,Z1339⟩,⟨Z2186,Z6118,Z2186,Z2186⟩,⟨(R u126 Z3199 126),Z6919,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4707 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),Z5667,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,Z6358,Z2339,Z2339⟩,⟨Z3517,(R Z7063 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3756,Z7309,(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z986 20),Z5214,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u99 Z1805 99),Z5794,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2671,(R Z6674 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z366 71),Z4211,Z7523,(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5371,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5972 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6835,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4543,Z7711,(R (R u76 Z593 76) u80 80)⟩,⟨Z1375,(R (R Z5498 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u99 Z2232 99),(R Z6176 u80 80),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3326,(R Z6940 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z780 u12 12),Z4922,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u96 Z1582 96),(R (R Z5692 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2432,Z6408,Z2432,Z2432⟩,⟨Z3569,Z7084,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R (R Z7165 u104 104) u116 116),(R u1 Z13 1)⟩,⟨(R u20 Z877 20),Z4995,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1692 65),Z5732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6480,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z284,Z3820,Z7359,Z284⟩,⟨Z1070,Z5268,Z1070,Z1070⟩,⟨(R Z1843 u35 35),(R Z5828 u117 117),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6725,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),Z4288,(R Z7576 u116 116),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),Z5409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,Z6028,Z2056,Z2056⟩,⟨Z3018,(R Z6877 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z635,Z4632,(R Z7817 u116 116),Z635⟩,⟨(R u96 Z1421 96),Z5549,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2270,Z6260,Z2270,Z2270⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3679,Z7217,Z35⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨Z1739,(R (R Z5752 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2576,Z6536,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z3866,(R (R Z7477 u80 80) u116 116),(R u7 Z314 7)⟩,⟨Z1106,Z5295,Z1106,Z1106⟩,⟨Z1897,(R Z5847 u117 117),Z1897,Z1897⟩,⟨Z2857,(R (R Z6791 u80 80) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z485,Z4380,Z7611,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5430 u63 63) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨(R u64 Z3088 64),Z6897,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4671 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1481,Z1481⟩,⟨(R u76 Z2287 76),(R (R Z6330 u80 80) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3456,(R Z7032 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7293 u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z5052 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1760,(R (R Z5773 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2635,Z6600,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),Z4100,Z7501,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5324,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5866,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6814,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z538,Z4485,(R Z7673 u104 104),Z538⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨Z2196,Z6126,Z2196,Z2196⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6923,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4715 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5671 u63 63) u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2346 u110 110),Z6366,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3524,(R Z7068 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,Z7320,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z990 20),Z5225,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5799,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u20 Z2675 20),(R (R Z6684 u104 104) u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z392 1),Z4231,(R Z7537 u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5380,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z5980,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6840,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4555,(R Z7730 u116 116),(R (R u76 Z597 76) u80 80)⟩,⟨Z1381,(R Z5504 u117 117),Z1381,Z1381⟩,⟨Z2242,Z6192,Z2242,Z2242⟩,⟨Z3351,Z6947,Z3351,Z3351⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4935,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1591,Z5696,Z1591,Z1591⟩,⟨(R Z2448 u127 127),Z6418,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3575,(R Z7093 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7172 u116 116),(R u1 Z18 1)⟩,⟨Z897,Z5004,Z897,Z897⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5737 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6496,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z290,Z3830,(R Z7399 u80 80),Z290⟩,⟨(R Z1075 u117 117),Z5275,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z2815 126),(R Z6733 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4308,Z7585,(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,Z4640,(R (R Z7844 u104 104) u116 116),Z647⟩,⟨(R u96 Z1427 96),(R (R Z5558 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2274,Z6284,Z2274,Z2274⟩,⟨Z3422,Z6993,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R Z7263 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R (R Z5035 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1744,Z5758,Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6556,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3898,(R (R Z7486 u80 80) u116 116),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5302 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1919,(R (R Z5851 u63 63) u127 127),Z1919,Z1919⟩,⟨(R Z2874 u117 117),Z6797,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z514 u12 12),Z4396,(R Z7628 u116 116),(R Z514 u12 12)⟩,⟨Z1315,Z5456,Z1315,Z1315⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6096 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6901,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4683,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1490,Z5656,Z1490,Z1490⟩,⟨Z2310,(R Z6340 u80 80),Z2310,Z2310⟩,⟨Z3471,Z7052,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3733,(R Z7298 u80 80),Z87⟩,⟨(R u20 Z978 20),(R (R Z5056 u63 63) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1764,Z5780,Z1764,Z1764⟩,⟨(R u99 Z2656 99),(R Z6624 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z339 7),Z4112,(R Z7507 u104 104),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5337,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1969,Z1969⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6818,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4503,Z7682,(R u76 Z576 76)⟩,⟨Z1362,Z5485,Z1362,Z1362⟩,⟨Z2219,Z6146,Z2219,Z2219⟩,⟨Z3317,Z6928,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨Z2412,(R Z6382 u104 104),Z2412,Z2412⟩,⟨Z3533,(R Z7073 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,Z7332,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5231 u117 117),Z1023,Z1023⟩,⟨Z1829,(R (R Z5806 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u20 Z2679 20),(R Z6694 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u117 117),Z7543,(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5389 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5990,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2957 121),(R Z6846 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z606,Z4572,Z7742,Z606⟩,⟨Z1388,(R (R Z5508 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2247,(R Z6216 u104 104),Z2247,Z2247⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4950,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1637 96),(R Z5702 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2452 u127 127),Z6438,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3585,Z7108,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7127,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4965 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5707 u63 63) u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6452,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z263,Z3792,(R Z7338 u104 104),Z263⟩,⟨Z1041,Z5255,Z1041,Z1041⟩,⟨Z1834,(R (R Z5815 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u20 Z2684 20),Z6708,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4252 u63 63) u127 127),(R Z7558 u104 104),(R u65 Z430 65)⟩,⟨(R u96 Z1217 96),Z5398,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2042,Z6008,Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z6859,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,(R (R Z4588 u63 63) u127 127),(R (R Z7761 u104 104) u116 116),Z623⟩,⟨Z1393,Z5532,Z1393,Z1393⟩,⟨Z2256,(R Z6234 u80 80),Z2256,Z2256⟩,⟨Z3380,Z6961,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7199 u80 80),(R u65 Z28 65)⟩,⟨Z910,Z5012,Z910,Z910⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6516 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z3841,(R (R Z7418 u80 80) u104 104),Z295⟩,⟨Z1088,(R (R Z5284 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1877,Z5840,Z1877,Z1877⟩,⟨Z2826,(R Z6746 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z478 76),Z4328,Z7591,(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5420,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6048,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4651,Z653,Z653⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5565 u63 63) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2279,(R Z6296 u80 80),Z2279,Z2279⟩,⟨Z3430,Z7000,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7280,(R u1 Z45 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5041 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1753,Z5766,Z1753,Z1753⟩,⟨(R Z2608 u116 116),Z6572,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4076,Z7492,(R u71 Z325 71)⟩,⟨Z1123,Z5310,Z1123,Z1123⟩,⟨Z1924,(R Z5857 u117 117),Z1924,Z1924⟩,⟨Z2884,Z6805,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z522 76),Z4411,Z7637,(R u76 Z522 76)⟩,⟨Z1336,Z5470,Z1336,Z1336⟩,⟨Z2177,(R Z6112 u80 80),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6915 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z705,(R Z4696 u117 117),Z705,Z705⟩,⟨Z1499,Z5663,Z1499,Z1499⟩,⟨Z2332,Z6352,Z2332,Z2332⟩,⟨Z3503,Z7058,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3741,(R (R Z7305 u80 80) u116 116),(R Z163 u12 12)⟩,⟨(R u20 Z983 20),Z5206,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 Z1797 99),Z5786,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2668,(R Z6666 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z344 7),Z4196,Z7516,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5357,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5960,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6827 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4528,Z7696,(R u76 Z587 76)⟩,⟨Z1369,(R (R Z5493 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2225,(R Z6164 u116 116),Z2225,Z2225⟩,⟨Z3322,(R Z6936 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4731 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5689 u117 117),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2428,Z6400,Z2428,Z2428⟩,⟨Z3564,(R Z7081 u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R Z7158 u104 104),(R u1 Z9 1)⟩,⟨Z859,Z4977,Z859,Z859⟩,⟨(R u1 Z1668 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,Z6464,Z2472,Z2472⟩⟩,⟨⟨Z268,Z3806,Z7354,Z268⟩,⟨Z1049,Z5265,Z1049,Z1049⟩,⟨Z1838,Z5820,Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),Z6715,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4275,(R Z7566 u116 116),Z459⟩,⟨(R u96 Z1228 96),Z5405,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2053,Z6020,Z2053,Z2053⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z629,Z4623,(R Z7808 u104 104),Z629⟩,⟨(R u20 Z1403 20),(R (R Z5541 u63 63) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2267 u12 12),Z6248,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3386,(R Z6969 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7207,(R u65 Z32 65)⟩,⟨(R Z914 u84 84),(R (R Z5020 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1734,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1734,Z1734⟩,⟨(R Z2556 u117 117),(R Z6526 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R (R Z7451 u80 80) u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5291 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z5844,Z1893,Z1893⟩,⟨Z2848,(R Z6777 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z482 76),(R Z4356 u117 117),(R Z7595 u116 116),(R u76 Z482 76)⟩,⟨Z1288,(R Z5427 u117 117),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6060,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z6893,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4663,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5576 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2284 76),(R Z6312 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3446,(R Z7025 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7288 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z971 20),Z5048,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1757,(R Z5770 u117 117),Z1757,Z1757⟩,⟨Z2613,Z6592,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z4088,Z7498,(R u71 Z332 71)⟩,⟨Z1127,Z5320,Z1127,Z1127⟩,⟨Z1937,(R (R Z5861 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2897,Z6809,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4420 u63 63) u127 127),Z7648,(R u76 Z529 76)⟩,⟨Z1340,Z5474,Z1340,Z1340⟩,⟨(R Z2187 u110 110),Z6120,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4708 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),(R Z5668 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u110 110),Z6360,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3519,Z7064,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z7310,Z194⟩,⟨(R u20 Z987 20),Z5216,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u99 Z1808 99),(R (R Z5795 u63 63) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2672,(R Z6678 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4221,(R Z7526 u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u71 Z1165 71),(R (R Z5372 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z5974,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),(R Z6837 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4548,(R Z7718 u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨Z1376,(R Z5499 u117 117),Z1376,Z1376⟩,⟨(R u99 Z2233 99),Z6180,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3328,(R (R Z6941 u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z4929,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u96 Z1584 96),Z5693,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2434,Z6410,Z2434,Z2434⟩,⟨Z3570,Z7085,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7166 u104 104),(R u1 Z15 1)⟩,⟨(R u20 Z879 20),Z4996,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u65 Z1694 65),Z5733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6484,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z287,Z3823,(R Z7360 u116 116),Z287⟩,⟨(R Z1072 u117 117),Z5270,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u99 Z1846 99),(R (R Z5831 u63 63) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u126 Z2809 126),(R Z6726 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4292,Z7578,(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),Z5410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6879 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,(R Z4635 u117 117),(R Z7838 u116 116),Z641⟩,⟨(R u76 Z1423 76),(R (R Z5550 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2271,Z6272,Z2271,Z2271⟩,⟨Z3415,(R Z6980 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7225 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z919 20),(R (R Z5028 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1740,Z5754,Z1740,Z1740⟩,⟨(R (R Z2581 u54 54) u58 58),Z6548,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R (R Z7480 u80 80) u104 104),(R u7 Z315 7)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨Z1898,(R Z5848 u117 117),Z1898,Z1898⟩,⟨Z2858,Z6793,Z2858,Z2858⟩⟩,⟨⟨Z486,Z4383,Z7620,Z486⟩,⟨(R Z1312 u58 58),Z5447,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2136,(R Z6084 u104 104),Z2136,Z2136⟩,⟨(R u64 Z3089 64),Z6898,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z683,(R (R Z4672 u63 63) u127 127),Z683,Z683⟩,⟨Z1484,Z5584,Z1484,Z1484⟩,⟨(R u76 Z2288 76),(R (R Z6332 u80 80) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3458,(R Z7034 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,(R Z7294 u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z975 20),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1761,Z5774,Z1761,Z1761⟩,⟨(R Z2637 u35 35),Z6608,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z336 7),Z4104,Z7502,(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5325,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5867 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6815,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u67 67),Z4487,Z7675,(R Z545 u67 67)⟩,⟨Z1349,(R (R Z5480 u63 63) u127 127),Z1349,Z1349⟩,⟨(R Z2210 u35 35),Z6128,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6924,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5673,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,⟨Z3527,(R Z7069 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,Z7322,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z992 20),Z5226,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5800,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u20 Z2676 20),(R Z6688 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,Z7540,(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5984,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2954 121),Z6842,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4560,(R Z7732 u116 116),(R (R u76 Z598 76) u80 80)⟩,⟨Z1384,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1384,Z1384⟩,⟨Z2243,Z6196,Z2243,Z2243⟩,⟨Z3352,Z6949,Z3352,Z3352⟩⟩,⟨⟨Z811,(R (R Z4936 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1605 u127 127),(R (R Z5697 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2449,Z6428,Z2449,Z2449⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,Z7176,(R u65 Z20 65)⟩,⟨Z899,Z5005,Z899,Z899⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5738,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,Z3833,(R Z7401 u80 80),Z291⟩,⟨Z1076,(R (R Z5276 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1871,(R (R Z5836 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6734,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z472,(R (R Z4311 u63 63) u127 127),(R Z7586 u116 116),Z472⟩,⟨(R u121 Z1270 121),Z5415,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6040,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,Z4644,(R (R Z7846 u104 104) u116 116),Z649⟩,⟨(R u76 Z1430 76),Z5559,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2275 76),(R Z6286 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3424,Z6995,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z7266,(R u1 Z40 1)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6560,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4056,(R (R Z7488 u80 80) u116 116),(R u71 Z320 71)⟩,⟨Z1115,(R (R Z5306 u63 63) u127 127),Z1115,Z1115⟩,⟨(R Z1920 u117 117),(R (R Z5852 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6798,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4399,Z7629,(R Z515 u12 12)⟩,⟨Z1316,Z5459,Z1316,Z1316⟩,⟨(R (R Z2159 u46 46) u58 58),Z6100,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6909,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4684,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1495,Z5657,Z1495,Z1495⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6342 u80 80) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z7053 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R Z7299 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z979 20),Z5193,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 Z1792 99),Z5781,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2658 99),Z6628,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z340 7),Z4116,Z7509,(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5338,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2939 57),Z6819,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4504,(R Z7685 u116 116),(R u76 Z580 76)⟩,⟨Z1363,Z5486,Z1363,Z1363⟩,⟨(R u99 Z2220 99),Z6148,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3318,Z6929,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),Z4723,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1564,(R (R Z5679 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2423,Z6386,Z2423,Z2423⟩,⟨Z3534,(R Z7076 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,Z7333,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,Z5233,Z1025,Z1025⟩,⟨Z1830,(R (R Z5810 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2680,(R Z6696 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z4243,(R Z7544 u116 116),(R u65 Z422 65)⟩,⟨(R u20 Z1195 20),Z5394,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5992,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2958 121),Z6847,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z609,(R Z4575 u117 117),(R Z7743 u104 104),Z609⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨Z3372,(R Z6954 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4951 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1643 96),(R Z5703 u117 117),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2453 u127 127),Z6440,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3589,Z7110,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7135 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4967,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5712,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2463,Z6456,Z2463,Z2463⟩⟩,⟨⟨Z265,Z3801,Z7339,Z265⟩,⟨Z1044,Z5256,Z1044,Z1044⟩,⟨Z1835,(R (R Z5816 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u20 Z2685 20),(R Z6710 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u65 Z431 65),Z4256,(R (R Z7559 u104 104) u116 116),(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),Z5401,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2044,(R Z6010 u104 104),Z2044,Z2044⟩,⟨(R u121 Z2963 121),(R Z6861 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4595,(R Z7764 u116 116),Z625⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨Z2259,(R Z6236 u80 80),Z2259,Z2259⟩,⟨Z3382,Z6963,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R (R Z7200 u80 80) u116 116),(R u65 Z29 65)⟩,⟨(R Z911 u84 84),Z5014,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6518,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3854,(R (R Z7421 u80 80) u116 116),Z296⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5288 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z5841,Z1879,Z1879⟩,⟨Z2828,(R Z6749 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z479 76),Z4332,(R Z7592 u104 104),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z5423,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6052,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z6890,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,(R Z4659 u117 117),Z654,Z654⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨(R u76 Z2281 76),(R Z6300 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3441,(R Z7007 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7281 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5042,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1754,(R (R Z5767 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2610 u116 116),Z6580,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4080,Z7493,(R u71 Z326 71)⟩,⟨Z1124,(R (R Z5311 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1925,(R Z5858 u117 117),Z1925,Z1925⟩,⟨(R u64 Z2886 64),Z6806,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4412,(R Z7641 u116 116),(R u76 Z523 76)⟩,⟨Z1337,Z5471,Z1337,Z1337⟩,⟨(R Z2183 u110 110),Z6114,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6917 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4700,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5665,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2334,Z6354,Z2334,Z2334⟩,⟨Z3505,Z7059,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3750,(R Z7306 u80 80),(R u76 Z178 76)⟩,⟨(R u20 Z984 20),(R (R Z5207 u63 63) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u99 Z1799 99),(R (R Z5787 u63 63) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2669,(R Z6668 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z361 71),Z4199,(R Z7520 u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5361,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6829,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4539 u117 117),(R Z7703 u116 116),(R u76 Z588 76)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨(R u99 Z2226 99),Z6168,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3323,(R Z6937 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4732 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u96 Z1580 96),Z5690,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2429,Z6404,Z2429,Z2429⟩,⟨Z3566,Z7082,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7162,(R u1 Z11 1)⟩,⟨Z864,(R (R Z4978 u63 63) u127 127),Z864,Z864⟩,⟨(R u1 Z1669 1),Z5730,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u64 Z2473 64),Z6472,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z269,Z3808,(R Z7357 u104 104),Z269⟩,⟨Z1054,Z5266,Z1054,Z1054⟩,⟨(R Z1839 u35 35),(R (R Z5822 u63 63) u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6716 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z460,Z4279,Z7567,Z460⟩,⟨(R Z1231 u84 84),Z5406,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2054,(R Z6022 u116 116),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z631,Z4624,(R (R Z7810 u104 104) u116 116),Z631⟩,⟨(R u20 Z1409 20),Z5542,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2268 u12 12),Z6252,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3388,Z6972,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7212,(R u65 Z33 65)⟩,⟨Z915,Z5021,Z915,Z915⟩,⟨Z1735,Z5750,Z1735,Z1735⟩,⟨Z2560,(R Z6528 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R (R Z7459 u80 80) u116 116),(R u7 Z305 7)⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨Z1894,Z5845,Z1894,Z1894⟩,⟨(R Z2850 u63 63),(R Z6779 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z483,(R (R Z4368 u63 63) u127 127),Z7596,Z483⟩,⟨Z1302,Z5428,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z6064,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4664,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5580 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2285,(R Z6316 u80 80),Z2285,Z2285⟩,⟨Z3454,(R Z7028 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R Z7290 u116 116),(R u65 Z66 65)⟩,⟨(R u20 Z972 20),Z5049,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1758,Z5771,Z1758,Z1758⟩,⟨Z2620,(R Z6594 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4092,(R Z7499 u116 116),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1128,Z5321,Z1128,Z1128⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5862 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z6812,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z532,Z4477,(R Z7650 u116 116),Z532⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨(R Z2188 u110 110),Z6122,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3206 126),Z6921,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4711 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5669,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2344 u110 110),Z6362,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3521,(R Z7066 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,Z7312,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z988 20),Z5220,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5796,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u20 Z2673 20),(R Z6680 u104 104),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z387,Z4224,Z7528,Z387⟩,⟨(R u71 Z1167 71),Z5375,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6838,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4551 u63 63) u127 127),(R Z7728 u116 116),(R (R u76 Z595 76) u80 80)⟩,⟨Z1378,Z5500,Z1378,Z1378⟩,⟨(R u99 Z2235 99),Z6184,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3339,(R Z6942 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z782 u32 32),Z4930,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1585 96),(R Z5694 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2438,Z6412,Z2438,Z2438⟩,⟨Z3572,Z7087,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z7167,(R u1 Z16 1)⟩,⟨Z882,Z5000,Z882,Z882⟩,⟨(R u65 Z1695 65),Z5735,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6488 u116 116),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z288,Z3824,Z7374,Z288⟩,⟨(R Z1073 u117 117),Z5271,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u99 Z1848 99),(R Z5832 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 Z2812 126),(R Z6729 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4296,Z7582,(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6032,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z6881 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,(R Z4636 u117 117),(R Z7840 u116 116),Z644⟩,⟨Z1424,Z5556,Z1424,Z1424⟩,⟨(R u76 Z2272 76),(R Z6276 u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3417,Z6986,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7246 u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),Z5033,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1741,Z5755,Z1741,Z1741⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6550 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3875,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u7 Z316 7)⟩,⟨Z1109,(R (R Z5297 u63 63) u127 127),Z1109,Z1109⟩,⟨Z1899,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),Z6795,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z491,Z4387,(R Z7621 u116 116),Z491⟩,⟨(R (R Z1313 u30 30) u58 58),Z5452,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2138,Z6092,Z2138,Z2138⟩,⟨(R u64 Z3090 64),(R Z6899 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z684,(R Z4679 u117 117),Z684,Z684⟩,⟨Z1485,(R (R Z5585 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2289,(R Z6334 u80 80),Z2289,Z2289⟩,⟨Z3469,(R Z7036 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z7295 u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),Z5054,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1762,Z5777,Z1762,Z1762⟩,⟨(R u99 Z2651 99),Z6614,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4108 u117 117),Z7503,(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z5326 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,(R (R Z5868 u63 63) u127 127),Z1957,Z1957⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6816 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4496,(R Z7676 u116 116),(R u76 Z574 76)⟩,⟨Z1353,Z5483,Z1353,Z1353⟩,⟨Z2216,Z6136,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6926,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),Z5674,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3530,(R Z7070 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,Z7329,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z994 20),Z5227,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5801 u63 63) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2677,Z6690,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R Z7541 u104 104),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5383,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6843 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4563,Z7737,Z599⟩,⟨Z1385,Z5506,Z1385,Z1385⟩,⟨Z2244,Z6200,Z2244,Z2244⟩,⟨Z3353,Z6950,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4941,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1633 96),Z5700,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2450 u127 127),(R Z6432 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3581,Z7097,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7185,(R u65 Z21 65)⟩,⟨Z907,(R Z5008 u117 117),Z907,Z907⟩,⟨(R u65 Z1703 65),Z5740,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6502,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z3835,(R Z7403 u80 80),Z292⟩,⟨Z1077,Z5279,Z1077,Z1077⟩,⟨Z1873,(R (R Z5837 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u126 Z2818 126),Z6735,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z473,(R (R Z4312 u63 63) u127 127),Z7587,Z473⟩,⟨(R u121 Z1271 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),(R Z6042 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3034 57),(R Z6886 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,(R (R Z4647 u63 63) u127 127),(R (R Z7848 u104 104) u116 116),Z650⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5562 u117 117),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2276,(R Z6288 u116 116),Z2276,Z2276⟩,⟨Z3425,(R Z6996 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R Z7267 u104 104),(R u1 Z41 1)⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨Z1749,(R (R Z5760 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2596,(R Z6562 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),Z4060,Z7489,(R u71 Z321 71)⟩,⟨Z1118,(R Z5307 u117 117),Z1118,Z1118⟩,⟨(R Z1921 u117 117),(R Z5853 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2876 u127 127),Z6800,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z517 u12 12),Z4404,(R Z7630 u116 116),(R Z517 u12 12)⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z6104,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6911,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4688,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1496,Z5658,Z1496,Z1496⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6344 u80 80) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,Z7054,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R Z7301 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z980 20),Z5194,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u99 Z1793 99),(R (R Z5782 u63 63) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2659 99),(R Z6656 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4119 u63 63) u127 127),(R Z7510 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5339 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5872 u63 63) u127 127),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),Z6821,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4508,Z7691,(R u76 Z581 76)⟩,⟨Z1364,(R (R Z5487 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2222,Z6154,Z2222,Z2222⟩,⟨Z3319,(R Z6932 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),Z4724,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1565,Z5680,Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z6392,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3546,(R (R Z7077 u80 80) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z247,Z3786,Z7334,Z247⟩,⟨Z1027,(R (R Z5234 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1831,(R Z5812 u117 117),Z1831,Z1831⟩,⟨(R u20 Z2681 20),Z6700,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4244,(R Z7552 u104 104),(R u65 Z424 65)⟩,⟨(R Z1206 u32 32),Z5395,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2023 71),Z5996,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6854 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z618,Z4579,(R Z7746 u116 116),Z618⟩,⟨Z1390,Z5523,Z1390,Z1390⟩,⟨Z2250,(R Z6226 u116 116),Z2250,Z2250⟩,⟨Z3373,Z6955,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4955,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2454,(R Z6442 u116 116),Z2454,Z2454⟩,⟨Z3591,(R Z7116 u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R Z7143 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4968,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R u64 Z2464 64),Z6460,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z266,Z3803,(R Z7341 u116 116),Z266⟩,⟨Z1046,(R (R Z5257 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1836,Z5817,Z1836,Z1836⟩,⟨(R u20 Z2686 20),(R Z6712 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z436,Z4267,Z7561,Z436⟩,⟨(R u96 Z1223 96),(R (R Z5402 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2047,(R Z6012 u104 104),Z2047,Z2047⟩,⟨(R u121 Z2964 121),Z6862,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z626,(R Z4607 u117 117),(R Z7766 u116 116),Z626⟩,⟨(R u20 Z1396 20),Z5539,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2264 u12 12),Z6240,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3384,Z6965,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7201 u80 80),(R u65 Z30 65)⟩,⟨(R Z912 u84 84),Z5015,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1726,(R (R Z5746 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6520,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,Z3858,(R Z7428 u80 80),Z297⟩,⟨(R (R Z1100 u30 30) u54 54),Z5289,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1885,(R (R Z5842 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2829,(R Z6762 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z480 76),Z4340,Z7593,(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),Z5425,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z6891,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4660 u117 117),Z657,Z657⟩,⟨Z1461,(R (R Z5571 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2282,(R Z6304 u80 80),Z2282,Z2282⟩,⟨Z3443,(R Z7014 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7284 u104 104),(R u65 Z63 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5045,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨Z2611,(R Z6584 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z330 71),Z4084,Z7495,(R u71 Z330 71)⟩,⟨Z1125,(R (R Z5312 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1928,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1928,Z1928⟩,⟨(R u64 Z2887 64),Z6807,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4416,Z7646,(R u76 Z525 76)⟩,⟨Z1338,(R (R Z5472 u63 63) u127 127),Z1338,Z1338⟩,⟨(R Z2185 u110 110),Z6116,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3197 126),Z6918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),Z5666,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,Z6356,Z2336,Z2336⟩,⟨Z3512,Z7062,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3754,Z7308,(R u76 Z185 76)⟩,⟨(R u20 Z985 20),Z5208,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u99 Z1802 99),(R (R Z5788 u63 63) u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u20 Z2670 20),Z6672,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z363 71),Z4200,Z7521,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5362 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z5968,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6833,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4540 u117 117),(R Z7710 u116 116),(R u76 Z592 76)⟩,⟨Z1373,Z5497,Z1373,Z1373⟩,⟨(R u99 Z2230 99),Z6172,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3324,(R Z6938 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4921,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1581 96),Z5691,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2431,Z6406,Z2431,Z2431⟩,⟨Z3568,Z7083,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7164 u104 104),(R u1 Z12 1)⟩,⟨(R u20 Z875 20),Z4991,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5731 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u64 Z2474 64),(R Z6476 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z270,Z3809,Z7358,Z270⟩,⟨Z1060,(R (R Z5267 u63 63) u127 127),Z1060,Z1060⟩,⟨(R Z1842 u35 35),(R (R Z5827 u63 63) u127 127),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6723,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),Z4284,Z7568,(R Z461 u12 12)⟩,⟨Z1235,(R (R Z5407 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2055,(R Z6024 u116 116),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z632,Z4628,(R Z7813 u116 116),Z632⟩,⟨(R (R Z1417 u12 12) u32 32),Z5548,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2269,Z6256,Z2269,Z2269⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3677,(R Z7213 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z916 u84 84),Z5022,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1738,(R (R Z5751 u63 63) u127 127),Z1738,Z1738⟩,⟨Z2563,Z6532,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z309 7),Z3864,(R (R Z7466 u80 80) u116 116),(R u7 Z309 7)⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨Z1895,(R (R Z5846 u63 63) u127 127),Z1895,Z1895⟩,⟨(R Z2851 u63 63),(R Z6780 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z484,Z4375,(R Z7603 u116 116),Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z5429,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6068,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3077 64),(R Z6896 u104 104),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4667,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,(R Z5582 u117 117),Z1475,Z1475⟩,⟨(R u76 Z2286 76),(R Z6328 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3455,(R (R Z7029 u104 104) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z7292 u116 116),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),(R (R Z5050 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1759,Z5772,Z1759,Z1759⟩,⟨(R Z2634 u35 35),(R Z6596 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z334,Z4096,Z7500,Z334⟩,⟨Z1129,(R Z5323 u117 117),Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2908,(R Z6813 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z535,Z4484,(R Z7665 u116 116),Z535⟩,⟨Z1346,Z5478,Z1346,Z1346⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨(R u126 Z3208 126),Z6922,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4712 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5670,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2345 u110 110),Z6364,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3522,Z7067,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,(R Z7315 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z989 20),(R (R Z5221 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5798 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2674,(R (R Z6682 u104 104) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R Z7529 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5376,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6839,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4552 u63 63) u127 127),Z7729,(R u76 Z596 76)⟩,⟨Z1379,(R (R Z5502 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2238,Z6188,Z2238,Z2238⟩,⟨Z3341,Z6946,Z3341,Z3341⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4931,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1590,Z5695,Z1590,Z1590⟩,⟨Z2440,Z6416,Z2440,Z2440⟩,⟨Z3574,(R Z7090 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R Z7170 u116 116),(R u1 Z17 1)⟩,⟨Z895,(R (R Z5001 u63 63) u127 127),Z895,Z895⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5736,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6492,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z289,Z3825,(R Z7398 u80 80),Z289⟩,⟨(R Z1074 u117 117),Z5274,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u99 Z1853 99),(R Z5833 u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u126 Z2813 126),Z6732,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4304,Z7584,(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R Z5413 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),Z6036,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6883 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z4639,(R Z7842 u116 116),Z646⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5557,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2273,Z6280,Z2273,Z2273⟩,⟨Z3420,(R Z6990 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7255 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z924 20),Z5034,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1743,(R Z5757 u117 117),Z1743,Z1743⟩,⟨(R Z2584 u58 58),(R Z6552 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3881,(R (R Z7484 u80 80) u116 116),(R u7 Z317 7)⟩,⟨Z1112,Z5301,Z1112,Z1112⟩,⟨Z1902,Z5850,Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),Z6796,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z493,Z4392,(R (R Z7625 u104 104) u116 116),Z493⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5453 u63 63) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2151,(R Z6094 u116 116),Z2151,Z2151⟩,⟨(R Z3095 u58 58),Z6900,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z695,(R Z4680 u117 117),Z695,Z695⟩,⟨Z1487,(R (R Z5586 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2295,(R Z6338 u80 80),Z2295,Z2295⟩,⟨Z3470,(R Z7051 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R Z7297 u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z977 20),(R (R Z5055 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1763,(R (R Z5778 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u99 Z2655 99),(R Z6622 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z338 7),Z4111,Z7506,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5329,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1960,(R Z5869 u117 117),Z1960,Z1960⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6817,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4499 u117 117),(R (R Z7680 u104 104) u116 116),(R u76 Z575 76)⟩,⟨Z1358,(R Z5484 u117 117),Z1358,Z1358⟩,⟨(R u99 Z2217 99),Z6138,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6927 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),(R Z5676 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,Z6380,Z2402,Z2402⟩,⟨Z3531,(R Z7072 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3782,(R Z7330 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z996 20),Z5229,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨Z2678,Z6692,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u117 117),Z7542,(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5388,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6844,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z602,Z4564,(R Z7739 u116 116),Z602⟩,⟨Z1386,(R (R Z5507 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨Z3355,Z6951,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),Z4946,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1634 96),(R (R Z5701 u63 63) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2451 u127 127),Z6436,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3583,(R Z7105 u116 116),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R Z7186 u116 116),(R u65 Z22 65)⟩,⟨Z908,Z5010,Z908,Z908⟩,⟨(R u65 Z1704 65),Z5741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z3837,(R (R Z7409 u80 80) u116 116),Z293⟩,⟨Z1079,Z5282,Z1079,Z1079⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨(R Z2821 u117 117),Z6736,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z476,Z4313,Z7588,Z476⟩,⟨(R u121 Z1274 121),(R (R Z5417 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),(R Z6044 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z6887,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,(R (R Z4648 u63 63) u127 127),(R Z7849 u116 116),Z651⟩,⟨(R u96 Z1433 96),Z5563,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u76 Z2277 76),Z6292,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3427,Z6998,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7270 u116 116),(R u1 Z42 1)⟩,⟨Z961,Z5039,Z961,Z961⟩,⟨Z1750,Z5761,Z1750,Z1750⟩,⟨Z2605,(R Z6564 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z322 71),Z4064,Z7490,(R u71 Z322 71)⟩,⟨Z1119,(R Z5308 u117 117),Z1119,Z1119⟩,⟨(R Z1922 u117 117),Z5854,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6801 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4405 u117 117),(R Z7632 u116 116),(R Z518 u12 12)⟩,⟨Z1328,(R (R Z5463 u63 63) u127 127),Z1328,Z1328⟩,⟨(R (R Z2162 u46 46) u58 58),Z6106,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),(R Z6912 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4691 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1497,Z5661,Z1497,Z1497⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6348 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R (R Z7302 u80 80) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z981 20),Z5201,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u99 Z1794 99),(R Z5784 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2661 u116 116),Z6660,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4120 u63 63) u127 127),Z7512,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5353,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5954,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),Z6823,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4512 u63 63) u127 127),Z7693,(R u76 Z582 76)⟩,⟨Z1365,Z5489,Z1365,Z1365⟩,⟨(R u99 Z2223 99),Z6160,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3320,(R Z6933 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4727 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1574 u32 32),(R (R Z5686 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2426 u63 63),(R Z6394 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3550,(R Z7078 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z259,Z3787,Z7335,Z259⟩,⟨Z1032,Z5248,Z1032,Z1032⟩,⟨Z1832,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1832,Z1832⟩,⟨(R u20 Z2682 20),(R Z6702 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,Z7554,(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),(R (R Z5396 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2035,Z5998,Z2035,Z2035⟩,⟨(R u121 Z2960 121),Z6857,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z620,Z4580,(R Z7754 u104 104),Z620⟩,⟨Z1391,Z5530,Z1391,Z1391⟩,⟨Z2253,(R Z6228 u116 116),Z2253,Z2253⟩,⟨Z3375,Z6956,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),(R Z4962 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5705,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2459,(R Z6444 u116 116),Z2459,Z2459⟩,⟨Z3593,Z7120,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41507 ok41507)
