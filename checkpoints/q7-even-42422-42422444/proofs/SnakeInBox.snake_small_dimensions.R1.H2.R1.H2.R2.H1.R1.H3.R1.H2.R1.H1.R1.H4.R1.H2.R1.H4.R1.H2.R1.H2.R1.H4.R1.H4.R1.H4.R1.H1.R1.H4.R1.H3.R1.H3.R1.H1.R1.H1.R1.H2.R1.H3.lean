import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s14626 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1103503965637296166) (lf 1106053) (lf 1106053)) (lf 7010591510958326464662) (lf 128108474179749) (lf 900818890580885556)) (node (node (lf 12147925125) (lf 7674701293364533772296) (lf 12147925125) (lf 12147925125)) (lf 35738356162593) (lf 131407411994799) (lf 1117010364392734806)) (node (node (lf 12953329821) (lf 936833394955386902) (lf 12953329821) (lf 12953329821)) (lf 114912724082885) (lf 991329) (lf 1008911877164236864)) (node (lf 164929965760548) (lf 1745097) (lf 3490125) (lf 1053965466563592288))) (node (node (node (lf 13221798021) (lf 93467884716040) (lf 13221798021) (lf 13221798021)) (lf 16711622839) (lf 1108016365720846502) (lf 117660227125306)) (node (node (lf 10805747849) (lf 792714907673296916) (lf 10805747849) (lf 10805747849)) (lf 1017928978064244931) (lf 2007219) (lf 1035953267681312868)) (node (node (lf 125906229436579) (lf 936849887898239032) (lf 125906229436579) (lf 125906229436579)) (lf 14966989007) (lf 3227927) (lf 1026930673720262728)) (node (lf 16040468655) (lf 9224371956933029609626) (lf 3375461) (lf 1117021358502314090))) (node (node (node (lf 1187975) (lf 6124994647185017716744) (lf 1187975) (lf 1187975)) (lf 105015911211163) (lf 16712016103) (lf 125357748158536)) (node (node (lf 981886983952621714) (lf 1044923083876270112) (lf 981886983952621714) (lf 981886983952621714)) (lf 21878194248) (lf 8523800663) (lf 1032304)) (node (node (lf 15637733541) (lf 936849888971980856) (lf 15637733541) (lf 15637733541)) (lf 1008921229322190992) (lf 3309863) (lf 8412724220483030745172)) (node (lf 864788446912544912) (lf 1008928926708973774) (lf 3506547) (lf 1103509461182251016))) (node (node (node (lf 14026940553) (lf 6789122469836043321352) (lf 14026940553) (lf 14026940553)) (lf 69823216705591) (lf 9224444022773874507946) (lf 136353133035596)) (node (node (lf 10805829783) (lf 7674521155976508391444) (lf 10805829783) (lf 10805829783)) (lf 14027399305) (lf 2056379) (lf 8265042165009354391606)) (node (lf 828759099600830600) (lf 14295802005) (lf 3473723) (lf 1053959968065929302)) (node (lf 103916265447573) (lf 6913040483) (lf 123155772080156) (lf 138002266505238)))) (node (node (node (node (lf 1204359) (lf 138003608846430) (lf 1204359) (lf 1204359)) (lf 9076653869361651826838) (lf 9003074083391570215076) (lf 125356405981236)) (node (node (lf 18656968727) (lf 936859782294929416) (lf 18656968727) (lf 18656968727)) (lf 106115691389089) (lf 131407344681134) (lf 14630649946)) (node (node (lf 15101075617) (lf 7231952421693516349462) (lf 15101075617) (lf 15101075617)) (lf 121509793849541) (lf 794689) (lf 1116998269160849472)) (node (lf 95119232770189) (lf 2040033) (lf 3342673) (lf 8634112179761805312100))) (node (node (node (lf 1122313) (lf 1044912088491556872) (lf 1122313) (lf 1122313)) (lf 1515701) (lf 57731273498697) (lf 112163071557696)) (node (node (lf 1515669) (lf 111060607664148) (lf 1515669) (lf 1515669)) (lf 55531042054213) (lf 2023603) (lf 15301853284)) (node (node (lf 15369412773) (lf 1044942876025094212) (lf 15369412773) (lf 15369412773)) (lf 16040845519) (lf 3375389) (lf 1035937872975020104)) (node (lf 12819226791) (lf 14832853205) (lf 3228009) (lf 134699570757640))) (node (node (node (lf 1302663) (lf 7231799291609604079624) (lf 1302663) (lf 1302663)) (lf 9224218816401005428890) (lf 1117020816129425608) (lf 13422690376)) (node (node (lf 88521223397517) (lf 13557383308) (lf 88521223397517) (lf 88521223397517)) (lf 1646665) (lf 16712130743) (lf 1008900882047959084)) (node (node (lf 12416508041) (lf 8191237175415384080440) (lf 12416508041) (lf 12416508041)) (lf 5839167571) (lf 3506477) (lf 1008922873220038740)) (node (lf 3959873587) (lf 1008928926440472734) (lf 3187075) (lf 137998776762390))) (node (node (node (lf 7674638256168252833928) (lf 882798994580340744) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115691405495) (lf 15906676941) (lf 123159530176596)) (node (node (lf 12819095707) (lf 7674593213570546450452) (lf 12819095707) (lf 12819095707)) (lf 129207314784459) (lf 1941725) (lf 1053942375879884854)) (node (lf 1044936280432214152) (lf 7986667543) (lf 3309887) (lf 1008926170815397978)) (node (lf 9002857885867424645268) (lf 15772459235) (lf 109962706092076) (lf 138000521707568)))) (node (node (node (node (lf 1597587) (lf 138002266783800) (lf 1597587) (lf 1597587)) (lf 1405189058732695606) (lf 61029942616103) (lf 105565330604086)) (node (node (lf 14429905047) (lf 8560226073697495678984) (lf 14429905047) (lf 14429905047)) (lf 869299194305118368) (lf 7584211025) (lf 1035951068658057312)) (node (node (lf 11476983971) (lf 7674728322658879438870) (lf 11476983971) (lf 11476983971)) (lf 114912724033677) (lf 3178761) (lf 963880278936961096)) (node (lf 103915728511117) (lf 190221820584018) (lf 3490133) (lf 1117018059967430756))) (node (node (node (lf 17717329929) (lf 7231790284410349322248) (lf 17717329929) (lf 17717329929)) (lf 16711688377) (lf 66528037642341) (lf 105562176995392)) (node (node (lf 828750302433935496) (lf 1071938084570775572) (lf 828750302433935496) (lf 828750302433935496)) (lf 125908377247941) (lf 1859795) (lf 126452897923174)) (node (node (lf 19730448423) (lf 909831589339840548) (lf 19730448423) (lf 19730448423)) (lf 62128917192781) (lf 3178785) (lf 1053952272424058952)) (node (lf 62126769446957) (lf 15101305037) (lf 3506539) (lf 1130485978969063432))) (node (node (node (lf 1695903) (lf 720660611901685768) (lf 1695903) (lf 1695903)) (lf 12685107357) (lf 24294309995) (lf 963882479503720524)) (node (node (lf 88521223348365) (lf 1071957875780075576) (lf 88521223348365) (lf 88521223348365)) (lf 7047094345) (lf 2039929) (lf 1008905280094470196)) (node (node (lf 15637815461) (lf 8191291218610912624696) (lf 15637815461) (lf 15637815461)) (lf 14698569923) (lf 3260721) (lf 116556689178708)) (node (lf 12148170899) (lf 53332689952801) (lf 12886007872) (lf 1103489670777962516))) (node (node (node (lf 12013756563) (lf 7674638242969750470664) (lf 12013756563) (lf 12013756563)) (lf 864796144299327662) (lf 1957999) (lf 14227996756)) (node (node (lf 14966841503) (lf 8191237155624174780436) (lf 14966841503) (lf 14966841503)) (lf 981897982156300482) (lf 8523735103) (lf 8265042167208377647162)) (node (lf 1053937981860438178) (lf 16711868629) (lf 3162439) (lf 8486529217773582450784)) (node (lf 31339772698647) (lf 15772442819) (lf 963864887317676076) (lf 16845979802)))) (node (node (node (node (lf 10000375941) (lf 666609719791747080) (lf 10000375941) (lf 10000375941)) (lf 136901614297269) (lf 1108016365787996386) (lf 1035927978913873974)) (node (node (lf 1319063) (lf 720657313635237908) (lf 1319063) (lf 1319063)) (lf 13624713411) (lf 62129454063665) (lf 1117015861950873696)) (node (node (lf 1351717) (lf 93469495476260) (lf 1351717) (lf 1351717)) (lf 130305886822541) (lf 3293449) (lf 8634085142770878251080)) (node (lf 8707709976289488437388) (lf 121510733373595) (lf 3490139) (lf 9150639029324633423974))) (node (node (node (lf 774704907479523460) (lf 8559955857719852957704) (lf 774704907479523460) (lf 774704907479523460)) (lf 21072666674) (lf 13282196226605860044872) (lf 116561655005256)) (node (node (lf 837756402579759250) (lf 999881590044344342) (lf 837756402579759250) (lf 837756402579759250)) (lf 8412634141899923931268) (lf 2040053) (lf 15704506474)) (node (node (lf 15503581351) (lf 936859784308195366) (lf 15503581351) (lf 15503581351)) (lf 1513271053890756680) (lf 3178789) (lf 1008918475173527628)) (node (lf 12953460911) (lf 53332690034775) (lf 3285391) (lf 1103489669972656136))) (node (node (node (lf 10805715085) (lf 882790198487318536) (lf 10805715085) (lf 10805715085)) (lf 12685058221) (lf 131407411765419) (lf 125358016593996)) (node (node (lf 8117414157133615939724) (lf 130855440842862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 57729259970569) (lf 16712016057) (lf 1116991672091082804)) (node (node (lf 12416589961) (lf 8781695115361749106744) (lf 12416589961) (lf 12416589961)) (lf 186922681647124) (lf 3227961) (lf 8634085150467459645526)) (node (lf 1482805) (lf 15101305041) (lf 15033491552) (lf 138000119021590))) (node (node (node (lf 151736094523413) (lf 8191183105831576469512) (lf 151736094523413) (lf 151736094523413)) (lf 860289795624386718) (lf 69826438324327) (lf 123159664394326)) (node (node (lf 158336117375009) (lf 8560226080294565445652) (lf 158336117375009) (lf 158336117375009)) (lf 1679437) (lf 1040497) (lf 8486511182484352008250)) (node (lf 1417261) (lf 15101239497) (lf 3342663) (lf 8634112177562782056544)) (node (lf 101717107859607) (lf 1603338648727339044) (lf 11543642156) (lf 138000119103520))))) (node (node (node (node (node (lf 1204357) (lf 138001461362750) (lf 1204357) (lf 1204357)) (lf 9076653869361651925158) (lf 9003074085041039229124) (lf 109963242962996)) (node (node (lf 7822230220957683957892) (lf 7674728314962298044424) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953509409) (lf 131407344877774) (lf 117656804900950)) (node (node (lf 106113677893777) (lf 7674566193072293806102) (lf 106113677893777) (lf 106113677893777)) (lf 121510062301387) (lf 991297) (lf 1008911878103760960)) (node (lf 97318390292645) (lf 2040021) (lf 3539277) (lf 1117015860944175200))) (node (node (node (lf 1122439) (lf 828739306377379848) (lf 1122439) (lf 1122439)) (lf 12953526453) (lf 1908841) (lf 125356808634426)) (node (node (lf 12416458901) (lf 828743704692326420) (lf 12416458901) (lf 12416458901)) (lf 1613893) (lf 2056439) (lf 15301738596)) (node (node (lf 12148121765) (lf 999900282681540664) (lf 12148121765) (lf 12148121765)) (lf 16040730831) (lf 3277079) (lf 9150611991234194735176)) (node (lf 11745452199) (lf 9224362949183415074970) (lf 3424613) (lf 128651317084266))) (node (node (node (lf 1302673) (lf 765694409152053256) (lf 1302673) (lf 1302673)) (lf 9224227824150620029098) (lf 136904835899593) (lf 1035937874518523976)) (node (node (lf 1286173) (lf 936839991354064934) (lf 1286173) (lf 1286173)) (lf 21878325320) (lf 7986667575) (lf 136348502573176)) (node (node (lf 12416589991) (lf 1071957877793341496) (lf 12416589991) (lf 12416589991)) (lf 1008921229322158224) (lf 3375405) (lf 8486511196778003169364)) (node (lf 1466419) (lf 8265145767599913156766) (lf 3252619) (lf 1130531058946473992))) (node (node (node (lf 11879587985) (lf 7231844327605877866504) (lf 11879587985) (lf 11879587985)) (lf 1432179870104240182) (lf 15906726117) (lf 13691240524)) (node (node (lf 12819112095) (lf 6789122476433113088020) (lf 12819112095) (lf 12819112095)) (lf 120410416455883) (lf 2056429) (lf 1008906379606097974)) (node (lf 1044936280432230564) (lf 1761367) (lf 3506491) (lf 1117010363386036310)) (node (lf 9002857885867424759972) (lf 7181475939) (lf 125354795368476) (lf 137999447965728)))) (node (node (node (node (lf 1335431) (lf 138004682588270) (lf 1335431) (lf 1335431)) (lf 9076653868811560468630) (lf 9003074085041038983332) (lf 12080513076)) (node (node (lf 152837888065559) (lf 999910177078231048) (lf 152837888065559) (lf 152837888065559)) (lf 106115691323553) (lf 131407076245678) (lf 14630764634)) (node (node (lf 11208532131) (lf 909828289865383958) (lf 11208532131) (lf 11208532131)) (lf 112713566560397) (lf 3187075) (lf 954873080621727816)) (node (lf 103915460059277) (lf 2040009) (lf 3375445) (lf 1035953266137808996))) (node (node (node (lf 2162697) (lf 5534689829625983565832) (lf 2162697) (lf 2162697)) (lf 16711622837) (lf 66528037642343) (lf 1008911878707740736)) (node (node (lf 1319049) (lf 936830095749414932) (lf 1319049) (lf 1319049)) (lf 55531042086981) (lf 2056419) (lf 1053968765702455398)) (node (node (lf 125906229502117) (lf 8781695102167609573408) (lf 125906229502117) (lf 125906229502117)) (lf 1712209) (lf 3440925) (lf 9150620998433449492552)) (node (lf 16040452263) (lf 14832853197) (lf 3359083) (lf 137998105640968))) (node (node (node (lf 1433735) (lf 7674521149379438624776) (lf 1433735) (lf 1433735)) (lf 12953559227) (lf 1925227) (lf 136352864600136)) (node (node (lf 103914386186389) (lf 122057200336990) (lf 103914386186389) (lf 103914386186389)) (lf 5436416069) (lf 16577781943) (lf 1008900882987483180)) (node (node (lf 15637880999) (lf 936859785516154936) (lf 15637880999) (lf 15637880999)) (lf 6107603027) (lf 3522861) (lf 1035944470044786772)) (node (lf 12282405043) (lf 1004422578034032798) (lf 3219847) (lf 16845586572))) (node (node (node (lf 10403094675) (lf 111062084026376) (lf 10403094675) (lf 10403094675)) (lf 106115691405487) (lf 15906676909) (lf 1035944471588290644)) (node (node (lf 14966579355) (lf 7674674278363839266836) (lf 14966579355) (lf 14966579355)) (lf 120410416439491) (lf 1941693) (lf 1116992771199991862)) (node (lf 102816082649251) (lf 14967038103) (lf 3350935) (lf 1008926171754922074)) (node (lf 1499191) (lf 15369789603) (lf 112161729380396) (lf 138001058578488)))) (node (node (node (node (lf 1597603) (lf 1130534360702631992) (lf 1597603) (lf 1597603)) (lf 1405189058732695604) (lf 7047274535) (lf 900819990092513334)) (node (node (lf 7896026205551422750854) (lf 8560289124092278980616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 869299194305052832) (lf 7584210993) (lf 128657893703776)) (node (node (lf 12013887651) (lf 936859783234453526) (lf 12013887651) (lf 12013887651)) (lf 121510062301325) (lf 3211529) (lf 963880279876485192)) (node (lf 8707709976289488486564) (lf 23220437083) (lf 3359067) (lf 125352782200932))) (node (node (node (lf 1187977) (lf 909808497716264968) (lf 1187977) (lf 1187977)) (lf 16711688377) (lf 62129454227529) (lf 12885934144)) (node (node (lf 102814874558611) (lf 882787999732498454) (lf 102814874558611) (lf 102814874558611)) (lf 125907840311429) (lf 1859763) (lf 15436071014)) (node (node (lf 19730841639) (lf 1071967772995338276) (lf 19730841639) (lf 19730841639)) (lf 62128917192777) (lf 3244321) (lf 1117002666804641864)) (node (lf 167130062790700) (lf 15101304989) (lf 3539307) (lf 137999045165064))) (node (node (node (lf 1695919) (lf 747682209665957896) (lf 1695919) (lf 1695919)) (lf 12953559221) (lf 24294285410) (lf 117661435084876)) (node (node (lf 103914654638221) (lf 111063426236478) (lf 103914654638221) (lf 103914654638221)) (lf 5436416009) (lf 8121032761) (lf 1008905281033994292)) (node (node (lf 12416491657) (lf 8560226100085774745656) (lf 12416491657) (lf 12416491657)) (lf 14698569875) (lf 3309873) (lf 1117009264277127252)) (node (lf 12550856883) (lf 15101321437) (lf 13691314252) (lf 137999045279766))) (node (node (node (lf 14161240211) (lf 7231952413996934955016) (lf 14161240211) (lf 14161240211)) (lf 864796144299327646) (lf 62129856929895) (lf 136353669906516)) (node (node (lf 1318945) (lf 936859783100235796) (lf 1318945) (lf 1318945)) (lf 1053955576194228418) (lf 69826438225983) (lf 900822188511789114)) (node (lf 1053944579064430763) (lf 1761493) (lf 3227975) (lf 8634103170363527299168)) (node (lf 34638307581975) (lf 1876069) (lf 123156845821996) (lf 138002669191248)))) (node (node (node (node (lf 11074117765) (lf 675616919046504456) (lf 11074117765) (lf 11074117765)) (lf 12953526455) (lf 1071984270166999206) (lf 105565599039546)) (node (node (lf 12416376969) (lf 738671712144752660) (lf 12416376969) (lf 12416376969)) (lf 14161584323) (lf 7583965233) (lf 136354475212896)) (node (node (lf 55528894341157) (lf 111061681520676) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898132676) (lf 3326217) (lf 1008916275210747976)) (node (lf 11879702699) (lf 122610245001371) (lf 3539291) (lf 1117019159479058534))) (node (node (node (lf 918820095555379332) (lf 693636815114125320) (lf 918820095555379332) (lf 918820095555379332)) (lf 103916399583387) (lf 136904835916005) (lf 1008916276754251848)) (node (node (lf 981871590655615122) (lf 11409768588) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412670170696942895236) (lf 2007269) (lf 136348502524016)) (node (node (lf 15503646887) (lf 8191291208715307974694) (lf 15503646887) (lf 15503646887)) (lf 1008921229322191048) (lf 3195173) (lf 112158642667596)) (node (lf 12953460909) (lf 69825498701915) (lf 3482023) (lf 134703731507208))) (node (node (node (lf 11879456909) (lf 111061010284552) (lf 11879456909) (lf 11879456909)) (lf 12685058205) (lf 129207851638955) (lf 1035940073541779532)) (node (node (lf 8117414155484147122316) (lf 999913475881549904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729796874249) (lf 1121531563521933496) (lf 7822320307239519846454)) (node (node (lf 15637881009) (lf 8191291225207982391364) (lf 15637881009) (lf 15637881009)) (lf 1531270608053633044) (lf 3277113) (lf 1008923971792142422)) (node (lf 1387139475112869924) (lf 15101206689) (lf 15436144742) (lf 1130500273559961622))) (node (node (node (lf 151738242007061) (lf 8560117987306438590472) (lf 151738242007061) (lf 151738242007061)) (lf 1581121) (lf 1648386740367253606) (lf 1026938371845161046)) (node (node (lf 1297089473536073756) (lf 8781587009179482718228) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 182524299550788) (lf 1040481) (lf 1008908578629353530)) (node (lf 164929965760548) (lf 16711950549) (lf 3375437) (lf 1035951067114553440)) (node (lf 105015642841239) (lf 1603336999258325028) (lf 1116987274648551468) (lf 138002266587168))))) (node (node (node (node (node (lf 1335429) (lf 16845979818) (lf 1335429) (lf 1335429)) (lf 9076653869361651925142) (lf 9003074085041039229092) (lf 116560312827956)) (node (node (lf 1237015) (lf 8191237149027105013768) (lf 1237015) (lf 1237015)) (lf 106115691421857) (lf 131407344877742) (lf 14362329174)) (node (node (lf 123708011454621) (lf 7674584207470803320854) (lf 123708011454621) (lf 123708011454621)) (lf 130306155323595) (lf 925793) (lf 1116998268758130752)) (node (lf 103915728511147) (lf 16711950537) (lf 3178833) (lf 123153758945376))) (node (node (node (lf 1237127) (lf 111060070760456) (lf 1237127) (lf 1237127)) (lf 12953526453) (lf 62129454243941) (lf 12483166266)) (node (node (lf 1319061) (lf 855765302456598548) (lf 1319061) (lf 1319061)) (lf 46734412161093) (lf 2023651) (lf 1117018060974129252)) (node (node (lf 15369347237) (lf 1071957876719599672) (lf 15369347237) (lf 15369347237)) (lf 14966972619) (lf 3293463) (lf 1026930674659786824)) (node (lf 12819226795) (lf 9224371956382669815962) (lf 3457381) (lf 1117021358905032810))) (node (node (node (lf 1433745) (lf 6493929528659879837704) (lf 1433745) (lf 1433745)) (lf 9224227824150620029082) (lf 16712016101) (lf 128656283091016)) (node (node (lf 19059179549) (lf 999890386137366566) (lf 19059179549) (lf 19059179549)) (lf 179227241136200) (lf 16712130791) (lf 16644030584)) (node (node (lf 11879637129) (lf 1044942877098836036) (lf 11879637129) (lf 11879637129)) (lf 1008921229187940496) (lf 3440941) (lf 8634085149367948017748)) (node (lf 3691421747) (lf 1008928926708973726) (lf 3449251) (lf 134700107661332))) (node (node (node (lf 14027071633) (lf 909815094786129928) (lf 14027071633) (lf 14027071633)) (lf 1432213955031851066) (lf 15906726093) (lf 117661971955796)) (node (node (lf 14966595743) (lf 7674566191972782178324) (lf 14966595743) (lf 14966595743)) (lf 120410282221763) (lf 2056413) (lf 1008906380545622070)) (node (lf 1044936279761125512) (lf 5839151127) (lf 3522875) (lf 117656200806486)) (node (lf 9002857885867424759956) (lf 7181492323) (lf 10469900316) (lf 137999850618918)))) (node (node (node (node (lf 1597575) (lf 1130507971886301232) (lf 1597575) (lf 1597575)) (lf 1515577) (lf 1892455) (lf 1116991672695062580)) (node (node (lf 152837888065559) (lf 1044946173352017928) (lf 152837888065559) (lf 152837888065559)) (lf 106115557171377) (lf 62129856913489) (lf 1026943869403299936)) (node (node (lf 11476967587) (lf 7674674279463350894614) (lf 11476967587) (lf 11476967587)) (lf 121510062301381) (lf 3318163) (lf 8043744296414825070664)) (node (lf 97318390243469) (lf 1117015867253227720) (lf 3424597) (lf 9150621013826612281444))) (node (node (node (lf 17717329929) (lf 5903624711100845686792) (lf 17717329929) (lf 17717329929)) (lf 16711622837) (lf 62129454243913) (lf 128655746220096)) (node (node (lf 1515681) (lf 999880490532716564) (lf 1515681) (lf 1515681)) (lf 1459221259950293061) (lf 2056403) (lf 15435956326)) (node (node (lf 125905692565637) (lf 111062084255780) (lf 125905692565637) (lf 125905692565637)) (lf 53331750395977) (lf 3490077) (lf 1035937873914544200)) (node (lf 16040583343) (lf 14832853149) (lf 3441003) (lf 1103463281693196296))) (node (node (node (lf 1695879) (lf 8191029983444245594120) (lf 1695879) (lf 1695879)) (lf 12685107381) (lf 199018987479138) (lf 109960223506504)) (node (node (lf 121506572230805) (lf 936849886958714936) (lf 121506572230805) (lf 121506572230805)) (lf 7047028805) (lf 16577650871) (lf 1116987273641852972)) (node (node (lf 15637733513) (lf 999910180299456568) (lf 15637733513) (lf 15637733513)) (lf 6107619411) (lf 3178801) (lf 1053958868554301524)) (node (lf 12550840499) (lf 1843297) (lf 3359103) (lf 16845717644))) (node (node (node (lf 10403111059) (lf 936842190108885000) (lf 10403111059) (lf 10403111059)) (lf 106115691405471) (lf 15906480301) (lf 128657088397396)) (node (node (lf 12819095703) (lf 7674701299961603538964) (lf 12819095703) (lf 12819095703)) (lf 129206509461699) (lf 1810621) (lf 100064014762038)) (node (lf 129205167022243) (lf 1108007568553951382) (lf 3547567) (lf 1117012562409291866)) (node (lf 34638441930791) (lf 15504007363) (lf 954857688062918700) (lf 138001461231678)))) (node (node (node (node (lf 873787397950718084) (lf 138002266832958) (lf 873787397950718084) (lf 873787397950718084)) (lf 106115288719541) (lf 7449927719) (lf 963870384875814966)) (node (node (lf 10805764245) (lf 675621317361451028) (lf 10805764245) (lf 10805764245)) (lf 869299194036617376) (lf 62129856716849) (lf 123154362925152)) (node (node (lf 15235113123) (lf 8191291199919214952470) (lf 15235113123) (lf 15235113123)) (lf 130306155323533) (lf 3227913) (lf 8265123239698251857992)) (node (lf 8707709976289488486540) (lf 23220412498) (lf 3440987) (lf 1117018060370149476))) (node (node (node (lf 95118293082253) (lf 7674512142180183867400) (lf 95118293082253) (lf 95118293082253)) (lf 1531963) (lf 66527500738633) (lf 112163608428616)) (node (node (lf 120409073885339) (lf 111060741881878) (lf 120409073885339) (lf 120409073885339)) (lf 8412670172896167502018) (lf 1728691) (lf 15704391786)) (node (node (lf 161635054829607) (lf 7674728331454972461094) (lf 161635054829607) (lf 161635054829607)) (lf 1513262256791060552) (lf 3277089) (lf 109959619412040)) (node (lf 167133284139057) (lf 14832738461) (lf 3162479) (lf 1103483072902791176))) (node (node (node (lf 927837191354318982) (lf 93468824240136) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953559213) (lf 131407546245291) (lf 1008918475777507404)) (node (node (lf 103914386137229) (lf 936856484028481604) (lf 103914386137229) (lf 103914386137229)) (lf 7047028745) (lf 1693419988264484920) (lf 1116991671688364084)) (node (node (lf 15637880997) (lf 8781587028970692018232) (lf 15637880997) (lf 15637880997)) (lf 1744981) (lf 3424565) (lf 8265123247394833252438)) (node (lf 12550824099) (lf 15101321425) (lf 14228185172) (lf 1130491477466808342))) (node (node (node (lf 1220629) (lf 909828288925859848) (lf 1220629) (lf 1220629)) (lf 864796144299262110) (lf 69826572574827) (lf 14228111444)) (node (node (lf 158333969637404) (lf 999910177883537428) (lf 158333969637404) (lf 158333969637404)) (lf 1053962173398221003) (lf 14093884494345342271550) (lf 8265105217603160948794)) (node (lf 1053944578930204834) (lf 1843415) (lf 3260743) (lf 1026943867859796064)) (node (lf 105015777091751) (lf 57731139018789) (lf 1026915282100977708) (lf 138003608715358)))) (node (node (node (node (lf 13221601413) (lf 84671791693832) (lf 13221601413) (lf 13221601413)) (lf 136902151184567) (lf 1108013067185963174) (lf 109963645616186)) (node (node (lf 1237129) (lf 747678911399510036) (lf 1237129) (lf 1237129)) (lf 15235326147) (lf 811059) (lf 123154363039840)) (node (node (lf 160535408902181) (lf 936839992293589030) (lf 160535408902181) (lf 160535408902181)) (lf 8707854109071898132620) (lf 3195157) (lf 1008916276150272072)) (node (lf 11879702695) (lf 9224371956933029675210) (lf 3318163) (lf 126452293828710))) (node (node (node (lf 918828891648401540) (lf 5903633718300100444168) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015911276715) (lf 15638257893) (lf 123158724870216)) (node (node (lf 981886983952629915) (lf 101165405667384) (lf 981886983952629915) (lf 981886983952629915)) (lf 8412670172896167501956) (lf 2007253) (lf 16643981424)) (node (node (lf 8486322024707295297670) (lf 8560289140584953397286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8265082710607389065360) (lf 3162407) (lf 963886876006727764)) (node (lf 106114751766673) (lf 69825498701911) (lf 3359091) (lf 138002266390536))) (node (node (node (lf 14026940557) (lf 936833394015862792) (lf 14026940557) (lf 14026940557)) (lf 12684992669) (lf 9224444023324234498250) (lf 128656551526476)) (node (node (lf 8117414157133615890572) (lf 1044949472155336784) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14027399365) (lf 2056427) (lf 7896107283534492270646)) (node (node (lf 15637815433) (lf 8560226106682844512324) (lf 15637815433) (lf 15637815433)) (lf 186922681532436) (lf 3309881) (lf 1008923972731666518)) (node (lf 1387139475112869908) (lf 1013431976714698912) (lf 900805696441352220) (lf 1130507970141470742))) (node (node (node (lf 12147925139) (lf 8781478916191355863048) (lf 12147925139) (lf 12147925139)) (lf 35738356228145) (lf 1648386740300103782) (lf 125358687682646)) (node (node (lf 12953329823) (lf 8560289130689348747284) (lf 12953329823) (lf 12953329823)) (lf 22280798285) (lf 1040449) (lf 9150593969139103825978)) (node (lf 20133052461) (lf 1843413) (lf 3440973) (lf 1035951068054077536)) (node (lf 105015642742935) (lf 1603338648727093284) (lf 136350985551916) (lf 138000119152678))))) (node (node (node (node (node (lf 1597573) (lf 138002669322320) (lf 1597573) (lf 1597573)) (lf 9076626847213796245654) (lf 9003056068993060733092) (lf 117659824472116)) (node (node (lf 18656706583) (lf 8560172030501967134728) (lf 18656706583) (lf 18656706583)) (lf 106115691389105) (lf 1076488969238724782) (lf 123159932829786)) (node (node (lf 12953329809) (lf 8560036930209727168534) (lf 12953329809) (lf 12953329809)) (lf 114912724082829) (lf 925761) (lf 105561572900928)) (node (lf 97318390292621) (lf 1843401) (lf 3244369) (lf 1117015861346893920))) (node (node (node (lf 1368199) (lf 936825697434468360) (lf 1368199) (lf 1368199)) (lf 136902151184565) (lf 66527500755045) (lf 900825487650652224)) (node (node (lf 1220745) (lf 882786900220870676) (lf 1220745) (lf 1220745)) (lf 55530505183301) (lf 2023635) (lf 136354743648356)) (node (node (lf 12148056197) (lf 936856484968005700) (lf 12148056197) (lf 12148056197)) (lf 16040714443) (lf 3326231) (lf 8634112164368642523208)) (node (lf 16040452267) (lf 15101305051) (lf 3506533) (lf 136347898544240))) (node (node (node (lf 1695889) (lf 6789077433839769534472) (lf 1695889) (lf 1695889)) (lf 9224227824150619963546) (lf 16712016073) (lf 109960223391816)) (node (node (lf 19059154964) (lf 101166479409208) (lf 19059154964) (lf 19059154964)) (lf 21878325334) (lf 16712130775) (lf 85770363600924)) (node (node (lf 15637815463) (lf 7674728341350577111096) (lf 15637815463) (lf 15637815463)) (lf 1728595) (lf 3457325) (lf 1008922872280514644)) (node (lf 3959857203) (lf 1008928926708908190) (lf 3506553) (lf 137998642544660))) (node (node (node (lf 14027202705) (lf 7674566185375712411656) (lf 14027202705) (lf 14027202705)) (lf 1432213955031851062) (lf 15906726061) (lf 1008922873824018516)) (node (node (lf 10671579287) (lf 7674584206371291693076) (lf 10671579287) (lf 10671579287)) (lf 129206375243971) (lf 2056381) (lf 1035927978309894198)) (node (lf 1044936280432230536) (lf 6376054807) (lf 3162431) (lf 1117010363788755030)) (node (lf 9002857884217955877012) (lf 15504023779) (lf 10470015004) (lf 16845717658)))) (node (node (node (node (lf 1335443) (lf 138002266718256) (lf 1335443) (lf 1335443)) (lf 1405158271937331252) (lf 7449944167) (lf 12080627764)) (node (node (lf 12282224791) (lf 8191291192222633558024) (lf 12282224791) (lf 12282224791)) (lf 869299194305118384) (lf 62129856913457) (lf 125359358771296)) (node (node (lf 12013838499) (lf 8560117995003019984918) (lf 12013838499) (lf 12013838499)) (lf 130306155323589) (lf 3514795) (lf 8265105225299742343240)) (node (lf 130304007577765) (lf 190221820584018) (lf 3473749) (lf 1053967664647323748))) (node (node (node (lf 17717329929) (lf 6789068426640514777096) (lf 17717329929) (lf 17717329929)) (lf 1581241) (lf 66527500755017) (lf 105562176880704)) (node (node (lf 1515657) (lf 1044916486806503444) (lf 1515657) (lf 1515657)) (lf 125907840311491) (lf 2056371) (lf 1117019160485757030)) (node (node (lf 8412526040113556504708) (lf 999892586771234852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 62127843418185) (lf 3522845) (lf 1053952271484534856)) (node (lf 1450033) (lf 15101305045) (lf 3457387) (lf 1103464381204840456))) (node (node (node (lf 1433759) (lf 8559964864919107715080) (lf 1433759) (lf 1433759)) (lf 12685107373) (lf 199018987479138) (lf 116561923440716)) (node (node (lf 103914386186381) (lf 999900281742016568) (lf 103914386186381) (lf 103914386186381)) (lf 4899512329) (lf 1117028512710705334) (lf 1116987274044571692)) (node (node (lf 11879620745) (lf 1044946176573243448) (lf 11879620745) (lf 11879620745)) (lf 14698602707) (lf 3244337) (lf 1117009263874408532)) (node (lf 12148170915) (lf 6510338129) (lf 3383707) (lf 16845979788))) (node (node (node (lf 12013723795) (lf 7231916385199915925512) (lf 12013723795) (lf 12013723795)) (lf 7084410014100092207262) (lf 1067481769849749676) (lf 116557293158484)) (node (node (lf 14966579351) (lf 7674728321559367811092) (lf 14966579351) (lf 14966579351)) (lf 129207314768067) (lf 1126034063100707004) (lf 8265006138411358617658)) (node (lf 837765199746654370) (lf 15101255893) (lf 3195205) (lf 119855224062042)) (node (lf 34638441930775) (lf 15504007331) (lf 116559775957036) (lf 138001863884868)))) (node (node (node (node (lf 9463472261) (lf 1130525565012131902) (lf 9463472261) (lf 9463472261)) (lf 12416639157) (lf 131407277777063) (lf 1008906381149601846)) (node (node (lf 1237141) (lf 84672328597524) (lf 1237141) (lf 1237141)) (lf 869298094524989600) (lf 7584161873) (lf 15033303136)) (node (node (lf 8338730055520019054755) (lf 8560226081394077073430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121509793800333) (lf 3260681) (lf 981894678385999944)) (node (lf 8707709974640019669132) (lf 190221820584018) (lf 3473755) (lf 1053968764158951526))) (node (node (node (lf 112710479126669) (lf 8191020976244990836744) (lf 112710479126669) (lf 112710479126669)) (lf 172627486793778) (lf 66528037642313) (lf 954873081225707592)) (node (node (lf 120409073868947) (lf 936831195261042710) (lf 120409073868947) (lf 120409073868947)) (lf 7822338331541218279556) (lf 9224480056518695862450) (lf 136355146301546)) (node (node (lf 161635054829607) (lf 8191237165519779430438) (lf 161635054829607) (lf 161635054829607)) (lf 1513271053890756684) (lf 3326241) (lf 1117002667207360584)) (node (lf 106114751783085) (lf 1826911) (lf 3244399) (lf 1130504670667014152))) (node (node (node (lf 9731940489) (lf 828747002958774280) (lf 9731940489) (lf 9731940489)) (lf 12953559197) (lf 130307900137643) (lf 123158993305676)) (node (node (lf 8117414157133615939732) (lf 1044942875085570116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535120437257) (lf 16712130793) (lf 98964503134260)) (node (node (lf 15637717129) (lf 8560289150480558047288) (lf 15637717129) (lf 15637717129)) (lf 186922681647172) (lf 3506485) (lf 981902374027870294)) (node (lf 12550824083) (lf 15101321377) (lf 14362402902) (lf 1130494776001740822))) (node (node (node (lf 46732801187861) (lf 7674674271766769500168) (lf 46732801187861) (lf 46732801187861)) (lf 864796144030826654) (lf 69826572574823) (lf 1008923973335646294)) (node (node (lf 158336117121052) (lf 8191291198819703324692) (lf 158336117121052) (lf 158336117121052)) (lf 1053962173398212802) (lf 1040505) (lf 8412724206189379584058)) (node (lf 1053944579064422562) (lf 2040023) (lf 3293511) (lf 1026943868799320160)) (node (lf 105015777091735) (lf 1603338648727339076) (lf 128654404042796) (lf 138004682457198)))) (node (node (node (node (lf 13221666949) (lf 720652915320291336) (lf 13221666949) (lf 13221666949)) (lf 1515703) (lf 1108016365787996326) (lf 116560715481146)) (node (node (lf 1515671) (lf 93468421619732) (lf 1515671) (lf 1515671)) (lf 14161633475) (lf 1666396739890462770) (lf 15033417824)) (node (node (lf 12148056227) (lf 13557383322) (lf 12148056227) (lf 12148056227)) (lf 14027448523) (lf 3162391) (lf 8486529204579442917448)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3514795) (lf 1117019159881777254))) (node (node (node (lf 918828892453707908) (lf 6051207670890045292552) (lf 918828892453707908) (lf 918828892453707908)) (lf 105015911276699) (lf 136904835915977) (lf 1026930675263766600)) (node (node (lf 981886983818403986) (lf 13557252236) (lf 981886983818403986) (lf 981886983818403986)) (lf 6912925769) (lf 2007221) (lf 9060728944)) (node (node (lf 11879637157) (lf 8781650069469870669862) (lf 11879637157) (lf 11879637157)) (lf 941365585509941392) (lf 3260711) (lf 981901274516242516)) (node (lf 12953460881) (lf 69825364451415) (lf 3424627) (lf 1130525561388253192))) (node (node (node (lf 10805715081) (lf 999883788799164424) (lf 10805715081) (lf 10805715081)) (lf 1564735) (lf 9224435015574619766954) (lf 13691125836)) (node (node (lf 10805829787) (lf 7231799298206673846292) (lf 10805829787) (lf 10805829787)) (lf 15638077641) (lf 2056411) (lf 8043681236124437119030)) (node (node (lf 15637880969) (lf 8781695136252470034526) (lf 15637880969) (lf 15637880969)) (lf 14832804037) (lf 3359035) (lf 1026938370301657174)) (node (lf 99517816152213) (lf 1859683) (lf 117658213859356) (lf 1103489670912180246))) (node (node (node (lf 12147990677) (lf 7231979435594699227144) (lf 12147990677) (lf 12147990677)) (lf 35738356228129) (lf 131407411994831) (lf 1035945571099918422)) (node (node (lf 10805813393) (lf 882790199426842646) (lf 10805813393) (lf 10805813393)) (lf 22280773700) (lf 991345) (lf 1116994970223247418)) (node (lf 20133027876) (lf 16711852233) (lf 3457357) (lf 1053965465624068192)) (node (lf 135802505322663) (lf 130307766132933) (lf 11543756844) (lf 138002266636326))))))
set_option maxRecDepth 524288 in
private def p14626 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ffc40a898f0fc207cc098853d0b92153440787fb050206cc0bc89bb100905ce0b980ab041505ce3f884e709ca137c26e84e1041620140b9819b02ee003c05f80a701b9082e0c487bc83eb01443ea4189841606240fa8189051215e40c4c2730312082c13084af094613840cf827504f21f4c14381eb040e263c3f287f305a600c428885c90a7a04c2139c20b04e606a44e1428989c209844d180c3041606a413c81fd03d609d413d89c9134a12aa0c4c189041509ce10587f11372137c27082610182003c4d180c3131e082c26e827504f20a240bb827b03d612aa105c26109be1374270820b0fda0304008881505ee014c401420b8dce082c4e484dd09be098427082730fce030400882f7064a1f6440487cd019212b2139c98f0fcd082e373827309ba137c13084e10c660304008820b05ed18ce13987f70fca26b43fa87eb05321fbc167802f805e04ca139c261064e18cc3f5801104e61f9a373c6e713922012373c7f1131e1ffc28587e089571f644e387f88417082c19280531385082e4c784af0946082c270805309ba137c13080c1001e05dc40484ab1356202a255c4a30956108440587fd0fb213cc0f986e68feb0c943fb87e5082a128c25584210fea13cc35949818ae21442401c26109be137427087ed1302200a4e1c26109be137427087f1100a26064c080c0936314140da4817879e0ce20fbc1f701f120361e880f8900f066c02a47eb89be137417b419d804e067402a47e9865206ac2444173833605ca3e9c4df09ba0c7c03387d305ed1f8e16982c28fa7003402a47cb835a1222319c4e109ba069c0bb801309be0c9c17b427187b60d0a130c26104e215e64e487e685270b4c016427180a2013c26e848904c21fdc3e982610fea15e4273827101da038414982610fda1f8c3f484f3050218ca2bcc2610fce098402781730f9509c613885788fa709c4077857984c21f4a138c5790a16098413887ec8fab013c2444271809e0214138826105121f8a285c1f30a8109c6130850b0fca13842a081eb04e2139c07987d513620a5a3eac54103e207ac13089c30fd5142e28582610fa91f760d987d7805614542a747d58af207cc3f6457984c21f92285c2610a821f92130c051009e137c26e84e104c21f542bc80df01d6263c4e487d7095b139425184ad0ff21f34402850b06ce0db41ee880707a219e23ebc9c901d620223eac7fd02ee004c17b87fe8f930a040da461b902a07bc408457984c2263c3eb89c90fb1098613085418a3e16742a081308a3f146401542618a3e037c074898f09ce13843ea87dd0f920a4c2bc82810c36098431947c9931e013c3ec81730f91147e0f9802b0a22172428f80e901d6205c3edc367011115e640681f30fb5061e2b5857882e71374270818702e527364cb80f4939713dc3c949c989ba13844e249c781ea021c0fbc5210a65063602d818d03ed271608881a302ed143e28785909387138414382709383040414b49bf89fe1e8a4ddc4dd09c226ea4dec0e904f126ee0ba8173001e013c139498f81ce263a4dcc19f031126de0e48261046d034602c80d093670c8c244499f864601524cac0571329086e270821a932f14cc28ac5c30a2906260c481f509be13744d889970512014c0d289b305ee00444cf87e68abf173c2af421b84ea086c13c49b580a209e24d9c4e109ba20140d28177001e267c3f849b189c208bc10f82708513138425784a301c60a241038278935b10543f245bd893e16f42d049ab882a1ff20fbc01b007106260fa809d03121f3404e81f6832b007401e418989c213740d28173031206524cac0170071142e18f8994805f14f42858511005d07de0fa818901da263c3f3418981da138426e81a502e609e40c481f702c115ce2e18572932b137c26e8994932f139c27084af0946081c14b82709303003c0bb41f583ea06544cb87cc8aa70c7c02a45218b861482286c50d0aa507d60d489ab09ce13844d6827504f207d414b80c90fcd03460688980935f172428f49ad835226ac4d6408d86ce02324d6c0e90fcd26ae27084dd022205da4d4c40d058d26664cc853c819303244d149a78b9214f20cac4e709c6138426e81950332069408681768ae317242b849a581c613840cf828b04e9268e27084df01792686288802a85131384071828904e9267e07482728a47148c2dc853e933b021c4cdc02b0a3e26662e485108a3b172c28e45bd8b9e16f24cbc4e109ba26424cac30705e9264e2868540931f138426f898e932306940b9498f80da03024c6c151052d260600c803884e7138426f80c084e309cc02782708b8f095c1da89808a1f143c2e3498b897e072c0f2498984a201fc4c3c4b9039a08b40f245bf8b7e127a4c2c52b0b1b17142c645998b32167c2b149838b16164e2e78592848f1384122824703aa05c22aac5c50aa92606081803701b10d160d2816e8637068c0b842e988ca0eac174831a86770cec023834492ff0d241ab497d8006004415b410f821e0434124497b848a09244bcc10d12ef06940b84975897e088c12981e28493138412445678b92159a4b9c25509dd25c62dc852292df09340e681e292db013400a496b865201524b4c32106850f1614c896887830f1402883c092d30c0418f82f092cf0ed42774965822205ba2e6c5cf0b99258e08881a3027925861dc834d071d) (q (ReplayFast.packedGroup 6 0xe341b186188c5f003400084bd09760aec3e846278c020b2402680410c4e0d0c47546278c4e0b2409b838d06c20b2430089670c570b3c4a346278c0200941b18613121a18660158511135e022218cc00d00020c62309c2c912cd183606a80388197012400480010196271c12680828c030ccc09b86008af30134024802309be0f1c2bc45fb8bf6183408d86a48c03140435d456f8046174c411830b10e9072e1b985d6826f0ddc3188441039604dc33b8201857e1a4209bc201026e072c284862b066618ba174c02305d1136611089cc85d30b4441c4275804a008c168884e839704dc1c58618826f08c41c182010396136c262813709b209d41c58642839711140e542ad805a0ab42b78512839711041bb8447039618fc35082bf0cf5072e22386010c8e072c1bb8075088e180434a800d00020aec211866f04020cb4154835d0b1e167417483e107ed0ba633f865b057e0aa4100832b009a012401189bd0d560b4c17483c31109180610084470a0a18ec333868d06ee0aa4169893c8397111c0e58201001a000432686270d61072e0e5838b04020b4c32645dd809a01241e441cb888e01240128023112618dc1bb80b10202177403b86010396094c11687c3109a184c42b484d804e008c42946138c2601340248025004607c41e4884c91270ddc449893d809a0124011800d00020f243138884922b0eac401489385960802358c2d300460b2c41846158992087426d44d980460b4c1688892898f11ac27741cb899208640e54137809a012426383c8811704dc291808a84eb01340258027081a122c13a893d081e24fa13ac413082a257a100c63109ae1364268804d009601240208027004a008c006800107160e0c1bb83c9122a0d0c4a8888f0c2a0804103844503a60aec13a895b04f60b3c108869d934600b2318c6b10466273c34e85090c61273e27d84fd0c551ac61bb84db098a273c4e882bf0d6127461c5864c939f1a0c27d86768d631ac427d86908c9b193427d863a939b132426d49c9875a13ba359c46b02561acc0f141cb804e00940e5820692770f9c20e4627888a0aea30cc63b0a12189a30ac6130c2a0afc2208618922b009c0128967127625440f8891492cf0134020834286070134006830307320bc22bac57505a60b02436c25112cd2176436824110b9271e065881092d7092c4b549c389c2092c27749bd855226ee1f183f6931f038c4c7401989d613a406c80d7003200f200ec01d007d26e612981e2936301d41ac49ad898a136a45cc8cf117207c446249ab82120a5a24fc49f0ac316441ab42398472113c2d28560934b16741fb49a38aba1462401c4bf100504560898115096d017602e825d00752666074824101711ca621a84310e511c86215842f084e1c82384c4ff09ee1cd2382c9970e1213e427e87048e131e9c2838708932f13fc27b85030e0d0fee1f183fa8fa71f4c160499380ca016445542c585a61f4c162498f834a01524c3c40f0585260624a81b492f703a412081a504dd25be120834492d709a40e9824292c7067c13c422d845a079240ac34906b1204603580b8857b069413b42b5856a001c15e405d80ba00f2407c01d06160a6415b480b894a1012359c4b308111ab635984f90d590e5e1df8396901308940f444cd899a0db2102c4cd04092016129812903d1200e12984ee8fff11d422847fd875a1fee05a839e8ff301dc06347f78a9605fa294c2390abe14a23fac1c704711fce086817086630cc417e47f187c6114a3f7c23109b51fb61a583948fcf069412089bc8aef15dc4c981328fcb0eac1d147e1803a00ea3ecc3b301b91f5616187d3930200b23e7c0e700da02e23e6c1ef010d1f0e03881cd017112ae14084aa8b97118c2e547bf933204ca3dec2e106850e3e2ca838e8f6f072c0f1428d851a13ba3d9c1a10381117e232845e8f6309d413b825103a609223d5c26d00a9173e07885ce8dcf0a7415d45cf835a25aa2e5c3e908bd172628b85190a6a14342e2c9b101f1170e4cb80f68b8307ac13745bf897213ba2ddc1ad091516e61ea83428b6b05e401e40d381a600e22d7c1ad04ed0c6620082ba853b0a7414d84b684130c642774201840212a410445ab89c225ea2d4c5c50b7d168e2e285a28b3f170c2d445598b8615622b6c5c90b6915962b685648a9715b42a5452f8ada14ba2c8c59f0b2116062cf85808a5b167c29645a58b7616ba2bfc5bb0afd16762dd85a48b13173c2d5456b8ad616222aec59d0ab9156e2dc855a8a6b16e429a456f8b9615ba29dc5cb0a75127e2e0849e8c6709344c34405897610120f3c4bf03cd04f6013813c848b1384122439f89be0e7a22fc4dd08bd0e8626f83a08747137c1d1439d89be0e72049c0250125100e25d8402881712ec20544078976101a204c4bb0811118626e846088bb137422e41e5897e07920f4c4bf03d1078e25f81e289b712e426d424389c2090a1d2c4df0749186e25f896e8c23009c4b1457983121efa2b4c1890f6d151e0c487b08a7b06243d544e783121eca256c1890f8512ae4e6802a894716ec2a3419384b211b40c9434f850206ca144c50501f109ce1e383c9069e0e8a130c59d0ad105ce0f88540819305cc40780c909ce0a3c25784a30fe2263c10287e10c362054408827d0c2103263f8826101be03243e742618fe205cc0c487bd0292) (ReplayFast.packedGroup 6 0x64631f804b009201040118009051a13bc0e0825d0322093c05c881c86230134020800d00020da419e407b86aa01ea0c4c2e9062101ee03d82cf03120b24013896707aa0dd41c4836513361f6c4008311126d0d961ea8027118a0d9c1b2407b81960ebc1eb835500560b4c1678027126a0b24289851d00f60c2c49c4355805614444d789a706a90f5e169804d009200ac28889af0fb6022446d836307910ebe16982cf0592012400483af074e0c241d980bb124d0ebe1be802b0a22269c4d782c9004e0f5c17483ae87af0b4c167835512690ebe0158511135e269c16981890592009c3188355118613bc067891c86ab022415f813281ab008c2dc82c9004a211c1aa8877059621cc06a8367001a00040e5856f05f20ada06ac3af0b72008c1aa887710f20f5c06a43118c860134020800106220cf402e830909dd17760068001062e17722dcc02b0a2616e41aa865b01960b4c164851d0be201ec46645f1861623321aac355075d16e628889af05a60b3c01289090be21f6c2dc45f1859e0b4c309894680f70104006800100760adc061807a86ab0b2430c407b86aa01ea186c3cd061917761af82b6875f032c03a8025004602c2067c0490082002400080cf0bba00e2158c3d905610c361e886008613003400083af0c19035609b86010af1032e02680d500820b241a183090196008c1868873059621da20fc02310c60b2c43343db80460dbe1e9888705962242186c30901960c32079c86f059621c206ac309019603540798023061a0f6c054882c81e7035418480cb004621cc43082cb07b621da06ac30901960b2401180f30ad21ed44178873059621dc1ec88230562107c06a82590c8d0ac62778155809a010418a833e81e70ac41db80f301960c241b7815507ba008c05485f1062a20622f8c2c906b50dbe1ec830d81520dba0aac2b10c7e032c1848155061a13ba2f6c02500462124165884a87a70b44313436f80461ac441a430d804602a43d641e1804a008c40d4155804a008c0f08155015220aa0f0c023059a0dba0aac02303c205541e941e186ce0edc07984ed07ba0104000830d00ba0c1c2f681e101aa191a2f6c02310650f4e0548838861b008c1e9830d06df02a4418430d89d6008c186825d04b21932186c5f1061a0dbc20485ed055217d21e9c02307a60934128864d9032191e004800106fa020a30cc3db12cd0d861f3840286130b4c16782b101960b24026804106c21864184862a8c330ac416480cb059e0b4c1b080a90c320dd4326461992ce23ba1b0c025121202a446f40cb859200340008619056e0d8406582b1009a0104012802306fa0dcc056833d0cce20ac41686471069199e01282d30c9a238230cc0cb0152186433583110ccd19ae45583011151199e18588f28c330b4c0118819061620ca1b6c577058d0c3601284b1094a0db2184c367061a0d0a065c0cb059200340008309056e0c04158802512ce0c341b3890a861b0dd41c483648613032c164804d00820d84184827111c50c26012802301e602c2065c02301960d8441782d311d5032e01182b1004a032c43b890d06ce1862065c2c90612008c169882f004615a431882e901950c26164830d00460034000835f056e0c2443a430d85920034000835f056e0c24186865b85a6252a326c3670bad191e1e883670ced190e0268041061e0cfa306c3b1056d177612780b8883f0104000860c87a7012c011800b02f205bc41042e9801a000425e84bb05750ac615882e9004617741e983d5083d0f4e2ee82e900460f4c20fc0a910f10f4e17482b10bba0b2401183d3083e0b2c054837d0ad21ed44398631019713bc06588568c7f0134011800d04171fac105441f85d21774011841e8bbb0b3c2ee4637809a0104182833e8bbb062415882e90592003400085dd07aa0f4c054837d0c6e0aec31884bb09de032c16989208c6f0b4c4a34631801a000415d8469056d177616482d30bba0f641be863101522522318c189001a000415d82b7097611a427780a90196248a2eec0a912a1170e2e1802a8b73251c1ea894885630ac42d7c1370af31a6427f86948a1f195426ac32f0d290da61be82b685d30b24026804105d20b4c16a836911f216e447e436985d20b241b4896705a623ac11785ae86d30b2417482cf05a60ac4020800d00020da41ea88ef07ae23941be83190576239c1f9802b0a26145c29d8535023a03dc0bc80c3007222aa1b4c8f711e20d6c18088f486b70134020833e85d30ac417483750bb10ba601188370af2008c01283d5106a1ac41be82c905d2003400082bb05960b441c4882b06ca0afc21e835a86cb1a0427b868286b71abc335867f06ca0da41ad850f09a915e601185dd106d0ac6164804d0082008c1e68601056215e41a188348c5f25c40444579879a15e2313c2cd110515e615882c9009a01041a185788bf70f9c20245798046180420fc0a910ed0ac615880a90c4d0ac630082c9009a010415882d5068623e220dc41f094a106a158c6270c020b240068001059e18bc4b388ef0c620d7c15882b90af2055447345798af204dc2d786370a02088c2fd463788da25ca2d7c02711d2009447080490a8200ac28581eb0a2223b44d385af0266105447d42b187e60ac420088e70c6e05e408e853b0a2600aa31bc041000200f445546318592259c01288e1026e))) (q (ReplayFast.packedGroup 6 0xe8215cc4eb09d20ac605a839f096a0922146c045008e05c400982f284df08ec35a81e10476090c13782f908de09d435e828d0af61624228845308e20f7c1f286ad098a10ec20c428d84ea1af417f82fd051a19c4152838b0c910a361bf837b0c920cb434b427589ee1b02137c46b0d461fc42d8858105fe0aac15386710c920de41bf86970a021af211dc1e104de08ec27c86b884df118c23381e104de160c2a584f9056109be0f0824308c60bfc11d8331049e0bf4197826f051a09d427f867284df090c11d833104de093a146c2ab05190ac62ff86a9023605fa146c28d0c820cbc15282fd0afa16344bf83750cf90a361c282b084df08ec121837906f60a3423182b108ce0ae4166832f054e0bf42be85a304dd0b3627f864a857310cc218864a84df0ff408d826e856313fc353428d89fe1ada127c2430d26119c23185f30d1e046c0bf85490b020bfc15382ab0c7a0e04334423b848608ec12787f10ffe17fc23586a8849f090c2d8858105fa0cbc17f84ff066208ec127828d0c961a9c34d82ab06f219ca146c5b10b020bf419782ff066209d4347863d05560dfc3344275870a0dec32082ab0c71093e23585e90be60e142fe423b849e11442d985b10a96160411d817c849f093c249817c849f15242c0849105f9090e12184690cbe13e4331424384861a8c27c86a88487090c127865f08ca1ad42fc87f102361fdc2d9424f88da197a121c24f048609d42368635071613fc3304243849e046c0bf85450a8615542c487f1048612741f081db0d5a13fc106828d098a136c21f863508ca1912121c11b02fe150c2c487f10a8a168c1fc8423084a10c4356828d098a136c283823104850a3635b84650cc109d612785e9071609be27f85fc849f093c137846708ca17aa137c24f086613fc282826f08da197432b86610fe216b42d189bd06f6193a137c5f70bfa17cc3f885ad0b4626f41bd85ee849f10cc08d817f0a8a150c2d1858907fa1fc415484ff0a0a093c23286b70cda0dec349424f8c9e195c1bd8660848718b4232862883c30784305423b89360bf2104c5050c15078627c860e8397093412140d380b2034a0e0c3e908c610120d8c5170055064619381a708b2121a0c5c2ab07f50626219842d086e1e320c1c1830e5a11cc398418388ee11d439341558492060c2d54133884a10cc218872a823b1c8c390871e82170fbc00a40fb82220c6a06ac32507360f1a067c2590d6502b623283f105ce117203dc10b0279017624180530909012e012802300f6035402e804b019e02b441e40cf85920134020834305a6009405689028097012c02e802500f60b2406782d301f6259c45b40fb81f60b2408e85dd062603ca08ec2c9009a01041a182c9059e055401280230a8e082407940fb85920b541698025009a01040068001067a03cc48b82b907e61004482802b0a2614ec08e85b5116d033e03d80250046206c011807b004a1ebc025805d0a8e0b2430980f31096177418682090a1d012e02e807b00960b4c3098025116e033c480405d80f60b2407d805d059e04cc0aa83d9004a008c2a384ef0562190c4594155804a0ba43ef4133859e0b24012835b026622cc06788fe82670094011854703120c0445a405d81f60094011807b0a8e1ebc099805d01ed04ce164815503c103ee012802300f60354079819101f6212a025c04b004a008c0058843103620ec0c5823b02dd03ee13a82c9079a0094011800d000202b41be8375107a0aec15b831907e60be441f80fb02b6211207dc023004a009c42081330046009402080010a6214e42c2811d066e206c0bc81b10072030c07d4133934e04cc15f85d683230b2403d80f3004a0b4c1be88b7101e244a079c0250bda0b3c169891081970d2c1ab407b859203cc006800103960df415b80d500f6032c0e0832b0c620c2418e819105d2008c42d80cf09dd086e27f84f90d85072e06a807b01e6032c0e080ad0592003400081cb06c60dcc1bb82b705f2086c18680890d32149c2b584ff066d086e01188648397035403d80cb015a008c43280d500f603cc06581c1061a19dc1b380d500f603cc06581c1061a16ba0e0c1910592008c0e08189104907060118888819703cc03d80d5015a032c03a82c9009a0104011800d0002070410d82b705e20d7c1be8373049e209c01e803b04ba035c1cd888f06ce072a127c24f0caa19441b38600849f0cb426a421b81e60c2c16481c100f603540568023001a0004413881f05a20c3441485d906fa0dd415d85d7057e10f42ed420b873602ea0e0c301062103de1ec84ee81e701ec07b80f28323012c024821b019103de0268023001a082c07b805d004606441898307062a1eec277419180ba0b24026804100460cf42e9837d0562175415287b881ef017416480230f5214f440e8825060618dc277405d8096012401180090016017440e8821047605bc12e80b880bb01040118001019e0174183885a81e70354079822f0ba103ce011807b032203cc06a80ad083e0a0413d800903820b2c186887f049e03dc0618859133221a2127c0230a661484043886910b2087e0f5897a838302b420f82810046220413d804b0092008c42e821f04dd064603d80d50322056c1ed41918046056c12782c9009a010419f834303820f642368190849f1f0416687b88383012c020822f0381) (q (ReplayFast.packedGroup 6 0x32a05ac227052102a60a884da808f011c1e540a381520a4204ac3ed021500662b585368017047c0938014800b001418d80050629001e19e80a2800b001c00282a7000e001427d85050f25001e1c1837703a60a34101800b0032045c186826f0662001c1f1834b012a13e43ad810d0dc502561f1875d0d961b9439c84c3023607142de818a80330064005c1d3051a080c128826f06620f8c005800706962624188823302020a5c0d780b509f21b243ad86e30236031404a40b58d96033408d80958a8a0602005c251076a0cc413781d3051a02d404a85c7068e129c25884b5048a16ac124835504da03ec00582e303c20ca421080d9014616b42c681011362035a0e9c38306ee0a3410189890a0a13ec18883130eca1d4437681c507c6130c1a4849f05520e2c39a410d877e043209dc30707f500660028018822f12e400283ad08de270a087c43306010436062838e819b1b943ae80cd0da5036e154849e81b30bd406c8784819b0d34062c1c5098616a201bc231006d02ce1dd83bd0ead028e1f1844e812b02d412887e50ffa0b8c1ad83c88033073425c825109c208ac0f181e508de16ac06684ee800b0cbc18c8331014602d41c5828d000a0774119826f012a16542cb858d0b4a111400384db098a032c00c810e81470e2c14681dd06320944222811709521fba04ac7ed000d006627c8094800f1dac27c8768800b0c6419881dd000a0cbc1c5850509f61cec3b782fb0e6900161978251016a0eb4003835b0032001409d84b507460c941bb83c8800b04340024019800e0cbc1bb83ad09c209442df80b506b60f2402381010031001605a8251065e0eb400383b7026e02cc0e984c906aa075c00280c501b6028c26d4117822e0d542d5800500260adc20342478952136a09dc249057a0912086c251016a0c6400383ad065e110c0e9810d07fe0314052832c812b02543bd40d988e61df2059c46904a204ec15980b2818b09441ad84e101b200640228047048e1ec40628272821b092412281a502190d96152897e800f02d41d6800707410d5e1f38406865b09441b242fb86960a94196835705f615fc2c74365822e16ac1aa8409000a13a406dc0d701b6016401e410d821a05c41b0c00500260ada0ebc1170b561012087c739054a1c72059c251022e11a42018405055e043c059416b855e102208bc4b307d60d52005c00b022e05ac02a41d5883a106409c8488816709440ea801501660d520eac1d503ae005218cc36107060c621b0c4f909f613dc1c1878286bf10ec4d6413b880604ec205435b809e03c412341dd897611a410e4037888226b2003c3ad03ba001c234803686ab09244bb8244821b04340b8430b86920c0615489bd0ac2169a158c4ed076602ec124410d87d60432134c2a906ad0876270886c8407074c4b582690992087407d820283b707140ed403784a20eac17180b503ba0e7c25884b50b56091420481a5061605c406c80370016263a09dc4b30b5503fe265813a806f00dc07f80d8853f12e44e141dd875a0944158411383ba0d542ab409587ca11e422640078602001c06280fb053e094405a80d900a60144175896d073e036c1238113094e02540518101040e09da180c00f00220c0209dc13b08390d562c8835c867b16b42d189ba866f0cdc27c84f70e9d0cde3a884ff0ea50cc619884f909f61d1a198c7510a0a1d22197c31506370c6427c84f70f050c6618a878509fe1e1a18ac4fb0a0a14043d3426f84de0c4e27d85050f450c46104830d8da213e436943098a02140c27b8702860f16442d3430387ce10f420c42ff92c2260c40a42fd88760d8217ac47508f21dea179c47508f21d2a166c34b0fda260c1ab428d859a141c284828c859b0b3427d84f90e010b3638385050e050436086840885730aa44bf412d856604b420442ab855613e427b87a0855726fc3d2421b84361afc27b86ba849f093c27c84ff0db10a9e3bb84f90ee90a363c284fd0e0109be3c084f90efd093e36b84f70da9071e27d85050d8d031e0e38529018d090e16a83d28477109c394420b869a0e5a0f0c3ad0599035607580d4839703ac105417f84462012064c4df09c202fc00884dd017a014417b80e9019105b60e681ca825f068c4b240c5851a001c01e403f83c208ec137846708c617e4351811b02fe150c2af87f50c4a093c01f88c9117e115412088d90572234a01fc24f04de08ec23186a303c2090c23385f9023605fc2a4858105fe0a9c32482ab0ce2150c2af87f50c4a164c22582f9025e247c49680c500360edc01f8393016a1a22097c24f04de08ec23186a303c2119c2fc811b02fe150c2af87f50c4a11540b6812f1266246c1208931057313c4360424f84de08ec23186a303c2090c23385f9023605fc2a4858105fe0a9c32482ab0ce20bf42a185930896115c15c88bb049e0edc1cd83930d11093e1bc88cb079e093a15cc26f08ae08ec23186a303c2090c23385f9023605fc2a4858105fe0a9c32482ab0ce2150c2af87f50c4a164c22584eb018a0edc1c9868907362464087812f803604ba062c2430bf205fc2a4858105fa150c2af87f50c4a14b42c982f906f2093c06282b90d120f3c1c940c58bca00fc062801b07a224ba14fc2f505e6004c14f87fb02e9001e0028007060305c402982f285d3105401742e78d2e13ec36042cd816a) (ReplayFast.packedGroup 6 0x2284072881900f622740ac88a304622294076889503e204c2047c09b1142039440c807b113a14fc4b88115112a0564451808f03e20e3a04dc0e510320b8407288190156226407388af00f62274028804306860f340a98163015e229414080f90a6615640d988a3013622540f98130836707b4153842b042102be1e680ab113201ec44e80ed112a02bc451828303ed058e05588990a7e14d41b8415380f6039440c80e702a606bc0b141538156226403d889d02a6228c14181b50a9e148404e889503e2021a047c0f1011e2292073c07b113a225c07380e9112a22940d981f3048d09860758896848f148c03d8131113906ce072881900f6227404381f102f3057c45140e581ca050613388a481cb039444a811581ce225a077c15b1145039603d80e38a162272070c2d5048d037e08a817680f701ec4508147028a04fc0a188af1032038c45180e50056229445685170a6a037c44c827f01f220341e688ab00a2010c1a1834105920b7417c88a7061a0ab203dc04f00f6228c0a4814b103222bc01585190a1a038c45288a901de2254070889905020d3c1bf889f02f222c4088827681df01ec4518149029622bc07288ad04c626bc3ed40e384c626bc1c8407b80f60a0c13e889901c6229203dc263135e01ec2a785510a2a14d401588190156226407c83cd0156226402880430722229404788ad07a20982047c0ef0f9a225203dc3851032098c4d7808f009e0e4445281b3072e050403d88af081a0de21cbc179103208340d782630ada159c047804f02d204bc0f7889f112a0444308817101de103420b844b115a22c4279847c870b098c4d7804f0156053444c88af06fe22c444f8111072222941a7817907090e4607680f1112a1f6c45642638a2214c42a6802b103202ac0a481451132228c450828301f20f340a688af028a22840a488a30156226414181b500a2010c24c82618f7a22aa047c267072e098c4508147115e037c44c8261011e2252131c397103207ac01585110ace099c452812f1146052c0fc88af112a09841c8412f84fa1f740978262872f052404788a3112a225c07480c71149039607780f101ca225413088988727052c44e427185be09c21c8c89901bf037c44b426781d2225a130c261114a099c40c802b112e144407589af071f0234456426184c222c4027838f114104be11a8179025e227a1c7c819114a0a043ee8179113e04441c2c17108b222a2130c819114a0984450848f0fae1f22130c819112e03ac452826104cf07bc1c04261914a22b4279851f04c2099c13f83818286228a1bfc48f03690ce60768092858b0b6c016851b0ad614442b6837f116212342078339058a22a419288ad077a11ea1bfc2db005a146c2b58329115a125c40b4369829a051c20b881906d206ac245437b828a0534450825d115d0c1e1b383071159031e055889903de09fc04385250a4209842ae8533018d03d6098853f12e2021a063c20f04c6031c07a408b83e6022a1bcc2d50fa90dce206848a86e302bc451828301f10dae04e889486d303741adc8b1068f0c9c454405f80be264c40c834700590d5624c8338868f0b4c0558818867b227c4bd889686630dac1e44135826a269c4d0432d88361ab2159c2d305d1097612e8981092a103c16882b30b0e16dc19c84fb08f50ace24a840f05a2167c281843884bb0b442a78573130d037645082d3092a00b428c851b0a1a15ac15981b4806b097401a80dc86371efc0154083803e020a18cc07101710c5616982cb110d08e61f282388627042414840ff88460f9c07f4163815e058a186c89b07ea229a183c3d512d1094625284a904a10926234840280b700441a887e504920e7201dc05b007507de0f881f685ff04241c642fb89f21d1a17ac5bd07ed0b8e27c8752858713e43ca403d897a137c1d484ee802f005c01e42bd86521f2a159c5090671085e10b87b6854f07b409a42858826091a13bc45902e109ce0d381768193032427342378086014419f41c9839208da124c0eb017107de0fb8086848f15dc161422187ce08820b6c24b023605b4403828e845708ac094824703c613ac124426b83a6005403e81e4849b09340f3425183c613ac20242499016136a100c2530401088621e8404842b0bbc1ce4207842a262a100c2150f6d04ee26f8914804300840eb41378b320e42079c0df0171013636d86df0dba0bfc370404b83460152020c28509dd0036167895c800315e41c5863b000200341bb86768003000401380250046210416a8249120d00361b38136800304dc1db8027004a000430b84c9044213641038441088e12d4348863b099a0afc33b4001800207c4025838b0c7500061c5804d00820d0c31d800d000203cc1c18377057619dc09d8200849301340208447068618ec2208691088a003400080f3057e0aec1b88676848b0d9c101413b87ce009c09d418184b60602096c46d0259077612681dc846307b409842038c5e15d20dbc2590246078a0ccc199032e06dc0bb403d80ae00f2082c257020a1f620f0c4cb0839066e0cd816e83bb07340f241d785320052023c043008d074e0e781d10029062e1a48754830301fc0f4413b8876131420e411b84d61eaa08bc71109f21c4a086c7f302d9042e022804304ed03ee214879a81af0d2c1a48756819b002c0f140cb8e6e13e439940c58276)))) (q (q (ReplayFast.packedGroup 6 0x25a2016c0f1079100a623581250441009e1298206804b047411d81330e6500660e6824c801300a4016889d004a2254013804500322064004807b0f8e1f1444f88a9112e00ac0888241133214444b789c5018226bc2338399010e00d402085c0805b00a401788a1006609ec01685170a32012c29a850d0b8a2262025c0270012040c03240338052006440c889f112e087c2a0402f8052009444a8019103205cc2a088a303d60a1c19e4029804a225400c8819114a038c01288950032206401488a1114a00ac28889af0f9a0e02016c01900562062014c025112a2294013802d113200a444e81f30262269c288805e8053009c4528029005a22644c9889f0c22006440c802b0a2215c4072402d8032206444b88a9004a2254004807b050212ac01580c30a22145c05c81cb0ace26bc29a8235115a022407c83bd04c900a60128895003220640f5899c804b009c0128067115600a41b1801910320b4c3e94025804a1444016889d003200a41b18027005e00ca012c02d113a00a41b1801910320db40128293115500b600c8819134200a40488363005900ce2b882c6805b15c44d480e68053006440c800900f6024c01488a1005a22740fe81f9114a228c01585110ace07ac00c812f103100b60148027003200b4017c025013201a2016c0191032002403d80328053002403d809303d6006440c804b0a822272013c027113a00a4455802500322064004807b005a00bc1b18033812607ac09a4025882a0092017c0291156009c44e836d021600962098025116100b601488ab004e227400c8819005a103401788b101c20092017c0191032009c44e8895005222ac174810b05920c1a016c027113a00b445884150d5900b601488ab004e227401284130d5900a6013889d0032206415982d3116201cc017402781da009c03d80291156154c4544029804e00a403d802d115e015412e835a805b00a40d78019103203741b488b0805322840168029115e006440c814706362272016c04b113a00cc20a802d11621ecc1a384151162068420687c70f8a121c23384ef030a227a019c06d005b00a4025889d00c222ac13d8019103222bc0ad88a305a6023c01688ad0a22145c4d385350462203401988a480db13b42748029115e0544025889d081a105445887b300da065a030c025082a22c2025c0af0053006440c807b0096022c44e80270052103c458804700c1022e209804b80322064025889d0052006440c88a9063e018616288aa80970064070881880670a2c44c4019811622bc03d80191142051444e8023006622c4023808d115500ce045801911420514457889d082211c41964019803222ac0198061011622bc011807b0826103c44e88b10356267a019c01911560184045802300f61ab444f88a9063e015402581a70835006604d889d029202ac44c809d112a228c141808b115e008c12e80c71162229400c83d1115a00cc2e7401985a203e400c83548137022c457808d85a20a12045c09d112a05340af889d114607c407a402980f6067403388ab028600a2031c3e908110096457802500c6052c44e806110320c6c039c40d113e01b60c888a880c700944578393115e00940af881900c62264191800905be0d0c1e6809f112a142c2e188a50186019644f8999112d018e032832304e10096451806311420cac012899300c2226440c82830b9200aa012c8a3064601ec039889d004a01b402a40258046009440c8173112901ce03d80270096227a031c8af01de01ec4578147113a057440c8173112a0094023c0670135002602380b7011a227420a800906d9011e004808d113a018c44a806d1162105404588a5034a227a004c363022a01cc4568897001201ec45483250736011c02a411580e622b444b807b00a622a41cd83ca811b0234076c1a3113d023605b80ed011a018c44a837b04062062076c08d01da20641bd80b7816e22c2076c363011a0b4c03988ad112e004403d88a9005a0c941cd82f10a360f0c17c856b079a0cd2046c073115a225c004807b11560c8402a8061103202341b183d507860e6c454408d80e622b444b87d3059e22a4453839b078901ce44b811500e607ac3f3889e80e703b444e81150352018c44a8367112e01cc038800f0f8e1f140468527030e227c45482c7048210344e2813d08b607fc25b4115914a0454031889502820234293818701da22741b3889700e2003c44f82c70346103405b813d116208142798684822b05040318895011a149c0c380ed113a0d9c08a82c0828303b444e8063112a0d9c0f581ef1146052408a8819005a146c0738187135104560a58149115e0b5440c40b7912e0044007889f016e22a2085c41506d903b6031889506ce225c008800f06da1054458889f1152069c05bc32708b205dc05b82f681cf184444f406d834e227a031c06d112d00a6014807b028e22bc16d82c5005a067428b8063037e14d407380851129039e451889900f6039c452827f101a03e445683cd0661039e0fe810a810b021405840e5881a1f8a057c147115d026e0d0899e811f023c0a3889c811f057440c807b082a22c419481a100aa009444a817301dd01ee03d889d011e22ac04d881905a600bc20a88b100a2013c1b9409b86d6026c1b382611159026e0a0808f1156080c40c807b113a022c20988af018e05e2047c08f0136) (q (ReplayFast.packedGroup 6 0xa5c02fc18d11a1000e017805d044a094c00186330c360166052898c800703640298059000613e438e4003844a094c0018297020a019c053895505a621f2001c22501fa0294055810701d221f4169800280b31dec3ad82bf0e3500be112825300be138431981cd0c3601f405280a7012e028c14b826d02aa02ec0a8850504a6043405a8297005e0e6406a85bf031e11bc18280ee805f253c017894d00b210a427d879c805f00bc00e405f844a094c02f809300a6094c112802900ba02bc1a189210666060c492405f80be089412980a90952135c4ba81e5014a029c04b80a3052e014c033818d00f2233c00e8735077a1c42054c22509b602d4054411385a60b2c43940a980ba0894129808300c2003c00981750152043627d87348153089421180a901e20c0427d83490ec903c627d879281531d44179894280a7014c4da405f844a094c02f809381460a3c0f281e9095202a202fc0f1012600b2003c1e503d212d40e184b302320e9415082a3000e031402f86f6818b0c04062818a800f001c3a040d7937616842c9810d01ae0c02086c73d12c21cfa082c25300da0a5c07fc1dd03d200a40c688bc81df007403c4099813210cc216878881d3024c1a140e3844a00dc1c4842306ee094c052829702a226e43db81c301321ba43b087970f1e1d3426183e105520d2417a40998a0a1d643a2877901321dca069c7190a0a1cba05ec77f09f61e8a000c259000204ac06781e3010202f2000c12b08da079c00084b302d5000609581e7000212cc09640cd89be2722063c2290252186a05ec2af01cd027e26e80d2813703a405e4087847a027a037c1fb00dd01ce11481b7018e038c09181bb0326271404f816101420a5200fc4d1003e10f409485fb09d60474114861b04a207a4181893b027201cc0fa827901ba0cba039c43d127604e418183091366029404d401f811213fc0398375001213441c384f70e120aac19b876506161e4a00cc1cd097e1b9c00f81270031003e11480e701de003c0664083824e02040224009801201ca02fc77304721dc2004c387001100a602480e910220792004c709085e10dc08d807306fa002200ec2d105aa21da004c12f005203fc004812f0252108c097800906ae17ec234836109a6017c00e82290c3605d4463404b83ea09e2004c9970e12002408c812f07ce021c2688423086e093c27b832f09a61bb40ed85570b22012c4bf83750ec9012e15182a504921cea004c709025e108c1ab85fb08d210dc00484230bf611a427583570546021c268824f09ee0cbc26986ed038a044c03a804b0209002621b8083003a134412784f70d8e01dc004404f809e09b4086412f89ee04bc39284370f2504be21884350e69028e05280a2824b13441c6408789fe021a07fc4d1066d021e043807309ee1e7421783870e69021e07f8086823b04a410b409b8bf613a40e0809b07b9046e27b879c810f01cc08d843509a20e1c043411b89fe272a08ac22f1355044604e83bb077e1c3a085c4fb0e35021e27b808681971c2406540878e4a021c39a4103856a0a8207dc47f09020152025c0af03290006000804a812b000404a40f58002154a010c0010041011e000804681e700040b640ef800209aa076c00103ad03ae000811a81cf00040e940e58002173a02ac00100a9038e0e68229036d018612a81bb00c2031a070c22304a606ec09180c702d2037e050829680c3029414b40158002018410a8014819b000406640bd848202f206ec22504a60c4a061c4690185034e23280c38762200a000c0c30002141427d86be81330aa41f0809881870e2410d40b787c210941fb40af845e06fc057400d816e003444840b984a60a5a057c107052d027e0d280b88127014c13c40858dfa13fc37d407992ae254c487824510f501c622e80ae80c30d4c1a8801480b70c5c3f040598eea1d7c1de879280af0f5419d4051813e0f72024c0e9047e0c62021c04300a20d0a011c3bb07721c4a00dc3f105de1182005c4f90ecd000e0ee800b0126233400181e90246006a001c8cd0046002c0ee825901a6000c079892080472334024825900162654058401b8016006c01180388093002c0f488cd0036008c09180388047002c0ee802301262432011c05900ae021200bc31900e201241d5805b03a5002e06188eb03b2002c43b802b0a26147403c400b84b607a409181e503a2077401188cd002e002c0308940818f096409181e881271f3c490406780ce0d0a048c0930121030628386fa817f0d2c09b81c8810725f404140b98952128425784b501bd01be037833880d701ac1d1407180e202fa044c38306fa0cba002c089000902de168831480b70b9402d408f80ce023a05ac445045502be12a8198813f0e9c158409d8e1a1c5c1de8714800b0014236821c81370f9c49d87e90831026615c89a50b1d024e049879b08f21e82049c47508ee1e62048c79f0f4e11cc3d2408f86460d0a046c161011706a409e408988ca0872031c46300c5021e21984310e6d01ee0df829680e71344197406d84a602d2035c0b9017e03ac1ce401f803e1b9a034c06b0175019610c898a804b00940c48065086a10bc3c5406583121e441f9818901f50186009816f02ea069c056405f84520602025c25903a6079a022c253101101061dc8764806b1da4059876e806712ec263402f80ce) (ReplayFast.packedGroup 6 0xad423280ad0276039401180350062222a008c25f004d002e000838904a6020c00f800f0076088c26d84a903ca028c0528011094a13440df812904f6076400682b500421194056813b08be002c072809b0056084c2ac853310a2007444583d1111100ee19d808f0159007e111825302a226ac00f838c806b145c2ad82131299009e17782ed00460134075802709f21bcc38580bf0e2d007e129808302a2007c09180af0072088c14780a5045a18cc024825304460a3c08f8123068a22ea00fc253044e0a5a00cc22709b612a44dc4009844a094c01a829080070894129801909b6029c254822c800300041c4800880030e3400f8223000226b405a8002803f000400f83890555007e129801f044607a4000838d016a038c069401f8002094c0a88223135609ba004c0010555000e0698099017900060008003044a094c00b822509a2094c0a78028800708940008253001226e43db81cf0006007c0b48165037204f2014c9ab0719000e0008003044a094c00481e9010226e42578125135603740618087009200ec45d40098252000426882ff0246049c000801f0012000c256822509a2094c13d84bf03b20e341e689ab01ba063401a897903be01f401486e70042133c4a781eb041e156429980588053094c268838d0012000c25f8709095a003407b846f060a223416789448007134400f8448800300041068253008e07a405382530002083402387b70006186c4dc81cf005205a40b281b9027a0e3425984a901ba014c0ea4047825200041068253024e047c091804b13560374084814f027e00d44bc81df04f6000408483cd03b2084c2ac85330052000c02380250122017407c892a808f094c000820d0212037401a807d135606e4014805b07da106c0f089b303ea011c15e805080b725b43e5841a80b303e4460404b80060e32014c2530002083402c87b71372073c0f48003009610f401480b90142001a014c253041a07a40ae80a504f6076410985590a66083430d8253071a0f3406e802900560072025c2530006012c00080590006051c2248253041a1edc4dc84b30952186c1c680dd008e108202cc00302a2013e129804b822a0e32010c0210532048415d4047835a012a011c111013a008c38e404389f2141438e403583ca01bc058400380020834129803509b612a40f181e50006053c06f403382ce022c147400384a60004106803501c2136c25481e3024e07940198003015e029400780a304f6076400082130ab6145c018800104a608340f18979052e07940218155009e03cc03482eb10d5010e1068253008500d6000820d003200d2009c389002500d60018001006a09ec0ec869d042500d6001827b0002083412981d9042615642998047137207a405280a3009200d2023c08304a602bc10680610072054414b828f014a18cc021c029103900d6020801c80070e24001400d84860032015c2130ab606c200ec0f910a1001e046828e8007000c13d8001041a094c0ec8083015e084c2ad8517000e136c07084a70952129401c800f03ca029405380a3052e067c00e804301ea0a8200ec36f003a0b5c16d88d6803b237416c88d4800f0834003801984a6055c00bc0a703d1001e12980af010608340308039002e05444dc81e90146012400340178106094c057820d00c200e414b828f014a18cc4c880291175004e12980af0086004c0a887b70c3607a44b180a28027010c1298297051e0294319806501d1001e015881c800702d415a827b0002083412981d9010602bc039821300720aec2ac855b00260a642998517000601cc12984db0952079405280a3052e067c0b888c880070834129800302ba02ac14b4003816a0ad400384e5075602d404182bb056a094c10684bf09ae0a7400c80170005001e05a8253056a001c18780c90b7d001e05a808305760a6412980af056a01cc01c831d09c60a6c008820d097e135c14e8019002e01ac001c00703d20294015827b10a20a2400183c110bd001e05a808305760ad400b84230532094c01b82a3041a04640ef83c1000e017c06b80f0800f00742398505000d00762828743018a1dc2005c01d001500ce068807b007100be089862b10ed009e086871a801721ec1698952800700bc01a400180060e240658003004e0e24019804707ce0e2406e8253044a26ac0d780ff00ea0204053856901860b8c00080590015000601d822504a6033c235812b00020d8430d8273032d01661a483590b1e128c27c817d0d9d011e19b8047021e0b0a023c349001500ce12982251356024402e88130066030c0bf808100762342019c02508922562013c38901ba097c12982251356042439987630e9e03fc1a4807500fa020405383590ad2163c2c5859d094617342af87a7098201640138791006611c40fa8047057a13d41ee83bf074e1db2019c09504a608944d587a7035e00043668033040204640bd40338dd626dc06386fe8003089412980cf08d604ac00081bd00660adc14c805b06c2186c03840278552009c1fd81c3023225d202cc7630e660afc3cd400380060e32013c3e301b5000e112825300060804013805909b1000e01b800280bf1c6c3a380c50ee900d63ad8785077e00d2020c505021900be05980410069000e112825300ba00bc06c80670006028c147805f03d1019e112825309b612a44ba81e5014a))) (q (ReplayFast.packedGroup 5 0x1fd400980050cca0b343fc8011043a177a002c38300360d34119837707160e0c005859b0aca1fd4009852f0b2a163416687f90546001435682bf0081001625c82fd001a09a41b285e3000a1962007c00b0b2a163430386030c0a0d3413482bf001e1822009c00b0b2a163430f86210c3a0d2c13482bf0c46003e1af86ac80171fb44b086648013001c34d868706ee19e41a6800b00020c4401f8395053e166c00485650fe9002e34f800b06ee19e2005c4e9041616542c6838b070618f400782bf12fe0ae435682a305fa1a3a003c0150972002c000801306220ddc1c583830cf218f4007803f053e001c1d585e10cae1fe44c283648027002c00084b90026006400381c68027092c01f829f007a0eac1048013003713ec33a401380ee1fe4295858d06ba20541c5801186ee0044329400b80020b9c00982e70972002c01f800706221fd42b1852d0ff213e42f3400b801614141734019800200fa00bc4f90d89005636284fb0d35004e2828009810a002406086ee80170e0c007400986ee1bd41c5838300261bc400784d70882002c37c858f0b3a111437b80090df5004e1c58233135a1be437a82bf0de1002e1c586f1001e0ae400586f680230a9408b400f85f61d22006c0cb001a0e24021400d81961cd41c4810a801711143f74009855202da003c2570199000e1c4828c8003000400183890e09000e146800180020e1c000838b065d000600183750001000e19783770003001c11180030002094c0f4814f1381001e03f800080070004080807f0011000604482530446000400b8001029e088c129800300510006005820112ea073c11182530002013c01b80068003020c005820112ea039c0e781d10966088c30d8001037e06ec0cd801b002a003c0b2801901960e3404f80dd002208dc006400f8106002c4ba81cf0446186c0dd800f037e00e41c680dd0092004a00dc06301da172a009c1bb033622ea007c00b008a025c05281470376020c0df80390446186c4ba81cf0336080407381d1096612d400081d9002600dc05a838900da0124007801505420bb42dd4015856a03b422f400f89a201d413d80ad08c2006c15a82ed005a003c02680231171003e017802b10a9002e08f822304a6007c00589ab001e0e32008c3f10352022c02a80fb05da106405684a70205003e30a80370065002e094800b027e06fc00f811f01060004129838d05fe027c00482b500fa003c0658011004a003419f805707b208dc176801500d224a4167888c8023003419f83230835002e0df801f0252020c111800104a609ec0ec84d10c2a0e2426d84a70952129400781e500ea028c00580110542) (q (ReplayFast.packedGroup 1 0x6002800300020e24002c0170d790006003800900021b1427d80088003000400284fb0d1500161c1803f071608cc1bb84b90016166c2978565001e) (ReplayFast.packedGroup 0 0x609d4000400389fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14626 : (runProg 6 (evenMask 217) (s14626,get4 s14626 0) p14626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h35 h64 h76 h84 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have good : Claims4 f s14626 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6438,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1388,Z2602,Z4266⟩,⟨⟨(R u76 Z480 76),Z6851,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1614,Z2864,Z4614⟩,⟨⟨(R u76 Z796 76),(R Z7183 u13 13),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1951,(R u64 (R u62 Z3276 62) 64),(R Z5635 u120 120)⟩,⟨(R (R (R Z1102 u6 6) u30 30) u54 54),(R u108 (R u76 Z2283 76) 108),Z3677,(R Z5849 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6719 u6 6) u21 21),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1429 84),(R Z2665 u99 99),(R u5 Z4387 5)⟩,⟨⟨(R u76 Z583 76),(R Z6890 u6 6),(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1706 u99 99),(R u121 Z2953 121),Z4674⟩,⟨⟨Z899,(R Z7357 u13 13),Z899,Z899⟩,(R u71 Z2012 71),Z3425,(R Z5695 u120 120)⟩,⟨(R u71 Z1165 71),Z2345,Z3775,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z6751,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1487,(R u84 Z2701 84),(R u5 Z4491 5)⟩,⟨⟨(R Z651 u69 69),(R Z6944 u6 6),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u39 39),(R u57 Z3030 57),(R (R (R u5 Z4727 5) u120 120) u127 127)⟩,⟨⟨(R u84 Z1000 84),(R Z7647 u21 21),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z2080 u120 120),Z3505,Z5768⟩,⟨(R Z1232 u120 120),(R Z2448 u127 127),Z3840,Z6022⟩⟩,⟨⟨⟨(R u71 Z367 71),Z6783,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1566,Z2771,(R u5 Z4547 5)⟩,⟨⟨(R u71 Z736 71),Z7048,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u108 Z1862 108),(R u126 (R u121 Z3157 121) 126),Z5447⟩,⟨(R u84 Z1017 84),(R u108 Z2177 108),Z3594,(R Z5811 u120 120)⟩,⟨Z1326,(R u57 Z2509 57),(R u5 Z4095 5),(R Z6212 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6484 u21 21),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1392,Z2611,(R u5 Z4291 5)⟩,⟨⟨(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15),(R Z6869 u37 37),(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15),(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15)⟩,Z1638,(R (R Z2875 u120 120) u127 127),(R (R u5 Z4639 5) u120 120)⟩,⟨⟨(R u76 Z803 76),Z7249,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1955,(R u64 (R u62 Z3280 62) 64),(R Z5652 u127 127)⟩,⟨Z1108,(R u108 (R u76 Z2287 76) 108),Z3696,Z5853⟩⟩,⟨⟨⟨Z141,(R Z6729 u6 6),Z141,Z141⟩,(R u84 (R u76 Z1434 76) 84),Z2669,(R u5 Z4427 5)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z6895 u6 6) u37 37),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,Z1726,(R u121 Z2957 121),(R (R u5 Z4691 5) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z7375 u13 13),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2023 71),Z3451,(R Z5699 u120 120)⟩,⟨(R u71 Z1172 71),(R u126 Z2380 126),Z3795,(R Z5954 u6 6)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6756,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1498,(R Z2713 u120 120),(R (R u5 Z4503 5) u120 120)⟩,⟨⟨Z680,(R (R (R Z6976 u6 6) u21 21) u37 37),Z680,Z680⟩,Z1818,(R u121 Z3048 121),(R Z5295 u120 120)⟩,⟨⟨(R u84 Z1004 84),Z7745,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u57 Z2086 57),Z3533,(R Z5773 u127 127)⟩,⟨(R u57 Z1248 57),(R Z2452 u127 127),Z3866,(R Z6036 u6 6)⟩⟩,⟨⟨⟨Z386,(R Z6821 u21 21),Z386,Z386⟩,Z1580,(R u126 Z2815 126),(R u5 Z4563 5)⟩,⟨⟨(R u71 Z745 71),Z7102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1905,(R u126 Z3207 126),(R Z5503 u120 120)⟩,⟨(R u84 Z1022 84),(R u35 Z2209 35),Z3611,(R Z5820 u120 120)⟩,⟨Z1340,(R u121 Z2538 121),(R u5 Z4207 5),(R Z6252 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6548 u37 37),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1419 u12 12) u20 20),Z2620,(R u5 Z4319 5)⟩,⟨⟨(R u76 Z529 76),Z6876,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1655 u128 128),(R u64 Z2886 64),Z4654⟩,⟨⟨(R u65 Z849 65),Z7267,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1963,Z3351,(R Z5677 u120 120)⟩,⟨Z1116,(R (R (R Z2318 u13 13) u46 46) u61 61),Z3713,(R Z5860 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z6740,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,(R u84 Z1438 84),Z2677,(R Z4466 u127 127)⟩,⟨⟨(R u76 Z593 76),(R Z6900 u6 6),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1755,(R u121 Z2961 121),(R Z4706 u127 127)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R Z7533 u37 37),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,Z2044,Z3469,(R Z5704 u127 127)⟩,⟨Z1197,(R u126 Z2388 126),Z3808,Z5964⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6764 u13 13),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1536 126),(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),Z4518⟩,⟨⟨Z689,(R Z7000 u6 6),Z689,Z689⟩,(R u35 Z1824 35),Z3071,(R Z5400 u120 120)⟩,⟨⟨(R u84 Z1009 84),Z7760,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u121 Z2126 121),Z3548,(R (R Z5787 u120 120) u127 127)⟩,⟨(R u121 Z1271 121),Z2463,(R u5 Z3923 5),Z6138⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6834,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1601 u127 127),Z2825,(R (R u5 Z4579 5) u120 120)⟩,⟨⟨(R u71 Z751 71),Z7149,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1919 u69 69),(R u64 Z3220 64),Z5525⟩,⟨(R Z1072 u69 69),(R u108 Z2271 108),Z3642,Z5838⟩,⟨Z1349,(R u121 Z2550 121),Z4218,(R (R Z6272 u13 13) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6713 u6 6),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1424,(R Z2660 u99 99),Z4350⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z6886 u6 6),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u65 Z1692 65),Z2897,Z4666⟩,⟨⟨Z864,(R (R Z7308 u13 13) u21 21),Z864,Z864⟩,Z1969,Z3357,Z5689⟩,⟨Z1128,Z2330,Z3739,Z5864⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6746,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R Z2691 u20 20),(R u5 Z4475 5)⟩,⟨⟨(R Z646 u69 69),(R Z6914 u6 6),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1761,(R u126 (R u121 Z2992 121) 126),(R (R u5 Z4719 5) u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z7618 u37 37),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z2055 u8 8) u39 39),Z3488,(R Z5737 u127 127)⟩,⟨(R u84 Z1213 84),Z2402,Z3823,Z5998⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6771 u13 13),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1544 126),Z2761,(R u5 Z4531 5)⟩,⟨⟨Z702,(R (R Z7026 u6 6) u37 37),Z702,Z702⟩,Z1834,(R u108 Z3117 108),(R Z5417 u127 127)⟩,⟨⟨(R u84 Z1013 84),Z7768,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3583,Z5798⟩,⟨Z1288,(R u108 Z2491 108),(R u5 Z3947 5),(R Z6188 u21 21)⟩⟩,⟨⟨⟨(R (R (R Z461 u2 2) u9 9) u12 12),Z6845,(R (R (R Z461 u2 2) u9 9) u12 12),(R (R (R Z461 u2 2) u9 9) u12 12)⟩,(R Z1605 u127 127),Z2836,(R u5 Z4595 5)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z7165,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,Z1924,(R u64 (R u62 Z3266 62) 64),Z5567⟩,⟨Z1076,(R u108 Z2279 108),Z3651,Z5843⟩,⟨Z1375,(R (R Z2582 u54 54) u58 58),(R (R u5 Z4243 5) u120 120),(R Z6304 u21 21)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6460 u21 21),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1389,Z2607,(R u5 Z4267 5)⟩,⟨⟨Z491,Z6858,Z491,Z491⟩,Z1623,(R (R Z2872 u120 120) u127 127),(R Z4618 u127 127)⟩,⟨⟨Z798,Z7197,Z798,Z798⟩,Z1952,(R u64 (R u62 Z3277 62) 64),(R Z5637 u127 127)⟩,⟨Z1103,(R u108 (R u76 Z2284 76) 108),Z3679,(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6721 u6 6),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1431 84),Z2666,(R u5 Z4399 5)⟩,⟨⟨(R u76 Z584 76),(R Z6891 u6 6),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1712,(R u121 Z2954 121),(R (R u5 Z4683 5) u120 120)⟩,⟨⟨(R u84 Z901 84),(R Z7359 u13 13),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2013 71),Z3427,Z5696⟩,⟨(R u71 Z1167 71),Z2346,Z3778,(R (R Z5870 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6752 u21 21),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1495,Z2706,Z4494⟩,⟨⟨Z652,(R Z6966 u6 6),Z652,Z652⟩,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u39 39),(R u57 Z3034 57),(R Z4730 u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z7651 u21 21),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z2081 u120 120),Z3527,Z5769⟩,⟨Z1235,Z2449,Z3854,Z6024⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6785,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1574 u15 15) u23 23),(R u126 Z2803 126),(R (R u5 Z4551 5) u127 127)⟩,⟨⟨(R u71 Z739 71),Z7072,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1899,(R u126 Z3197 126),(R Z5491 u120 120)⟩,⟨(R u84 Z1018 84),Z2189,Z3595,(R Z5814 u120 120)⟩,⟨Z1336,(R u57 Z2512 57),(R u5 Z4099 5),(R Z6236 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6492 u21 21),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1393,Z2612,(R (R u5 Z4303 5) u120 120)⟩,⟨⟨(R (R (R Z517 u3 3) u9 9) u12 12),(R Z6871 u37 37),(R (R (R Z517 u3 3) u9 9) u12 12),(R (R (R Z517 u3 3) u9 9) u12 12)⟩,Z1640,(R (R Z2876 u120 120) u127 127),(R (R u5 Z4647 5) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7251 u37 37),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1957,Z3318,(R Z5671 u127 127)⟩,⟨Z1110,(R u108 (R u76 Z2288 76) 108),Z3707,(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12) u20 20),Z6731,(R (R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12) u20 20),(R (R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12) u20 20)⟩,(R u84 Z1435 84),Z2671,Z4442⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z6896 u6 6),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1729,(R u121 Z2958 121),Z4694⟩,⟨⟨Z908,Z7488,Z908,Z908⟩,Z2030,Z3454,Z5700⟩,⟨(R u71 Z1174 71),(R u126 Z2382 126),Z3801,(R Z5956 u6 6)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z6759,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u126 Z1530 126),Z2719,(R u5 Z4507 5)⟩,⟨⟨Z684,(R (R Z6979 u6 6) u21 21),Z684,Z684⟩,(R u35 Z1819 35),(R u121 Z3059 121),(R Z5297 u127 127)⟩,⟨⟨(R u84 Z1005 84),(R Z7754 u37 37),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u57 Z2089 57),Z3534,(R Z5780 u120 120)⟩,⟨(R u121 Z1265 121),(R Z2453 u127 127),Z3868,(R (R Z6040 u6 6) u13 13)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z6823 u21 21) u37 37),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1581,(R u126 Z2816 126),Z4570⟩,⟨⟨(R u71 Z746 71),Z7132,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1908,(R u126 Z3208 126),(R Z5506 u120 120)⟩,⟨Z1060,(R u108 Z2222 108),Z3613,(R Z5822 u127 127)⟩,⟨Z1341,(R u121 Z2542 121),(R u5 Z4211 5),(R Z6256 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6568,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1420 u12 12) u20 20),(R u35 Z2623 35),Z4322⟩,⟨⟨Z545,Z6881,Z545,Z545⟩,(R Z1656 u128 128),(R u64 Z2887 64),(R u5 Z4659 5)⟩,⟨⟨(R u65 Z854 65),(R Z7278 u37 37),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1965,Z3352,(R Z5679 u127 127)⟩,⟨Z1124,(R (R (R (R Z2319 u13 13) u37 37) u46 46) u61 61),Z3733,(R (R Z5861 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z6742 u37 37),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u76 Z1439 76),Z2678,(R (R u5 Z4467 5) u127 127)⟩,⟨⟨Z631,(R Z6909 u6 6),Z631,Z631⟩,Z1757,(R u121 Z2962 121),(R (R u5 Z4707 5) u127 127)⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R Z7556 u37 37),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,Z2047,Z3471,(R Z5705 u120 120)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R u126 Z2390 126),Z3809,(R Z5968 u13 13)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6766 u13 13),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u126 Z1539 126),(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R u5 Z4519 5)⟩,⟨⟨Z692,(R (R Z7003 u6 6) u37 37),Z692,Z692⟩,(R u35 Z1825 35),(R u64 Z3089 64),(R Z5402 u127 127)⟩,⟨⟨(R u84 Z1010 84),Z7761,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u121 Z2128 121),Z3550,(R Z5788 u127 127)⟩,⟨(R u121 Z1274 121),(R u108 Z2481 108),(R u5 Z3931 5),(R Z6172 u13 13)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z6840,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1602 u127 127),Z2826,(R u5 Z4583 5)⟩,⟨⟨Z758,(R Z7158 u37 37),Z758,Z758⟩,(R Z1920 u69 69),Z3231,(R Z5531 u127 127)⟩,⟨(R Z1073 u69 69),(R u108 (R u76 Z2272 76) 108),Z3645,Z5839⟩,⟨Z1358,Z2560,(R u5 Z4227 5),(R Z6276 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6714 u6 6),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1425 84),(R Z2662 u99 99),(R u5 Z4371 5)⟩,⟨⟨(R u76 Z580 76),(R Z6887 u6 6),(R u76 Z580 76),(R u76 Z580 76)⟩,(R u65 Z1694 65),(R u64 Z2898 64),(R u5 Z4667 5)⟩,⟨⟨Z882,(R (R Z7314 u13 13) u37 37),Z882,Z882⟩,Z1971,Z3359,(R Z5690 u120 120)⟩,⟨(R u71 Z1158 71),Z2336,Z3741,(R Z5866 u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6748 u13 13),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1481,Z2694,Z4486⟩,⟨⟨(R Z647 u69 69),(R (R (R Z6920 u6 6) u13 13) u21 21),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1762,(R u126 (R u121 Z2996 121) 126),(R Z4722 u120 120)⟩,⟨⟨(R u84 Z952 84),Z7624,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2077 u120 120),Z3489,(R (R Z5751 u120 120) u127 127)⟩,⟨(R u84 Z1219 84),Z2404,Z3830,(R Z6006 u37 37)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z6773 u13 13) u37 37),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1545 126),Z2764,Z4534⟩,⟨⟨Z703,(R Z7028 u6 6),Z703,Z703⟩,Z1837,(R Z3119 u128 128),Z5444⟩,⟨⟨(R u84 Z1014 84),Z7809,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R (R Z2160 u44 44) u58 58),Z3585,(R Z5799 u120 120)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u108 Z2498 108),(R u5 Z3955 5),Z6192⟩⟩,⟨⟨⟨(R (R (R Z462 u2 2) u9 9) u12 12),Z6846,(R (R (R Z462 u2 2) u9 9) u12 12),(R (R (R Z462 u2 2) u9 9) u12 12)⟩,Z1606,(R (R Z2850 u23 23) u39 39),Z4598⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z7166,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,(R (R (R Z1945 u37 37) u46 46) u54 54),(R u64 (R u62 Z3267 62) 64),(R Z5569 u120 120)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R u108 Z2280 108),Z3671,(R Z5844 u120 120)⟩,⟨Z1379,(R (R Z2585 u54 54) u58 58),Z4246,(R Z6328 u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6472 u21 21) u37 37),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1390,Z2608,(R u5 Z4275 5)⟩,⟨⟨Z493,Z6860,Z493,Z493⟩,Z1635,(R (R Z2873 u120 120) u127 127),(R (R u5 Z4619 5) u127 127)⟩,⟨⟨Z800,Z7210,Z800,Z800⟩,Z1953,(R u64 (R u62 Z3278 62) 64),(R Z5650 u120 120)⟩,⟨Z1104,(R u108 Z2285 108),Z3689,(R (R Z5851 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6725 u6 6) u37 37),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u76 Z1432 76),Z2667,(R (R u5 Z4411 5) u120 120)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z6892 u6 6),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,Z1723,(R u121 Z2955 121),Z4686⟩,⟨⟨(R u84 Z903 84),(R Z7361 u13 13),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2018 71),Z3428,(R Z5697 u127 127)⟩,⟨(R u71 Z1169 71),Z2347,Z3780,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6753,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1496,(R u84 Z2707 84),(R u5 Z4499 5)⟩,⟨⟨(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46),(R Z6968 u6 6),(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46),(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46)⟩,(R (R u35 (R Z1790 u3 3) 35) u39 39),(R u121 Z3046 121),(R (R u5 Z4731 5) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z7665 u21 21),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2082 u120 120),Z3530,Z5770⟩,⟨(R u57 Z1239 57),(R Z2450 u127 127),Z3861,(R Z6030 u6 6)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z6787 u37 37),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1577 u15 15) u23 23),(R u126 Z2806 126),(R u5 Z4555 5)⟩,⟨⟨(R u71 Z740 71),Z7077,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1902,(R u126 Z3198 126),(R Z5493 u127 127)⟩,⟨(R u84 Z1020 84),(R u35 Z2204 35),Z3596,(R (R Z5815 u120 120) u127 127)⟩,⟨Z1337,(R u57 Z2518 57),(R (R u5 Z4111 5) u120 120),(R Z6244 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6500,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1394,Z2613,Z4306⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),(R Z6872 u37 37),(R (R (R Z519 u3 3) u9 9) u15 15),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,Z1643,Z2884,Z4650⟩,⟨⟨(R u65 Z843 65),Z7252,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1961,Z3326,Z5672⟩,⟨Z1114,(R u108 Z2289 108),Z3710,Z5855⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z6733,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R u76 Z1436 76),Z2672,(R u5 Z4455 5)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z6898 u6 6),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,(R (R Z1735 u2 2) u33 33),(R u121 Z2959 121),(R (R u5 Z4699 5) u120 120)⟩,⟨⟨Z909,(R (R Z7506 u21 21) u37 37),Z909,Z909⟩,Z2041,Z3456,(R Z5701 u127 127)⟩,⟨(R u71 Z1175 71),(R u126 Z2384 126),Z3805,Z5958⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6761,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u126 Z1533 126),(R (R (R Z2740 u37 37) u54 54) u61 61),(R Z4510 u127 127)⟩,⟨⟨Z685,(R Z6996 u6 6),Z685,Z685⟩,(R u35 Z1821 35),(R u121 Z3060 121),(R Z5310 u120 120)⟩,⟨⟨(R u84 Z1006 84),(R Z7756 u37 37),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u57 Z2095 57),Z3545,(R Z5783 u120 120)⟩,⟨(R u121 Z1268 121),Z2454,Z3880,(R (R Z6056 u6 6) u21 21)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6824 u21 21),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1582,(R u126 Z2818 126),(R u5 Z4575 5)⟩,⟨⟨(R u71 Z748 71),Z7140,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1909,(R u126 Z3209 126),(R (R Z5507 u120 120) u127 127)⟩,⟨Z1067,(R Z2241 u99 99),Z3620,(R Z5835 u120 120)⟩,⟨Z1346,(R u121 Z2547 121),Z4214,(R Z6260 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z6580 u37 37),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1421,(R u35 Z2632 35),Z4334⟩,⟨⟨(R u76 Z573 76),(R Z6884 u6 6),(R u76 Z573 76),(R u76 Z573 76)⟩,(R Z1657 u128 128),Z2888,(R Z4662 u120 120)⟩,⟨⟨(R u65 Z856 65),Z7284,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1966,Z3353,Z5680⟩,⟨Z1126,(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),Z3737,(R Z5862 u127 127)⟩⟩,⟨⟨⟨Z287,Z6743,Z287,Z287⟩,Z1447,Z2680,(R u5 Z4471 5)⟩,⟨⟨Z635,(R (R Z6911 u6 6) u37 37),Z635,Z635⟩,Z1759,(R u121 Z2963 121),(R (R u5 Z4711 5) u120 120)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z7607,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,(R (R Z2052 u8 8) u39 39),Z3472,(R (R Z5706 u120 120) u127 127)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R u126 Z2394 126),Z3818,Z5990⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z6767 u13 13) u21 21),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u126 Z1541 126),Z2749,Z4526⟩,⟨⟨Z695,(R Z7011 u6 6),Z695,Z695⟩,(R u35 Z1828 35),(R (R Z3095 u44 44) u58 58),(R Z5415 u120 120)⟩,⟨⟨(R u84 Z1011 84),Z7762,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2136,Z3566,Z5789⟩,⟨(R u121 Z1279 121),(R u108 Z2485 108),(R u5 Z3935 5),Z6176⟩⟩,⟨⟨⟨Z440,(R Z6842 u37 37),Z440,Z440⟩,(R Z1603 u127 127),Z2827,(R (R u5 Z4587 5) u127 127)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z7160 u37 37),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,(R Z1921 u69 69),(R Z3237 u61 61),Z5552⟩,⟨(R Z1074 u69 69),(R u108 (R u76 Z2275 76) 108),Z3647,(R Z5840 u120 120)⟩,⟨Z1372,Z2576,Z4230,(R Z6284 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6715 u6 6) u13 13),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1427,(R Z2663 u99 99),(R u5 Z4375 5)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z6888 u6 6),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u65 Z1695 65),(R u57 Z2946 57),(R Z4670 u127 127)⟩,⟨⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R Z7327 u13 13),(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R Z887 u2 2) u17 17) u20 20)⟩,Z1974,Z3413,(R Z5692 u127 127)⟩,⟨(R u71 Z1161 71),Z2342,Z3756,(R (R Z5867 u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6749,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1484,(R u84 Z2696 84),(R u5 Z4487 5)⟩,⟨⟨(R Z649 u69 69),(R (R Z6922 u6 6) u13 13),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1764,(R u126 (R u121 Z2997 121) 126),(R (R u5 Z4723 5) u120 120)⟩,⟨⟨Z969,Z7630,Z969,Z969⟩,Z2078,Z3498,(R Z5758 u120 120)⟩,⟨Z1222,Z2407,Z3833,(R Z6008 u37 37)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6774 u13 13),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1546 126),Z2766,(R u5 Z4539 5)⟩,⟨⟨Z704,(R Z7029 u6 6),Z704,Z704⟩,(R u108 Z1855 108),(R u126 (R u121 Z3155 121) 126),Z5445⟩,⟨⟨(R u84 Z1015 84),Z7810,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3586,(R Z5801 u127 127)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z2504 u128 128),Z4074,Z6200⟩⟩,⟨⟨⟨(R u76 Z469 76),Z6847,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1611,(R (R Z2851 u23 23) u39 39),(R u5 Z4599 5)⟩,⟨⟨(R u76 Z790 76),Z7170,(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R u64 (R u62 Z3268 62) 64),Z5570⟩,⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R u108 (R u76 Z2281 76) 108),Z3674,(R Z5846 u127 127)⟩,⟨Z1384,(R (R Z2586 u54 54) u58 58),(R u5 Z4247 5),(R Z6404 u21 21)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6476 u21 21),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1391,Z2610,(R u5 Z4279 5)⟩,⟨⟨(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15),Z6861,(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15),(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15)⟩,Z1637,(R Z2874 u120 120),(R u5 Z4623 5)⟩,⟨⟨(R u76 Z801 76),Z7225,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1954,(R u64 (R u62 Z3279 62) 64),(R (R Z5651 u120 120) u127 127)⟩,⟨Z1105,(R u108 (R u76 Z2286 76) 108),Z3691,(R Z5852 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6726 u6 6),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1433,Z2668,Z4422⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z6893 u6 6),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,Z1724,(R u121 Z2956 121),(R u5 Z4687 5)⟩,⟨⟨(R u84 Z904 84),(R Z7372 u13 13),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2019 71),Z3430,Z5698⟩,⟨(R u71 Z1171 71),(R u126 Z2377 126),Z3782,(R (R Z5872 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6754,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1497,(R u84 Z2712 84),(R Z4502 u120 120)⟩,⟨⟨(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46),(R (R Z6972 u6 6) u21 21),(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46),(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46)⟩,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u39 39),(R u121 Z3047 121),(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R u84 Z1003 84),Z7743,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2083,Z3531,(R Z5771 u120 120)⟩,⟨(R u57 Z1242 57),(R Z2451 u127 127),Z3863,(R Z6032 u6 6)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6788,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1578 u15 15) u23 23),(R u126 Z2807 126),Z4562⟩,⟨⟨(R u71 Z742 71),Z7090,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1903,(R u126 Z3199 126),(R Z5502 u127 127)⟩,⟨(R u84 Z1021 84),(R u35 Z2207 35),Z3606,(R Z5816 u127 127)⟩,⟨Z1339,(R u121 Z2535 121),(R (R u5 Z4119 5) u127 127),(R (R Z6248 u13 13) u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6512 u37 37),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1415 u12 12) u20 20),(R u35 Z2619 35),(R (R u5 Z4311 5) u127 127)⟩,⟨⟨(R u76 Z525 76),Z6875,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1654 u128 128),Z2885,(R u5 Z4651 5)⟩,⟨⟨(R u65 Z845 65),Z7255,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1962,Z3337,Z5673⟩,⟨Z1115,(R (R (R Z2316 u37 37) u46 46) u61 61),Z3712,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20),Z6738,(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20),(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20)⟩,(R u84 (R u76 Z1437 76) 84),Z2674,(R Z4458 u120 120)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z6899 u6 6),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,Z1744,(R u121 Z2960 121),Z4702⟩,⟨⟨Z915,(R Z7509 u21 21),Z915,Z915⟩,Z2042,Z3458,(R Z5702 u120 120)⟩,⟨Z1182,(R u126 Z2386 126),Z3806,Z5962⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6762,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1535 126),(R (R (R Z2741 u21 21) u54 54) u61 61),(R u5 Z4515 5)⟩,⟨⟨Z686,(R Z6998 u6 6),Z686,Z686⟩,(R u35 Z1822 35),(R Z3069 u127 127),(R Z5312 u127 127)⟩,⟨⟨(R u84 Z1008 84),(R Z7757 u37 37),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2121 121),Z3547,(R Z5786 u120 120)⟩,⟨(R u121 Z1270 121),(R u64 Z2462 64),Z3881,(R (R Z6080 u6 6) u37 37)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z6831,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1600,(R Z2821 u120 120),(R Z4578 u120 120)⟩,⟨⟨(R u71 Z749 71),Z7147,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1914,(R (R u126 Z3210 126) u128 128),Z5514⟩,⟨(R Z1070 u69 69),(R u108 Z2269 108),Z3633,(R (R Z5836 u120 120) u127 127)⟩,⟨Z1347,(R u121 Z2548 121),(R u5 Z4215 5),(R Z6264 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6592,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1422 84),Z2646,Z4342⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z6885 u6 6) u13 13),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,(R Z1658 u128 128),(R u64 Z2895 64),(R (R u5 Z4663 5) u120 120)⟩,⟨⟨Z859,Z7285,Z859,Z859⟩,Z1968,Z3355,(R Z5686 u127 127)⟩,⟨Z1127,(R (R (R Z2321 u13 13) u37 37) u61 61),Z3738,(R Z5863 u120 120)⟩⟩,⟨⟨⟨Z288,Z6745,Z288,Z288⟩,(R (R (R Z1470 u13 13) u30 30) u61 61),Z2683,Z4474⟩,⟨⟨Z644,(R Z6912 u6 6),Z644,Z644⟩,Z1760,(R u121 Z2964 121),(R u5 Z4715 5)⟩,⟨⟨(R (R (R Z943 u3 3) u17 17) u23 23),Z7609,(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z943 u3 3) u17 17) u23 23)⟩,(R (R Z2054 u8 8) u39 39),Z3475,(R Z5707 u127 127)⟩,⟨Z1210,Z2401,Z3821,Z5992⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6769 u13 13),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1542 126),Z2755,(R u5 Z4527 5)⟩,⟨⟨Z701,(R Z7014 u6 6),Z701,Z701⟩,Z1831,(R u108 Z3105 108),(R (R Z5416 u120 120) u127 127)⟩,⟨⟨(R u84 Z1012 84),Z7766,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3569,(R Z5793 u120 120)⟩,⟨(R u121 Z1280 121),(R u108 Z2487 108),(R u5 Z3939 5),Z6184⟩⟩,⟨⟨⟨Z459,Z6843,Z459,Z459⟩,(R Z1604 u127 127),Z2830,Z4594⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z7164,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,(R Z1923 u69 69),(R u64 (R u62 Z3265 62) 64),Z5566⟩,⟨(R Z1075 u69 69),(R u108 (R u76 Z2278 76) 108),Z3649,(R Z5842 u127 127)⟩,⟨Z1373,(R (R Z2581 u54 54) u58 58),(R u5 Z4239 5),(R Z6292 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6716 u6 6),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 (R u76 Z1428 76) 84),(R Z2664 u99 99),(R u5 Z4383 5)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z6889 u6 6) u21 21),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u65 Z1703 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R u5 Z4671 5) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z7337 u13 13) u21 21) u37 37),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2007 71),Z3422,Z5693⟩,⟨(R u71 Z1163 71),Z2344,Z3763,(R Z5868 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6750,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1485,Z2700,Z4490⟩,⟨⟨(R Z650 u69 69),(R (R (R Z6926 u6 6) u13 13) u37 37),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u35 Z1773 35),(R u126 (R u121 Z2998 121) 126),(R (R Z4726 u120 120) u127 127)⟩,⟨⟨(R u84 Z997 84),Z7631,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2079 u120 120),Z3503,(R Z5765 u120 120)⟩,⟨(R u84 Z1225 84),Z2413,Z3837,Z6020⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z6776 u13 13),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1553,Z2770,(R (R u5 Z4543 5) u120 120)⟩,⟨⟨(R u71 Z733 71),Z7045,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u108 Z1861 108),(R u126 (R u121 Z3156 121) 126),Z5446⟩,⟨⟨(R u84 Z1016 84),Z7852,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u108 Z2173 108),Z3589,(R Z5804 u120 120)⟩,⟨Z1322,Z2507,(R u5 Z4087 5),Z6202⟩⟩,⟨⟨⟨(R u76 Z478 76),Z6848,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1612,Z2863,Z4602⟩,⟨⟨(R u76 Z795 76),(R Z7180 u13 13),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54),(R u64 (R u62 Z3275 62) 64),(R Z5584 u120 120)⟩,⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R u108 Z2282 108),Z3675,(R Z5847 u120 120)⟩,⟨Z1385,Z2598,(R (R u5 Z4251 5) u127 127),(R Z6428 u37 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14626 ok14626)
