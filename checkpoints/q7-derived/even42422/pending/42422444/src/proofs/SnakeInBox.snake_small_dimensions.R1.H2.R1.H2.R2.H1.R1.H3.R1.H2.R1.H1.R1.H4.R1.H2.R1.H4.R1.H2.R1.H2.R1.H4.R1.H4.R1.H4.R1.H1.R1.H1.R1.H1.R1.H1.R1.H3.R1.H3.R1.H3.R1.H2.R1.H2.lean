import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s16583 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981890277923356724) (lf 155653) (lf 155653)) (node (lf 105015642841255) (lf 7305793433487435923464) (lf 105015642841255) (lf 105015642841255)) (lf 16712016103) (lf 136347495104523)) (node (node (lf 1155085) (lf 125351037042746) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 8560181044298291658772) (lf 1613893) (lf 1613893)) (lf 8523800631) (lf 9060483144)) (node (node (lf 12684845205) (lf 1117009263874195540) (lf 12684845205) (lf 12684845205)) (node (lf 119311307530389) (lf 999900283084193824) (lf 119311307530389) (lf 119311307530389)) (lf 3211535) (lf 1035953265466703896)) (node (node (lf 1400875) (lf 828739306377019400) (lf 1400875) (lf 1400875)) (node (lf 69825364418591) (lf 972881985465417790) (lf 69825364418591) (lf 69825364418591)) (lf 3539285) (lf 119860995244116))) (node (node (node (lf 1597575) (lf 1026937269984591924) (lf 1597575) (lf 1597575)) (node (lf 11585104751532957909034) (lf 5903633720499123699724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1958119) (lf 704523)) (node (node (lf 2214731785) (lf 1035953265466703930) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768159698950) (lf 7969732112650693017622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136904835801273) (lf 12214255640)) (node (node (lf 10805829787) (lf 136347495694422) (lf 10805829787) (lf 10805829787)) (node (lf 66526426882133) (lf 855785095276511268) (lf 66526426882133) (lf 66526426882133)) (lf 3293467) (lf 475188)) (node (node (lf 103915460059277) (lf 828744803935240200) (lf 103915460059277) (lf 103915460059277)) (node (lf 6913040483) (lf 1044953873154637912) (lf 6913040483) (lf 6913040483)) (lf 3424613) (lf 15435874400))) (node (node (node (lf 4630683653) (lf 1144039658134208564) (lf 4630683653) (lf 4630683653)) (node (lf 140200551833759) (lf 7969786150348663422988) (lf 140200551833759) (lf 140200551833759)) (lf 974899) (lf 94567328710700)) (node (node (lf 14295408787) (lf 9150566950839874437184) (lf 14295408787) (lf 14295408787)) (node (lf 12101532535098123517960) (lf 7969849206241004863510) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 14093884496544902529118) (lf 1026915279751708696)) (node (node (lf 12886220958) (lf 1144050653250650208) (lf 12886220958) (lf 12886220958)) (node (lf 66526963769369) (lf 891813892429758502) (lf 66526963769369) (lf 66526963769369)) (lf 3424565) (lf 125356540198966)) (node (node (lf 16040583343) (lf 7231844327605877866504) (lf 16040583343) (lf 16040583343)) (node (lf 107598678076773038304280612) (lf 8781650087062056714310) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3449251) (lf 981879282807029804))) (node (node (node (lf 1237127) (lf 1144014369366655030) (lf 1237127) (lf 1237127)) (node (lf 106115557171361) (lf 7231889370199221420052) (lf 106115557171361) (lf 106115557171361)) (lf 1728691) (lf 125353654517812)) (node (node (lf 18143619768329) (lf 125351037157448) (lf 18143619768329) (lf 18143619768329)) (node (lf 1728595) (lf 891813891624452122) (lf 1728595) (lf 1728595)) (lf 3285391) (lf 6443040792)) (node (node (lf 29140078338053) (lf 1103500666968145956) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410684874907) (lf 828759099868315690) (lf 120410684874907) (lf 120410684874907)) (lf 3522881) (lf 12885606464)) (node (node (lf 1387172460461703204) (lf 7969741112153366380552) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 108203214782563847118798918) (lf 3441023) (lf 981879282807259180)))) (node (node (node (node (lf 548875) (lf 1144019866924613684) (lf 548875) (lf 548875)) (node (lf 9076653869361651925142) (lf 7453376393276635529224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040878251) (lf 1138740)) (node (node (lf 1155205) (lf 1035944469373550650) (lf 1155205) (lf 1155205)) (node (lf 15369543875) (lf 8560289130689348747284) (lf 15369543875) (lf 15369543875)) (lf 17114800375) (lf 9060483158)) (node (node (lf 12684796045) (lf 9371927890719907987540) (lf 12684796045) (lf 12684796045)) (node (lf 1098995421161226388) (lf 7969885240535582031904) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223) (lf 11543199788)) (node (node (lf 11611234467) (lf 828743704423596040) (lf 11611234467) (lf 11611234467)) (node (lf 139652943790238) (lf 909834889216999492) (lf 139652943790238) (lf 139652943790238)) (lf 3359067) (lf 136353669906516))) (node (node (node (lf 1335443) (lf 6443155508) (lf 1335443) (lf 1335443)) (node (lf 12953559213) (lf 8559964867118130970636) (lf 12953559213) (lf 12953559213)) (lf 16040911023) (lf 1106016)) (node (node (lf 1812111379) (lf 105559559307328) (lf 1812111379) (lf 1812111379)) (node (lf 126457193447558) (lf 8560036930209727168534) (lf 126457193447558) (lf 126457193447558)) (lf 1121530463204868280) (lf 14227767320)) (node (node (lf 10671579287) (lf 1026940568519573594) (lf 10671579287) (lf 10671579287)) (node (lf 53332287348761) (lf 7969849213937586257956) (lf 53332287348761) (lf 53332287348761)) (lf 3162407) (lf 704564)) (node (node (lf 846773498580123788) (lf 7453160220494521352200) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15369789603) (lf 8560181067388035842110) (lf 15369789603) (lf 15369789603)) (lf 3244399) (lf 136354743648356))) (node (node (node (lf 11074084997) (lf 1026920777309962294) (lf 11074084997) (lf 11074084997)) (node (lf 1144019871287591070) (lf 8560262104693537964044) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 811091) (lf 1116987274648551468)) (node (node (lf 84022336846697872777953286) (lf 1116998268757999680) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1663171) (lf 8781532967083465801750) (lf 1663171) (lf 1663171)) (lf 140204310388959) (lf 5771788312)) (node (node (lf 3422904355) (lf 134702523547656) (lf 3422904355) (lf 3422904355)) (node (lf 16644776148) (lf 7969849215037097885734) (lf 16644776148) (lf 16644776148)) (lf 3359031) (lf 12885426234)) (node (node (lf 12953460911) (lf 8560009900915381501960) (lf 12953460911) (lf 12953460911)) (node (lf 125909316706469) (lf 8781695132953935151192) (lf 125909316706469) (lf 125909316706469)) (lf 3187075) (lf 8043645201829859950636))) (node (node (node (lf 40133852274697) (lf 8486529194683838267446) (lf 40133852274697) (lf 40133852274697)) (node (lf 869298094524989600) (lf 891813891221798932) (lf 869298094524989600) (lf 869298094524989600)) (lf 958549) (lf 139647305891892)) (node (node (lf 48929945329673) (lf 119853210615880) (lf 48929945329673) (lf 48929945329673)) (node (lf 14698586323) (lf 7969732118148251156512) (lf 14698586323) (lf 14698586323)) (lf 3547567) (lf 139646433034264)) (node (node (lf 94569074278532) (lf 134705745166440) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410617757850) (lf 855785096081817648) (lf 120410617757850) (lf 120410617757850)) (lf 3342663) (lf 126456722931776)) (node (node (lf 30239992635415) (lf 7231916385199915925512) (lf 30239992635415) (lf 30239992635415)) (lf 9076870068535266394310) (lf 9060401163) (lf 8486484153190006341676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6443040820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 136902151184567) (lf 7969903241739952013320) (lf 136902151184567) (lf 136902151184567)) (lf 15973564586) (lf 1138746)) (node (node (lf 1433739) (lf 136347495612474) (lf 1433739) (lf 1433739)) (node (lf 15369543813) (lf 828750302432985110) (lf 15369543813) (lf 15369543813)) (lf 17114783927) (lf 1026940571136852058)) (node (node (lf 103364831641740) (lf 1144030862041153620) (lf 103364831641740) (lf 103364831641740)) (node (lf 48934106488855) (lf 8560262115688654241824) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 11543429164)) (node (node (lf 26941055131661) (lf 8191020976244990836744) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332690051105) (lf 1071964475802632260) (lf 53332690051105) (lf 53332690051105)) (lf 3375457) (lf 15435874390))) (node (node (node (lf 872488965) (lf 1026940568519524404) (lf 872488965) (lf 872488965)) (node (lf 35738356244535) (lf 7305631306099873546252) (lf 35738356244535) (lf 35738356244535)) (lf 1958121) (lf 15301959780)) (node (node (lf 10403111059) (lf 8043735284817523802176) (lf 10403111059) (lf 10403111059)) (node (lf 57730333745223) (lf 7305703369191469744150) (lf 57730333745223) (lf 57730333745223)) (lf 1007725) (lf 15301640216)) (node (node (lf 14966579351) (lf 8486529214475047567450) (lf 14966579351) (lf 14966579351)) (node (lf 53332287332425) (lf 8191246171619522560036) (lf 53332287332425) (lf 53332287332425)) (lf 3309863) (lf 15435874356)) (node (node (lf 11879702695) (lf 8781325793804024987656) (lf 11879702695) (lf 11879702695)) (node (lf 1859779) (lf 8560181070686570725444) (lf 1859779) (lf 1859779)) (lf 3482023) (lf 139654620758136))) (node (node (node (lf 13221666949) (lf 100061330079798) (lf 13221666949) (lf 13221666949)) (node (lf 35738356162593) (lf 7305586274501646270484) (lf 35738356162593) (lf 35738356162593)) (lf 2023669) (lf 3892740107)) (node (node (lf 100615985488019) (lf 9372062987713613070400) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613965) (lf 7969903249436533407766) (lf 1613965) (lf 1613965)) (lf 140204243140798) (lf 100062001020952)) (node (node (lf 15235063971) (lf 1103500665089097736) (lf 15235063971) (lf 15235063971)) (node (lf 1794139) (lf 7969885243834116915238) (lf 1794139) (lf 1794139)) (lf 3391803) (lf 14630469690)) (node (node (lf 3691421747) (lf 7231862342004387381256) (lf 3691421747) (lf 3691421747)) (lf 1099004218327990436) (lf 3416479) (lf 94563771940908))) (node (node (node (lf 106507) (lf 981890277923356730) (lf 106507) (lf 106507)) (node (lf 5570617411) (lf 1071957876316946452) (lf 5570617411) (lf 5570617411)) (lf 2007253) (lf 119852807700491)) (node (node (lf 10404224882845061103626) (lf 125351037239368) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 981901281160872082) (lf 7305676353091263610912) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913) (lf 1144030862041055256)) (node (node (lf 1324087979878400006) (lf 1103509465208782916) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1826911) (lf 7305793455477668479024) (lf 1826911) (lf 1826911)) (lf 3162443) (lf 704584)) (node (node (lf 11437512784544503578646) (lf 891813890416492552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9076870068535266164902) (lf 9328721944) (lf 9372062976718496792620)))) (node (node (node (node (lf 1335429) (lf 139646433034292) (lf 1335429) (lf 1335429)) (node (lf 16644513974) (lf 8560289124092278980616) (lf 16644513974) (lf 16644513974)) (lf 1957999) (lf 1105992)) (node (node (lf 95668115947654) (lf 125351037239354) (lf 95668115947654) (lf 95668115947654)) (node (lf 56629748359235) (lf 8560009908611962896406) (lf 56629748359235) (lf 56629748359235)) (lf 1693419988264583272) (lf 1117018060974129252)) (node (node (lf 6375612447) (lf 9372062998708729348180) (lf 6375612447) (lf 6375612447)) (node (lf 103367511432038939215052822) (lf 828755800930730020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162395) (lf 126455380754476)) (node (node (lf 11068532857727317475340) (lf 6051207670890045292552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12986944728738600517664) (lf 1044943977549987910) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3514795) (lf 126458467762266))) (node (node (node (lf 1409392645) (lf 126450683084852) (lf 1409392645) (lf 1409392645)) (node (lf 140200686117047) (lf 828755799320117260) (lf 140200686117047) (lf 140200686117047)) (lf 15973810352) (lf 16643981323)) (node (node (lf 1220629) (lf 9371900858127027437632) (lf 1220629) (lf 1220629)) (node (lf 57729259970569) (lf 882806692101259286) (lf 57729259970569) (lf 57729259970569)) (lf 2007229) (lf 94562832187416)) (node (node (lf 53330676293657) (lf 1035953265466703968) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933972287513) (lf 8781695104366632828964) (lf 48933972287513) (lf 48933972287513)) (lf 3178801) (lf 105565330604086)) (node (node (lf 12819226795) (lf 8559982879317617229832) (lf 12819226795) (lf 12819226795)) (node (lf 59930430971973) (lf 8191327255104513048646) (lf 59930430971973) (lf 59930430971973)) (lf 3252619) (lf 1116987273641361452))) (node (node (node (lf 188423) (lf 1144014369366540342) (lf 188423) (lf 188423)) (node (lf 106115691421881) (lf 8560009907512451268628) (lf 106115691421881) (lf 106115691421881)) (lf 2023635) (lf 116557292929076)) (node (node (lf 819742003734659206) (lf 1035944469373550664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7449731147) (lf 8560289131788860375062) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 6442926104)) (node (node (lf 12013887651) (lf 1103489670777962516) (lf 12013887651) (lf 12013887651)) (node (lf 104576584816600607743361050) (lf 8560262118987189125158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375425) (lf 16643981370)) (node (node (lf 3959840803) (lf 8560027915313891016712) (lf 3959840803) (lf 3959840803)) (lf 61029942616103) (lf 3539325) (lf 1116987273641525292))) (node (node (node (lf 1155211) (lf 116553870278714) (lf 1155211) (lf 1155211)) (node (lf 15235326147) (lf 8781532965983954173972) (lf 15235326147) (lf 15235326147)) (lf 8121147479) (lf 105562176553024)) (node (node (lf 981871590588432522) (lf 1144050653250650184) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 102762974708232082422267924) (lf 855785095008075808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3244301) (lf 139646433148952)) (node (node (lf 127005875364007) (lf 1103500669518282826) (lf 127005875364007) (lf 127005875364007)) (node (lf 69825498701911) (lf 8560181059691454447664) (lf 69825498701911) (lf 69825498701911)) (lf 3391829) (lf 15435874376)) (node (node (lf 105015777091735) (lf 1044936277747367944) (lf 105015777091735) (lf 105015777091735)) (lf 57731273498697) (lf 9328918552) (lf 119852807700532))))) (node (node (node (node (node (lf 286725) (lf 105559559241780) (lf 286725) (lf 286725)) (node (lf 105015642742935) (lf 7969876220142187741192) (lf 105015642742935) (lf 105015642742935)) (lf 16712016101) (lf 139647037456408)) (node (node (lf 9887652990688889487364) (lf 136347495497786) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 46734143692867) (lf 8781541973183208931348) (lf 46734143692867) (lf 46734143692867)) (lf 7986798679) (lf 9328918600)) (node (node (lf 12684845197) (lf 981901273442500692) (lf 12684845197) (lf 12684845197)) (node (lf 119311307415701) (lf 7305793446681575456800) (lf 119311307415701) (lf 119311307415701)) (lf 3244303) (lf 1144039658134208536)) (node (node (lf 10994520700901422022666) (lf 7305541231908302716936) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 140202699612319) (lf 999903583229689918) (lf 140202699612319) (lf 140202699612319)) (lf 3359063) (lf 14227865684))) (node (node (node (lf 1204363) (lf 1035944469373550644) (lf 1204363) (lf 1204363)) (node (lf 11585104751532957909018) (lf 6051207673089068548108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2089199) (lf 1138774)) (node (node (lf 3288473609) (lf 1117019159478976570) (lf 3288473609) (lf 3288473609)) (node (lf 13356253318) (lf 8560027923010472411158) (lf 13356253318) (lf 13356253318)) (lf 1121531563521933528) (lf 475160)) (node (node (lf 10805829783) (lf 139646433230934) (lf 10805829783) (lf 10805829783)) (node (lf 48934106603545) (lf 882806693040783396) (lf 48934106603545) (lf 48934106603545)) (lf 3178785) (lf 12885426228)) (node (node (lf 103915728511141) (lf 7010438362724686807048) (lf 103915728511141) (lf 103915728511141)) (node (lf 15504023779) (lf 1071975470918910040) (lf 15504023779) (lf 15504023779)) (lf 3457381) (lf 16643981408))) (node (node (node (lf 4630814725) (lf 1144040757645852724) (lf 4630814725) (lf 4630814725)) (node (lf 864796144030826654) (lf 855785093665898508) (lf 864796144030826654) (lf 864796144030826654)) (lf 1007715) (lf 94567060389932)) (node (node (lf 14295408773) (lf 9371927879724791709760) (lf 14295408773) (lf 14295408773)) (node (lf 1663051) (lf 7305793441184017317910) (lf 1663051) (lf 1663051)) (lf 14093884496544902529086) (lf 1116987273641295896)) (node (node (lf 2617548835) (lf 9371981942711529554020) (lf 2617548835) (lf 2617548835)) (node (lf 66526426767385) (lf 972878685722574886) (lf 66526426767385) (lf 66526426767385)) (lf 3473717) (lf 126456051843126)) (node (node (lf 1450033) (lf 7305631303900850290696) (lf 1450033) (lf 1450033)) (node (lf 107598678058756990325784612) (lf 8781695123058330501190) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473785) (lf 1026915279751823404))) (node (node (node (lf 1368199) (lf 8412697182392592056374) (lf 1368199) (lf 1368199)) (node (lf 869299194305118384) (lf 7231916391796985692180) (lf 869299194305118384) (lf 869299194305118384)) (lf 1108019663920054450) (lf 136348502523956)) (node (node (lf 48930482233367) (lf 126450683002952) (lf 48930482233367) (lf 48930482233367)) (node (lf 5839167571) (lf 972878684917268506) (lf 5839167571) (lf 5839167571)) (lf 3293443) (lf 125351037042712)) (node (node (lf 55528894341157) (lf 134703329247300) (lf 55528894341157) (lf 55528894341157)) (node (lf 122060489244874) (lf 7969786166841337839658) (lf 122060489244874) (lf 122060489244874)) (lf 3547567) (lf 119859653066816)) (node (node (lf 1387172460461703188) (lf 7305676339897124077576) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 108203214782563847118798886) (lf 3506559) (lf 1116987273641639980)))) (node (node (node (node (lf 286739) (lf 116553870278708) (lf 286739) (lf 286739)) (node (lf 9076626847213796245654) (lf 7969885227341442498568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040681643) (lf 12214919222)) (node (node (lf 1417357) (lf 1117009263874179130) (lf 1417357) (lf 1417357)) (node (lf 125908377182403) (lf 7969687076654419230742) (lf 125908377182403) (lf 125908377182403)) (lf 16712130791) (lf 125353654517846)) (node (node (lf 87971266199692) (lf 1026937269984690260) (lf 87971266199692) (lf 87971266199692)) (node (lf 1098997070629994644) (lf 8191246169420499304480) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195157) (lf 105564659515436)) (node (node (lf 783720904639398026) (lf 7010429355525432049672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 17047478430) (lf 972885284000301124) (lf 17047478430) (lf 17047478430)) (lf 3391835) (lf 139652204838996))) (node (node (node (lf 1597587) (lf 125351037157428) (lf 1597587) (lf 1597587)) (node (lf 1581245) (lf 8781325796003048243212) (lf 1581245) (lf 1581245)) (lf 17114718383) (lf 786443)) (node (node (lf 1812127763) (lf 1026926274868215872) (lf 1812127763) (lf 1812127763)) (node (lf 48933166964805) (lf 7231889371298733047830) (lf 48933166964805) (lf 48933166964805)) (lf 1040507) (lf 704536)) (node (node (lf 12819095707) (lf 1035947767908532314) (lf 12819095707) (lf 12819095707)) (node (lf 66526426882121) (lf 7969876235535350530084) (lf 66526426882121) (lf 66526426882121)) (lf 3211559) (lf 14630469684)) (node (node (lf 846771849111306380) (lf 7969669054559328321544) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1892579) (lf 8191327250706466537534) (lf 1892579) (lf 1892579)) (lf 3285391) (lf 139653278580836))) (node (node (node (lf 13221568645) (lf 864791188845625398) (lf 13221568645) (lf 13221568645)) (node (lf 9371810785588483047582) (lf 6124994653782087483412) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 811059) (lf 1116987273641295883)) (node (node (lf 84023517438318590189256710) (lf 8486529200181396406336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1794251) (lf 7969885235038023893014) (lf 1794251) (lf 1794251)) (lf 140203773386943) (lf 6442876952)) (node (node (lf 11208532131) (lf 1103489669972656136) (lf 11208532131) (lf 11208532131)) (node (lf 16644776148) (lf 8560145025396877279270) (lf 16644776148) (lf 16644776148)) (lf 3424567) (lf 589882)) (node (node (lf 12953460909) (lf 6125057697579801018376) (lf 12953460909) (lf 12953460909)) (node (lf 128108474179749) (lf 8781695136252470034526) (lf 128108474179749) (lf 128108474179749)) (lf 3219847) (lf 8412580083304722071596))) (node (node (node (lf 9739988966106397196292) (lf 9371972910223507357750) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4765294659) (lf 909828289731313684) (lf 4765294659) (lf 4765294659)) (lf 958517) (lf 100061329932299)) (node (node (lf 48930482233353) (lf 1026940568519524424) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295916739) (lf 8560027928508030550048) (lf 14295916739) (lf 14295916739)) (lf 3383707) (lf 116554004594712)) (node (node (lf 125355869642914) (lf 1103490773510832196) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510321755) (lf 891813893100847152) (lf 6510321755) (lf 6510321755)) (lf 3424585) (lf 136352327729216)) (node (node (lf 34638307581975) (lf 7969786148149640167432) (lf 34638307581975) (lf 34638307581975)) (lf 9076870068535266394278) (lf 1105944) (lf 9371927868729675431980)))) (node (node (node (node (lf 1106053) (lf 125351037042740) (lf 1106053) (lf 1106053)) (node (lf 12886417590) (lf 8191327221019652587528) (lf 12886417590) (lf 12886417590)) (lf 15168258218) (lf 12886007872)) (node (node (lf 1302663) (lf 1026940568519524410) (lf 1302663) (lf 1302663)) (node (lf 125908377182341) (lf 7231844335302459260950) (lf 125908377182341) (lf 125908377182341)) (lf 16577781943) (lf 1117012562409111563)) (node (node (lf 1302559) (lf 8486529211176512684116) (lf 1302559) (lf 1302559)) (node (lf 52232641372183) (lf 8560289137286418513952) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 119858310889516)) (node (node (lf 24741897609229) (lf 8559955857719852957704) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332690018337) (lf 909835988728627270) (lf 53332690018337) (lf 53332690018337)) (lf 3408225) (lf 16643981398))) (node (node (node (lf 1409359877) (lf 1035947767908483124) (lf 1409359877) (lf 1409359877)) (node (lf 69823350956091) (lf 7969714092754625363980) (lf 69823350956091) (lf 69823350956091)) (lf 16040927409) (lf 15436144742)) (node (node (lf 12013723795) (lf 954868680561950784) (lf 12013723795) (lf 12013723795)) (node (lf 48933166964745) (lf 7969786155846221561878) (lf 48933166964745) (lf 48933166964745)) (lf 1007709) (lf 15435874328)) (node (node (lf 14966841503) (lf 9371972930014716657754) (lf 14966841503) (lf 14966841503)) (node (lf 66526963769429) (lf 8560181053094384680996) (lf 66526963769429) (lf 66526963769429)) (lf 3195179) (lf 16643981364)) (node (node (lf 12819243183) (lf 828747002958528520) (lf 12819243183) (lf 12819243183)) (node (lf 1859747) (lf 8560262135479863541828) (lf 1859747) (lf 1859747)) (lf 3359091) (lf 864785690750517292))) (node (node (node (lf 13221798021) (lf 100062001168438) (lf 13221798021) (lf 13221798021)) (node (lf 175926223028272) (lf 8559964871516177481748) (lf 175926223028272) (lf 175926223028272)) (lf 2007267) (lf 9328607284)) (node (node (lf 86871553228934) (lf 981901273039798344) (lf 86871553228934) (lf 86871553228934)) (node (lf 13557596300) (lf 8191327228716233981974) (lf 13557596300) (lf 13557596300)) (lf 140203706269886) (lf 1026920777309929496)) (node (node (lf 11476983971) (lf 972852294557827080) (lf 11476983971) (lf 11476983971)) (node (lf 52232909840411) (lf 8191246172719034187814) (lf 52232909840411) (lf 52232909840411)) (lf 3440955) (lf 786490)) (node (node (lf 3959857203) (lf 7305649318299359805448) (lf 3959857203) (lf 3959857203)) (lf 1099005867796758692) (lf 3441021) (lf 981879282807144492))) (node (node (node (lf 221195) (lf 105559559241786) (lf 221195) (lf 221195)) (node (lf 6644359235) (lf 7969849205141493235732) (lf 6644359235) (lf 6644359235)) (lf 2023543) (lf 125353654517818)) (node (node (lf 10404368998033136959498) (lf 136347495694408) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1744981) (lf 7969759139746015428640) (lf 1744981) (lf 1744981)) (lf 3293449) (lf 6443155480)) (node (node (lf 1324114368157466630) (lf 1103500669249847366) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 53332690034775) (lf 7969876242132420296752) (lf 53332690034775) (lf 53332690034775)) (lf 3195211) (lf 14630469704)) (node (node (lf 105015777091763) (lf 909828288926007304) (lf 105015777091763) (lf 105015777091763)) (lf 9076870067985174806694) (lf 9060401176) (lf 100060390408244)))) (node (node (node (node (lf 1597573) (lf 116554004594740) (lf 1597573) (lf 1597573)) (node (lf 136352328261814) (lf 7231790286609372577804) (lf 136352328261814) (lf 136352328261814)) (lf 69826438291535) (lf 1138760)) (node (node (lf 1140957193) (lf 126450683084858) (lf 1140957193) (lf 1140957193)) (node (lf 47834058006599) (lf 6125057705276382412822) (lf 47834058006599) (lf 47834058006599)) (lf 1693419988264583256) (lf 1117018059967332363)) (node (node (lf 2080595991) (lf 1026940568519524438) (lf 2080595991) (lf 2080595991)) (node (lf 1777753) (lf 7969759141945038684196) (lf 1777753) (lf 1777753)) (lf 3195163) (lf 136350985551916)) (node (node (lf 97318390292645) (lf 6124994647185017716744) (lf 97318390292645) (lf 97318390292645)) (node (lf 1585320401457315872) (lf 1071965575314260038) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539297) (lf 136354072559706))) (node (node (node (lf 2483134469) (lf 136347495694388) (lf 2483134469) (lf 2483134469)) (node (lf 140200686117039) (lf 7453250294686092181516) (lf 140200686117039) (lf 140200686117039)) (lf 1007735) (lf 16644137080)) (node (node (lf 29138736029715) (lf 1026926274868330560) (lf 29138736029715) (lf 29138736029715)) (node (lf 57730333745161) (lf 891813891356016662) (lf 57730333745161) (lf 57730333745161)) (lf 1999036) (lf 94563771711512)) (node (node (lf 10625612834976808763408) (lf 1117018059967332448) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 66526426865689) (lf 7969759143044550311974) (lf 66526426865689) (lf 66526426865689)) (lf 3211569) (lf 12214403126)) (node (node (lf 16040452267) (lf 6051252706886319079432) (lf 16040452267) (lf 16040452267)) (node (lf 59930430971941) (lf 8560262136579375169606) (lf 59930430971941) (lf 59930430971941)) (lf 3375481) (lf 819749695013699628))) (node (node (node (lf 319495) (lf 954863183003811894) (lf 319495) (lf 319495)) (node (lf 106115691421873) (lf 7305649324896429572116) (lf 106115691421873) (lf 106115691421873)) (lf 2023603) (lf 116553870114827)) (node (node (lf 18143619768341) (lf 1117009263874179144) (lf 18143619768341) (lf 18143619768341)) (node (lf 6375989319) (lf 7453250302382673575962) (lf 6375989319) (lf 6375989319)) (lf 3219847) (lf 125351036928024)) (node (node (lf 15235113123) (lf 134702523662358) (lf 15235113123) (lf 15235113123)) (node (lf 122610245066955) (lf 8781623047872106397734) (lf 122610245066955) (lf 122610245066955)) (lf 3408193) (lf 17046683706)) (node (node (lf 3959840787) (lf 828753600028393480) (lf 3959840787) (lf 3959840787)) (lf 57731273252903) (lf 3359103) (lf 954857684774584364))) (node (node (node (lf 1269899) (lf 5771952186) (lf 1269899) (lf 1269899)) (node (lf 13624729795) (lf 7453376399873705295892) (lf 13624729795) (lf 13624729795)) (lf 8121147447) (lf 105562176667712)) (node (node (lf 10805797013) (lf 981901273039814740) (lf 10805797013) (lf 10805797013)) (node (lf 102762974726246480931749908) (lf 882806692772347936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260685) (lf 125351037239320)) (node (node (lf 819750800901554310) (lf 1103503968992739416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232909938767) (lf 7969903263730184568880) (lf 52232909938767) (lf 52232909938767)) (lf 3424597) (lf 16643981384)) (node (node (lf 101717107859607) (lf 1071957875511640072) (lf 101717107859607) (lf 101717107859607)) (lf 66527500755017) (lf 125351036649479) (lf 125351036928052))))) (node (node (node (node (node (lf 548871) (lf 1026926274868150324) (lf 548871) (lf 548871)) (node (lf 7010591510958326464662) (lf 8191237149027105013768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136355080093924) (lf 11543863340)) (node (node (lf 1206973497100812292) (lf 139646433034298) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 55531042054213) (lf 8560199058696801173524) (lf 55531042054213) (lf 55531042054213)) (lf 7986798647) (lf 136348502523976)) (node (node (lf 12684894357) (lf 8412697198885266473044) (lf 12684894357) (lf 12684894357)) (node (lf 1098997070630109380) (lf 8560172043696106668064) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687) (lf 1144050653250650136)) (node (node (lf 1342096881098178570) (lf 7969624018563054534664) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 17047478490) (lf 1044939579503476798) (lf 17047478490) (lf 17047478490)) (lf 3424599) (lf 125358553464916))) (node (node (node (lf 1335435) (lf 1117009263874179124) (lf 1335435) (lf 1335435)) (node (lf 11585104751532957843482) (lf 6124994649384040972300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1958063) (lf 14630838362)) (node (node (lf 3288604689) (lf 1144050653250650170) (lf 3288604689) (lf 3288604689)) (node (lf 126457193447558) (lf 7231871356900223533078) (lf 126457193447558) (lf 126457193447558)) (lf 1121531563521933496) (lf 12885426200)) (node (node (lf 12819112095) (lf 1144039658134208598) (lf 12819112095) (lf 12819112095)) (node (lf 53332287348809) (lf 891813892295540772) (lf 53332287348809) (lf 53332287348809)) (lf 3244321) (lf 589876)) (node (node (lf 103915728511117) (lf 7231799291609604079624) (lf 103915728511117) (lf 103915728511117)) (node (lf 1876195) (lf 7969885257028256448574) (lf 1876195) (lf 1876195)) (lf 3539301) (lf 17046683744))) (node (node (node (lf 9463472261) (lf 1144050653250650164) (lf 9463472261) (lf 9463472261)) (node (lf 1144019871287656622) (lf 891813890684928012) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1007699) (lf 981879282806915079)) (node (node (lf 116558232961156) (lf 1026926274868412480) (lf 116558232961156) (lf 116558232961156)) (node (lf 12175256455500754599946) (lf 7969876227838769135638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 14093884496544902398014) (lf 4832264216)) (node (node (lf 2885984291) (lf 1103463281693196296) (lf 2885984291) (lf 2885984291)) (node (lf 16644776148) (lf 999900283486847014) (lf 16644776148) (lf 16644776148)) (lf 3506485) (lf 136351656640566)) (node (node (lf 35737416605713) (lf 7969714090555602108424) (lf 35737416605713) (lf 35737416605713)) (node (lf 107598678076771388835266596) (lf 8560262138778398425162) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506553) (lf 1116987273641410604))) (node (node (node (lf 1630343) (lf 1026920777310273590) (lf 1630343) (lf 1630343)) (node (lf 869299194305118368) (lf 855785094202769428) (lf 869299194305118368) (lf 869299194305118368)) (lf 991349) (lf 136347495333899)) (node (node (lf 48929945346057) (lf 136347495612488) (lf 48929945346057) (lf 48929945346057)) (node (lf 6107603027) (lf 7231862355198526914592) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 126450682888216)) (node (node (lf 55528894275589) (lf 134703463465030) (lf 55528894275589) (lf 55528894275589)) (node (lf 122060489244826) (lf 7969849217236121141290) (lf 122060489244826) (lf 122060489244826)) (lf 3227975) (lf 12885688384)) (node (node (lf 1387172460461588500) (lf 7969759126551875895304) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 108203214755541699262988326) (lf 3539327) (lf 981879283209945132)))) (node (node (node (node (lf 548883) (lf 5771952180) (lf 548883) (lf 548883)) (node (lf 9076653869361651826838) (lf 8191246156226359771144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15973761226) (lf 12214951990)) (node (node (lf 9961593097067841011718) (lf 1144030862041055290) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 15369674949) (lf 6051252714582900473878) (lf 15369674949) (lf 15369674949)) (lf 16712130743) (lf 126452897726550)) (node (node (lf 103364831690892) (lf 1035944469373648980) (lf 103364831690892) (lf 103364831690892)) (node (lf 52232775721031) (lf 8560181050895361425440) (lf 52232775721031) (lf 52232775721031)) (lf 3227925) (lf 11543314476)) (node (node (lf 1417261) (lf 7305577260705321746440) (lf 1417261) (lf 1417261)) (node (lf 139652943790238) (lf 999906881764573252) (lf 139652943790238) (lf 139652943790238)) (lf 3440987) (lf 786518))) (node (node (node (lf 1597603) (lf 139646433148980) (lf 1597603) (lf 1597603)) (node (lf 1548461) (lf 6272586616372495335436) (lf 1548461) (lf 1548461)) (lf 17114718439) (lf 1138784)) (node (node (lf 10134659219) (lf 1116998268757803072) (lf 10134659219) (lf 10134659219)) (node (lf 57729259987013) (lf 7969759134248457289750) (lf 57729259987013) (lf 57729259987013)) (lf 1007707) (lf 14630469656)) (node (node (lf 14966579355) (lf 1117012562409160794) (lf 14966579355) (lf 14966579355)) (node (lf 48934106505241) (lf 8191237164420267802660) (lf 48934106505241) (lf 48934106505241)) (lf 3227943) (lf 786484)) (node (node (lf 846773498580074636) (lf 8191029983444245594120) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15504007363) (lf 8560262132181328658494) (lf 15504007363) (lf 15504007363)) (lf 3309935) (lf 136354877866086))) (node (node (node (lf 11074117765) (lf 8412580088802280210486) (lf 11074117765) (lf 11074117765)) (node (lf 1144019320927797406) (lf 828744804740546580) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 679987) (lf 1144008872681259052)) (node (node (lf 84023517546408279848181766) (lf 9150620994035402981440) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1663173) (lf 8191246163922941165590) (lf 1663173) (lf 1663173)) (lf 140204243271902) (lf 136347495333912)) (node (node (lf 11476967587) (lf 1103490769484300296) (lf 11476967587) (lf 11476967587)) (node (lf 2031833) (lf 7969876236634862157862) (lf 2031833) (lf 2031833)) (lf 3522871) (lf 14227767354)) (node (node (lf 105564995961004) (lf 828752500516749320) (lf 105564995961004) (lf 105564995961004)) (lf 1099005867797004484) (lf 3375485) (lf 9150449846254446313516))) (node (node (node (lf 9195012228) (lf 105557948629050) (lf 9195012228) (lf 9195012228)) (node (lf 5033730115) (lf 972878684514615316) (lf 5033730115) (lf 5033730115)) (lf 2040053) (lf 1026920777309929483)) (node (node (lf 10330573015638421438472) (lf 1117012562409111624) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14295916691) (lf 7305658338692754096160) (lf 14295916691) (lf 14295916691)) (lf 3178761) (lf 1026937269984591896)) (node (node (lf 125355399856260) (lf 1103500669115629636) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241869909) (lf 972878686393663536) (lf 6241869909) (lf 6241869909)) (lf 3457353) (lf 139650862661696)) (node (node (lf 65424633159703) (lf 855785093397463048) (lf 65424633159703) (lf 65424633159703)) (lf 8781695141208057757862) (lf 1138712) (lf 1026915279752134700)))) (node (node (node (node (lf 1138821) (lf 126450682888244) (lf 1138821) (lf 1138821)) (node (lf 136352328261814) (lf 8560262102494514708488) (lf 136352328261814) (lf 136352328261814)) (lf 130857051963562) (lf 12885426187)) (node (node (lf 1433735) (lf 1117012562409111610) (lf 1433735) (lf 1433735)) (node (lf 1026937276495052932) (lf 7305631311597431685142) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2039929) (lf 125351037239303)) (node (node (lf 2214846491) (lf 9150611997831264501844) (lf 2214846491) (lf 2214846491)) (node (lf 103367511432038939215151174) (lf 7969741127546529169444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 11543511084)) (node (node (lf 26941055082509) (lf 5682272789415183171592) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332555800609) (lf 972886383511928902) (lf 53332555800609) (lf 53332555800609)) (lf 3440993) (lf 14630518874))) (node (node (node (lf 2483101701) (lf 1144034160575987764) (lf 2483101701) (lf 2483101701)) (node (lf 69823350956087) (lf 828752500785184780) (lf 69823350956087) (lf 69823350956087)) (lf 1958065) (lf 15435874315)) (node (node (lf 14161207443) (lf 8412670166292385923136) (lf 14161207443) (lf 14161207443)) (node (lf 57729259986953) (lf 8560081966206000955414) (lf 57729259986953) (lf 57729259986953)) (lf 893021) (lf 16643981336)) (node (node (lf 8191210140627843104918) (lf 9150621008329054142554) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 53332287332377) (lf 8191327236412815376420) (lf 53332287332377) (lf 53332287332377)) (lf 3309867) (lf 17046683700)) (node (node (lf 16040468655) (lf 7305604282303086018568) (lf 16040468655) (lf 16040468655)) (node (lf 1876069) (lf 7969903275824812474438) (lf 1876069) (lf 1876069)) (lf 3391859) (lf 94562832252972))) (node (node (node (lf 1105927) (lf 1026920777310076982) (lf 1105927) (lf 1105927)) (node (lf 175926223028256) (lf 828750302298767380) (lf 175926223028256) (lf 175926223028256)) (lf 2007251) (lf 105562444922932)) (node (node (lf 100065692762246) (lf 116554675683400) (lf 100065692762246) (lf 100065692762246)) (node (lf 5302214727) (lf 8560262110191096102934) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 4832313368)) (node (node (lf 12013854883) (lf 1103509461182251016) (lf 12013854883) (lf 12013854883)) (node (lf 104576584825608357357961290) (lf 8560181054193896308774) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3473723) (lf 15301640250)) (node (node (lf 3557187603) (lf 7969732104954111623176) (lf 3557187603) (lf 3557187603)) (lf 1892455) (lf 3473789) (lf 94564443029548))) (node (node (node (lf 352267) (lf 1116998268757737530) (lf 352267) (lf 352267)) (node (lf 13356277955) (lf 7453367392674450538516) (lf 13356277955) (lf 13356277955)) (lf 8523817079) (lf 136347495383051)) (node (node (lf 14698143899) (lf 139646433230920) (lf 14698143899) (lf 14698143899)) (node (lf 102762974726248130400632900) (lf 7305703374689027883040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765) (lf 125351037157400)) (node (node (lf 10847144912192639614982) (lf 1044943973053694022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53332690034767) (lf 8560172052492199690288) (lf 53332690034767) (lf 53332690034767)) (lf 3260747) (lf 786504)) (node (node (lf 101717107957911) (lf 972878683709308936) (lf 101717107957911) (lf 101717107957911)) (lf 1908841) (lf 119855827861528) (lf 1026920777309929524)))) (node (node (node (node (lf 1204359) (lf 981901273039798324) (lf 1204359) (lf 1204359)) (node (lf 16644571321) (lf 7305577262904345001996) (lf 16644571321) (lf 16644571321)) (lf 201218077802574) (lf 14228185172)) (node (node (lf 2214731789) (lf 136347495694394) (lf 2214731789) (lf 2214731789)) (node (lf 56630151028807) (lf 6493992586751244533782) (lf 56630151028807) (lf 56630151028807)) (lf 1693419988130267224) (lf 11543085080)) (node (node (lf 6375596059) (lf 1117012562409111638) (lf 6375596059) (lf 6375596059)) (node (lf 53332287348821) (lf 828759099465662500) (lf 53332287348821) (lf 53332287348821)) (lf 3244315) (lf 139649520484396)) (node (node (lf 103915460059301) (lf 6272568599774962565128) (lf 103915460059301) (lf 103915460059301)) (node (lf 1585320401323098144) (lf 972888582535184458) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3375461) (lf 139652607492186))) (node (node (node (lf 4630618117) (lf 139646433230900) (lf 4630618117) (lf 4630618117)) (node (lf 140200686117023) (lf 7969759128750899150860) (lf 140200686117023) (lf 140200686117023)) (lf 974947) (lf 17046683659)) (node (node (lf 46732801155093) (lf 981890278326222912) (lf 46732801155093) (lf 46732801155093)) (node (lf 12101532535098123534404) (lf 972878684648833046) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2089087) (lf 981879282806915096)) (node (node (lf 10625756950164884619280) (lf 1144039658134208608) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 66526963769417) (lf 7969786164642314584102) (lf 66526963769417) (lf 66526963769417)) (lf 3375413) (lf 116560447045686)) (node (node (lf 12819226791) (lf 6493974564656153624584) (lf 12819226791) (lf 12819226791)) (node (lf 57731139018789) (lf 8781623065464292442182) (lf 57731139018789) (lf 57731139018789)) (lf 3408249) (lf 8043600165833586163756))) (node (node (node (lf 581639) (lf 8412670160794827784246) (lf 581639) (lf 581639)) (node (lf 106115691389105) (lf 828753600833699860) (lf 106115691389105) (lf 106115691389105)) (lf 1859795) (lf 119855827861556)) (node (node (lf 13745439023113) (lf 119852807929928) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449731143) (lf 855785094605422618) (lf 7449731143) (lf 7449731143)) (lf 3252619) (lf 1026926274868150296)) (node (node (lf 1351717) (lf 1103489670912180246) (lf 1351717) (lf 1351717)) (node (lf 122610245066907) (lf 8560289140584953397286) (lf 122610245066907) (lf 122610245066907)) (lf 3440961) (lf 12885491776)) (node (node (lf 12282388643) (lf 7231871349203642138632) (lf 12282388643) (lf 12282388643)) (lf 56631493189671) (lf 3383707) (lf 9150539918246993887276))) (node (node (node (lf 1400971) (lf 119852807815226) (lf 1400971) (lf 1400971)) (node (lf 14161600707) (lf 7969885233938512265236) (lf 14161600707) (lf 14161600707)) (lf 8523800679) (lf 116557561364552)) (node (node (lf 12684894363) (lf 116554675699796) (lf 12684894363) (lf 12684894363)) (node (lf 102762974726248130400518164) (lf 891813892027105312) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293453) (lf 136347495694360)) (node (node (lf 1035923583015338118) (lf 1103509466550960216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69825364451415) (lf 8781623053369664536624) (lf 69825364451415) (lf 69825364451415)) (lf 3473749) (lf 17046683720)) (node (node (lf 135802102669479) (lf 7969849198544423469064) (lf 135802102669479) (lf 135802102669479)) (lf 66527500738633) (lf 126452897726488) (lf 139646432919604))))) (node (node (node (node (node (lf 286731) (lf 1116998268757737524) (lf 286731) (lf 286731)) (node (lf 9076653869361651925158) (lf 8560172030501967134728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040878283) (lf 1105972)) (node (node (lf 11610988677) (lf 1026937269984591930) (lf 11610988677) (lf 11610988677)) (node (lf 14295802051) (lf 8560262109091584475156) (lf 14295802051) (lf 14295802051)) (lf 7986667575) (lf 1117009263874179083)) (node (node (lf 12684894349) (lf 8486484175180238897236) (lf 12684894349) (lf 12684894349)) (node (lf 1098997070630109332) (lf 7453376406470775062560) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455) (lf 100067101294636)) (node (node (lf 11745468587) (lf 8559919828922833928200) (lf 11745468587) (lf 11745468587)) (node (lf 14967062686) (lf 891820490707484740) (lf 14967062686) (lf 14967062686)) (lf 3490135) (lf 126458065109076))) (node (node (node (lf 1597579) (lf 1144030862041055284) (lf 1597579) (lf 1597579)) (node (lf 11585104749883086422042) (lf 7969669056758351577100) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 17114718439) (lf 14630871130)) (node (node (lf 1543675923) (lf 105558888218688) (lf 1543675923) (lf 1543675923)) (node (lf 15436669062) (lf 7969741119849947774998) (lf 15436669062) (lf 15436669062)) (lf 1121531563521802424) (lf 589848)) (node (node (lf 14966595743) (lf 1144050653250650198) (lf 14966595743) (lf 14966595743)) (node (lf 66526963769431) (lf 999900283352629284) (lf 66526963769431) (lf 66526963769431)) (lf 3195173) (lf 14227767348)) (node (node (lf 792728653582860428) (lf 7305586267904576503816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15369789635) (lf 8191246185913173721150) (lf 15369789635) (lf 15369789635)) (lf 3457383) (lf 126459138850916))) (node (node (node (lf 10000343173) (lf 100060390441014) (lf 10000343173) (lf 10000343173)) (node (lf 1144019871287656606) (lf 7969885229540465754124) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1007667) (lf 981879286095626284)) (node (node (lf 47832447000599) (lf 1035933474257371200) (lf 47832447000599) (lf 47832447000599)) (node (lf 1486230763019452426) (lf 8560172038198548529174) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 14093884496544365527102) (lf 116553870114840)) (node (node (lf 2886000675) (lf 1103464381204840456) (lf 2886000675) (lf 2886000675)) (node (lf 1777876) (lf 7305766428382346068006) (lf 1777876) (lf 1777876)) (lf 3522869) (lf 139650191573046)) (node (node (lf 167129056116752) (lf 8191075019440519381000) (lf 167129056116752) (lf 167129056116752)) (node (lf 107598678076773038304034852) (lf 8560289168072744091736) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539321) (lf 864785691287486508))) (node (node (node (lf 40133852209157) (lf 1144014369366736950) (lf 40133852209157) (lf 40133852209157)) (node (lf 869299194305052832) (lf 882806691967041556) (lf 869299194305052832) (lf 869299194305052832)) (lf 958565) (lf 139646432870411)) (node (node (lf 18143619751945) (lf 139646433149000) (lf 18143619751945) (lf 18143619751945)) (node (lf 6107619411) (lf 7305649331493499338784) (lf 6107619411) (lf 6107619411)) (lf 3449251) (lf 136347495497752)) (node (node (lf 10773348927598900822020) (lf 134704671424600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 122060489179290) (lf 7969885246033140170794) (lf 122060489179290) (lf 122060489179290)) (lf 3293511) (lf 125357211287616)) (node (node (lf 1499191) (lf 828759097586614280) (lf 1499191) (lf 1499191)) (lf 128108608643239) (lf 9059893259) (lf 8412697176895033917484)))) (node (node (node (node (lf 548899) (lf 119852807815220) (lf 548899) (lf 548899)) (node (lf 9076653868811560468630) (lf 8560181037701221892104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15973761194) (lf 475147)) (node (node (lf 1302667) (lf 125351037157434) (lf 1302667) (lf 1302667)) (node (lf 14295801989) (lf 6493974572352735019030) (lf 14295801989) (lf 14295801989)) (lf 17114783975) (lf 136348502523990)) (node (node (lf 103364428988556) (lf 1117009263874277460) (lf 103364428988556) (lf 103364428988556)) (node (lf 52232775720983) (lf 8191327234213792120864) (lf 52232775720983) (lf 52232775720983)) (lf 3162391) (lf 116559775957036)) (node (node (lf 26941055131685) (lf 7969660047360073564168) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332690051161) (lf 1044942878038360132) (lf 53332690051161) (lf 53332690051161)) (lf 3318163) (lf 15301640278))) (node (node (node (lf 7158066364012550996100) (lf 119853210615860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564735) (lf 7453178237092054122508) (lf 1564735) (lf 1564735)) (lf 17114718383) (lf 15301927012)) (node (node (lf 10403094675) (lf 1144019866924679232) (lf 10403094675) (lf 10403094675)) (node (lf 40136939708425) (lf 7231916392896497319958) (lf 40136939708425) (lf 40136939708425)) (lf 1007675) (lf 786456)) (node (node (lf 12819095703) (lf 1144034160576036954) (lf 12819095703) (lf 12819095703)) (node (lf 66526426882073) (lf 7969885242734605287460) (lf 66526426882073) (lf 66526426882073)) (lf 3260711) (lf 15301640244)) (node (node (lf 11879702699) (lf 8559964864919107715080) (lf 11879702699) (lf 11879702699)) (node (lf 15504007331) (lf 7969885260326791331908) (lf 15504007331) (lf 15504007331)) (lf 3342703) (lf 139653412798566))) (node (node (node (lf 11074183301) (lf 954863182198407222) (lf 11074183301) (lf 11074183301)) (node (lf 1581121) (lf 7010438369321756573716) (lf 1581121) (lf 1581121)) (lf 111830139851395718072385586) (lf 100059182432267)) (node (node (lf 84023517546408279781031942) (lf 9371981922920320254016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1663117) (lf 8560181045397803286550) (lf 1663117) (lf 1663117)) (lf 140204243271870) (lf 100060390408216)) (node (node (lf 12013838499) (lf 972852294155173896) (lf 12013838499) (lf 12013838499)) (node (lf 16644776148) (lf 8560172046994641551398) (lf 16644776148) (lf 16644776148)) (lf 3359035) (lf 704570)) (node (node (lf 1466419) (lf 7010501413119470108680) (lf 1466419) (lf 1466419)) (lf 1099005867797004452) (lf 3391869) (lf 954857684640268332))) (node (node (node (lf 1122438) (lf 954868679756480570) (lf 1122438) (lf 1122438)) (node (lf 5033746499) (lf 1044936278552674324) (lf 5033746499) (lf 5033746499)) (lf 2007269) (lf 116553870163979)) (node (node (lf 1269787) (lf 1144034160575987784) (lf 1269787) (lf 1269787)) (node (lf 14698569875) (lf 7969741125347505913888) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 1117009263874179096)) (node (node (lf 125355869642884) (lf 1044942873542066244) (lf 125355869642884) (lf 125355869642884)) (node (lf 6510321749) (lf 7969849220534656024624) (lf 6510321749) (lf 6510321749)) (lf 3490121) (lf 14227767368)) (node (node (lf 11437512784544503578662) (lf 882806691161735176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9076843046387410583718) (lf 9060286488) (lf 1116987273641721900)))) (node (node (node (node (lf 1204357) (lf 136347495497780) (lf 1204357) (lf 1204357)) (node (lf 136352328261814) (lf 8781623031379431981064) (lf 136352328261814) (lf 136352328261814)) (lf 7315693613) (lf 12886040640)) (node (node (lf 1433759) (lf 1144034160575987770) (lf 1433759) (lf 1433759)) (node (lf 47833655337027) (lf 7969714098252183502870) (lf 47833655337027) (lf 47833655337027)) (lf 13872496543863466164312) (lf 125353654517856)) (node (node (lf 2214846487) (lf 9371972926716181774420) (lf 2214846487) (lf 2214846487)) (node (lf 103367511432038939215151126) (lf 8560036937906308562980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424537) (lf 125355869110316)) (node (node (lf 59926672416805) (lf 5903633718300100444168) (lf 59926672416805) (lf 59926672416805)) (node (lf 1585320401457348696) (lf 999907981276201030) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490145) (lf 125358956118106))) (node (node (node (lf 4630585349) (lf 125351037239348) (lf 4630585349) (lf 4630585349)) (node (lf 69823216705591) (lf 7969732107153134878732) (lf 69823216705591) (lf 69823216705591)) (lf 1908913) (lf 16644104312)) (node (node (lf 14161240211) (lf 9150539929242110165056) (lf 14161240211) (lf 14161240211)) (node (lf 48933166948361) (lf 855785094336987158) (lf 48933166948361) (lf 48933166948361)) (lf 1711434936395595868) (lf 17046683672)) (node (node (lf 1318945) (lf 9372063002007264231514) (lf 1318945) (lf 1318945)) (node (lf 66526426865737) (lf 8560289139485441769508) (lf 66526426865737) (lf 66526426865737)) (lf 3457325) (lf 12214288438)) (node (node (lf 11745452199) (lf 7969687068957837836296) (lf 11745452199) (lf 11745452199)) (node (lf 57731139264549) (lf 8560199086184591867974) (lf 57731139264549) (lf 57731139264549)) (lf 3506547) (lf 981879282806980652))) (node (node (node (lf 73735) (lf 1116992771199664182) (lf 73735) (lf 73735)) (node (lf 175926222913568) (lf 7305631310497920057364) (lf 175926222913568) (lf 175926222913568)) (lf 2023651) (lf 9328721972)) (node (node (lf 100066162565254) (lf 1026937269984591944) (lf 100066162565254) (lf 100066162565254)) (node (lf 6375989323) (lf 8781623039076013375510) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 5771837464)) (node (node (lf 15235080355) (lf 1103500665357533196) (lf 15235080355) (lf 15235080355)) (node (lf 104576584825608357357961242) (lf 7969903258232626429990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935) (lf 15435874362)) (node (node (lf 3959873587) (lf 8191093033839028895752) (lf 3959873587) (lf 3959873587)) (lf 61029942616135) (lf 3506557) (lf 1026915279751938092))) (node (node (node (lf 614411) (lf 1144019866924613690) (lf 614411) (lf 614411)) (node (lf 14161584323) (lf 8560172037099036901396) (lf 14161584323) (lf 14161584323)) (lf 8121147495) (lf 139646432919563)) (node (node (lf 14698111123) (lf 1117018059967332424) (lf 14698111123) (lf 14698111123)) (node (lf 102762974726248130400632852) (lf 7969786161343779700768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195149) (lf 136347495612440)) (node (node (lf 127005875298467) (lf 1103509465343000646) (lf 127005875298467) (lf 127005875298467)) (node (lf 69825498701915) (lf 7969885249331675054128) (lf 69825498701915) (lf 69825498701915)) (lf 3293515) (lf 15301640264)) (node (node (lf 105015777091751) (lf 999900281473581064) (lf 105015777091751) (lf 105015777091751)) (lf 66527500755045) (lf 9060483096) (lf 4832313396)))) (node (node (node (node (lf 1335431) (lf 116554675683380) (lf 1335431) (lf 1335431)) (node (lf 34638576050203) (lf 8559955859918876213260) (lf 34638576050203) (lf 34638576050203)) (lf 1648386740300070990) (lf 1106006)) (node (node (lf 3288473613) (lf 139646433230906) (lf 3288473613) (lf 3288473613)) (node (lf 56630687899719) (lf 7231862349700968775702) (lf 56630687899719) (lf 56630687899719)) (lf 136905775456441) (lf 426008)) (node (node (lf 6375596055) (lf 125351037239382) (lf 6375596055) (lf 6375596055)) (node (lf 48934106603593) (lf 7969786163542802956324) (lf 48934106603593) (lf 48934106603593)) (lf 3277083) (lf 12214255668)) (node (node (lf 95119232770189) (lf 6493929528659879837704) (lf 95119232770189) (lf 95119232770189)) (node (lf 1859683) (lf 999917876880851032) (lf 1859683) (lf 1859683)) (lf 3391845) (lf 15301640288))) (node (node (node (lf 2483200005) (lf 1117018059967332404) (lf 2483200005) (lf 2483200005)) (node (lf 140200551833775) (lf 828759097855049740) (lf 140200551833775) (lf 140200551833775)) (lf 974931) (lf 17046790270)) (node (node (lf 10182981044251920580612) (lf 8412697187890150195264) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12101460469257547055112) (lf 999900282413105174) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 69826438225983) (lf 94564442800152)) (node (node (lf 12953329823) (lf 1117019159478976608) (lf 12953329823) (lf 12953329823)) (node (lf 53332287234073) (lf 882806693175001126) (lf 53332287234073) (lf 53332287234073)) (lf 3391797) (lf 12214599734)) (node (node (lf 16040452263) (lf 828750301493461000) (lf 16040452263) (lf 16040452263)) (node (lf 107598678076773038304280644) (lf 8560289158177139441734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424633) (lf 94562832302124))) (node (node (node (lf 1122439) (lf 1026920777310191670) (lf 1122439) (lf 1122439)) (node (lf 106115557171377) (lf 7231871355800711905300) (lf 106115557171377) (lf 106115557171377)) (lf 1859763) (lf 119852807651339)) (node (node (lf 48929945346069) (lf 6443155528) (lf 48929945346069) (lf 48929945346069)) (node (lf 7449862223) (lf 882806692369694746) (lf 7449862223) (lf 7449862223)) (lf 3260675) (lf 5771952152)) (node (node (lf 55528894275619) (lf 1103490771094913056) (lf 55528894275619) (lf 55528894275619)) (node (lf 122610245001371) (lf 8781650069469870669862) (lf 122610245001371) (lf 122610245001371)) (lf 3506497) (lf 116561118134336)) (node (node (lf 12282388627) (lf 7305658325498614562824) (lf 12282388627) (lf 12282388627)) (lf 61029808136231) (lf 3408255) (lf 9371900847131911159852))) (node (node (node (lf 1663115) (lf 6443040826) (lf 1663115) (lf 1663115)) (node (lf 15235342531) (lf 8191246162823429537812) (lf 15235342531) (lf 15235342531)) (lf 8523800663) (lf 119856096297032)) (node (node (lf 10403094669) (lf 1026937269984608340) (lf 10403094669) (lf 10403094669)) (node (lf 119311307530437) (lf 972878685319921696) (lf 119311307530437) (lf 119311307530437)) (lf 3162383) (lf 139646433230872)) (node (node (lf 1035927981531652230) (lf 5534653800828964536328) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69825364451407) (lf 891817192172601406) (lf 69825364451407) (lf 69825364451407)) (lf 3490133) (lf 14227783764)) (node (node (lf 135802102669463) (lf 8191210127429340741640) (lf 135802102669463) (lf 135802102669463)) (lf 15638257893) (lf 136348502523928) (lf 954868679756480564))))))
set_option maxRecDepth 524288 in
private def p16583 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33602c80cc858b01dc162408580e202120f1c46b03c5079623581e485f311a417c42fd88d20bf217dc46905f50bde23482f683c311ac0f0449988ca1262260c4ab09810886257822086b312b41ac4227895e089a112c4af0449088e2578222893b119424e42f588d20bd2261c4ab0985131e25584c6878f119c1e343bf88ce0efa1e0c467078116162e085848ad717042b545178b82145a2b8c5d10b9d14362dc850c89ff172427f44d58b9213522b1c5c90ae115862b185608a8f158c2a345978b32165a2c3c5990b0d15fe2cc857e8adf16642b745a78b62169a2b6c5b10ad9168e2d885a289bf177426f45578aae16ba2c7c58f0b5913662e584d88a4f172c29344b78bb212da2e9c5d7096d173e2e784b68b6f175425b45b38ba612da227c5b7089d137e2d9844e8023137c00844d989b2004226ac4d5002104ee0508057027531f602b81150146039c019813a98eb045463a4c4988d631221abc4ad06ad131625584c497fb01f45fe419d80fa06721e7c46f079d05ee031817a82fb018c0be417f80c605fa0c5c07d03152f8603e8be0894711b4251430788e20c1a06cc06101b1034e03080d287a711bc1e943d188de0f42185c47106150c162388304861311c418444a588da1292253c46d094d0a9e03282a69807122c6014c7b84f62fca09dc13b00d531d60398c7498f30ec401745378b6214da61dc0a318750aa603282a898ef12841a64c6f824e0e2a615c42309a514662e485188a63027c615819118dd00ee038809f032a00ec04144e38022138c298450582460502046c505011931d605480f0986f027461b4c738e161c24119871c8ae7172c2b94575811a15d406540c983d60322283c08d0a0e163c2d6841e8a1314240464c7186060d3a27fc4ff011905be0b781728b6b17442da844e98df020c27ec4fd0a6131b6119873698d7015c01a806a98d3072c13345158062020a287c0e101420322279c19f0105032602b80c90b1e14c40b8800b0006143a064c05709e614540644c678a26147226dc011011a136c26c45358b1e14d206ac06101a930d6030813101a515a62ab8568833f30d4046404d809a067c620c14d02d11406280808c8277310409d4c65839606a2631c4950431318627884f88307087c0c1435786d60b9c1b9835698bf0dcc49e4c5d836609220d5c08b0355316e03a8182989b11946264c598466094a62bc5df0aa317442a842a380ca09d41514c558a6a13f62c784fc8abb16fc2ae44e38b1e138a629c49918a312dc2de85d10b9d313e03080ad01a92fe65fc8398989b11d424c458b8ba2162a2dfc5c10b7d15e62e88578989711ac0e981e28a9f094c275c4eb0a9d131623f8379098931260e981e0988f0fdc5ef4c4583ae08dc11145db8bba176c6104c3f88ca074c111854f0bba16ec24c452f88d6074c61f417580b61414297808d083605d2299c185011a136c299406f80be01ba621c133013114b62dc852c98831494278c5b909e1035e03080d69877016c61d40cf80b202342ba80ce987f07840ab8222987b17742a744f788d6078460f8498838f071c27b453b8a66071e29d81c6808f011c0364c3b806601aa61cc5cb09ed14e629c81c6985b0f042278c2d0b3930c602d8c30986f04540468085186b13fc2e484f49867027c0ca81c68a07140c04645658b721592618c14702e530be137831305410326035800101910126024806c985313dc29dc5cb0a7516ae2ba808c8a2716e428945758a2616e428144d780b2135a294c059006a0284070852380d6023461484ec8a3f16ac28f4045808a01b228dc5c90a5113862e5851a89b7172c280400581e6146c28f84db09c214042ba808d000a0b1226ec5230279135e055808d09fe140428184d709b61374291851b0a2604f407983730195143e064806b0a1e1724276450b8b96142a616c5dd0b651396272853082df14c404684e50a0d05ae0b5801902dd30ae0a381708a73023429c8c298b9213fa606c47509862f6e5ec84968097012c03645cd8b9a12da07cc07b01f1091e23a8bda848b091c04b82448a9b109c26744e989d215320abcc0d0a9d05560aa815708c5309e1158c2588e212ea611c47707f6125a610c47518213016602854e983f16f429fc5d10a7d139e2df84e70aba094a60ec483053e0c5260dc1330715300e2368c028ab3054401744eb89d6156260cc4810989305e09c8254982b15642a4c5dd0a91304e09c86c0982312ac26245418a820954273855c981f176c606c5dd0a792fd625b8bf50a81126e232849a981711b425d4c09818e07c22bdc5c10af5301e24484ce8b131624602c5dd0b75300e20084a28a97139c2a581f08b0717742c14c018b8215020e4c1c901310c5e2438329018e0c5a5ffc45317c52ff60dc818a97f70e5c5fcc5bf0b8216521e6c46f079906760a6819d03152fde11484ba8b4312dc2d08bf58b82174a0a8c14f02a2118a5f9c06505452fc6244838497df12841a74bed824e0e1a254c46d09512fae2368489094d0a960328275054901b602f806c97d311545f3c22d09752f9622a8be3845612ea5f0c15303152f7e232849907822f762de859f8ba2167a5edc49909862f662dd8bd78bba176a5eac46508f20cbc24d4bd388ca11ec24d4bd185d60bb40174bcf895e075c1188220979b0dac256837305ce0d5224bc465092d) (ReplayFast.packedGroup 6 0x17c50989ad0622283252ac25d14aa01840328b9f172e2afc188861e94ab024c25385ef89120e2a12ec09304ba0e2c2f74a19938e28644c4806100be293606d89a0943301844e3805f137d271e4e380e101ce29324e3ca5501ba2a424c8c01d002603122f7c5eb068e2c2c60584a100ca017c5898acd141a28644e3899106062814156822b0bdd2b36566806515b12c2e2f5846d00c212ec5898b0b157e03845804b13812608ac0a04b0b80be27da56cc0e116262efc585499180c2017c4d68991138d2b36032806115b22b345dfc2b50c31264606d899096bf18a409c861296bb024c5f1814096a72efc5ae8b5307ae2d7a5dfcbcb177e0f645e04bcb87b60f7c5e5459199c21642671c48d0949292e2b085e4835b08b404581ac8d0308b4671467980ca018c03080e101ce292c52883db14a517be34085ef027219e2305c689027219ea12ecd3b0636128469f86190422097421c84270c66350c032806100be187c305829f134d350e69d84a1063634fc12e8439084e18cc30c82111a860ad415c83f90c5e182c032806115860a341a34d43894201940308d41159e0a7c30f4d418422182a69fc5eb0c52184c09c839b0b36158431486130bd604e412b81c31a7b108c21c4d3b891212942368401097608ac2f580930282186430f8d39053e18ca69cc06500c2017c55d89f101c22bf2305c5eb0c3e031c3054c5580ca018c21383f0982b0e8c1f745778026007c0b6425d886a10dc603848904ba129229acc1504a904a609480d289f7050c0b94415875610521aec0a901e5087e24884ce83070d7407c40f1858e10742c785768007087c0c8800301e200040058c548007148428f853509f6060c00180828bbb046c05580db0bb934de09c8cab093934d62de859f077d34ce213848f0999341623b8496887f10fc2208d049a63124411c84d09a5f11d424b4d2d85960b4a695c36b06ee0d520d4c22d011606a2694c23504a92e465c889fb055e2e6a5fac46b17e9349e2d98c0103c11536247854c9a4b065451c4ce999d20e62691cc271a45113e227857f05e9348e1158d2180f2008c00a807b018a043a68fc163189134761c38c2a9a3710642614d198b7a14fc6254d1783c634562a385c70935344e03c807d035134462d185429a1f07440f14d0d85b2141a130c26109752fd65fa8c489a1711bc25d4d098b7a14fc6244c65866a0b9417b4c0980fe01ec6324487890e3022683c2e306460bda682c2f71a07078c2c0c5470b01340603c807b0219319617483688b6f08a463244e98b6e168c1df41f183e213a424c4c6580f201f46324cff895e15c267ec07f00fa321267dc47b19f5152e2a585e099ef151c67b4cfb83e2126c274c4e90b8d33e666982f499ef171c24c4cf5836e054c0be4cf3836233c20acc15902b6118a678c14b02f9135602d814309a90b5e03b82d709fd06be23e84c2833706bc0cd8cef829a062a2edc5db0b7531462328c5117a533b610984a698ab064462a4c5b809e031262ac08318aa316a675c1b3039933a62cb85d28aeb01f40dc809880b301642ba4c67823603c463380ca8b57014c01741c7832a071a06cc12901620362066c1170b560332673c36f072e164c2ca85790b7e0bf417b82ad087e125a672c23717a62f646084ce381160442670cbd70981337e1d083c0985b0e8461645e38b2e178a66ec2e90609336e13d82a899b3100c2514cd788da2f9a66ac1d10a8e0782669c57f0ba533461b58398999f0ba41834ccd85d20c22665c23304493326218840c998f074411a81f0998b0b2c1b44cc3873e330614683d08aa7154c6008c4a997f0e942064cbd85960d8a65dc3a9005d32e62e2849a996f01cc03b856705ca16342bd82f6996b11d424d4cb383720922658c0c3061132be1d483a7005d159e1b68566995b10ac04c4cab8aba0952654c1b90339329e25b843b093532961d283ce9947314424b4ca18846133a113c1d3044d327e628849a993b16fc24d456785ca0d62272c05b0ace15942728503000f001c0b94c9b80ee0b6427f4c99802e05a264bc04f02d92ad6093809895632ad415a8ab0992b0eac2064b71992a2ddc15b8b70992b0abc1598b72992704bc0694c79876631e2648c4bd071932060188c80991f025c0a04c8d808a042a645c491099907fe0fa81ff191309fc13e846284bf097c25d45cb8062172a643c3a507993216211841099070e841e24c8189ea021263fc133048506960d284ba988b06cc6214c3f874a104a617c4f90109172e2e5806a9833074c110406d802e01b2606c1250281137627f84dc8bbb032c63380f28bb304cc1c345d7803e05a229dc4cb071509e609780d684ef093c121418584f209dc2314145831e051429d81848bab041425d45d18ba6165c1cb45cf815a034a2e5c4ef187202120e3c1c70105172608484ba841b041c25d4205840a116c10644d7823a135a002c077000914c6038853089e701c4279416f80b605ba2e0c47b187d14a608b8528830701d40c145b985ae30ba123c4ab048d143e08b850e8a2b01c428a452f895e14ba2d8c4af188916be02781688b5b12ac606459989563062035c05700d50d5625683548787119c1e143c588ce0f12078c07301e105c602d8170830b01d40c240f380e603ca041c07101050b1e03b82c685430174150417380b605ca065c0590195)) (q (ReplayFast.packedGroup 6 0x17c18682b10d120e4c4e4431186222ebc15d8bb086230adc15c8bba83db019425d802103da10dc188834f92e60adc4b54311855e0ad41598bb285830f7c27d400380c204245138063154e02540498055003e04040c58a8b155a0454298800303ce2b041158242857b34441e3429d804225b2139c1a30b5d09c62ed8c4c842f065429c4173828606542798083053a13e4296817283db019402f8951129a0aac4a541e98912128a010c021002611c4237829482cf00740098471018904ee68a8c4a81db0c0c4c840cf93f20ab44f740cd85a2042a003c0070c5100361ef85030aca0a84006827304e2033c0f681e9092e137c2dd4043862217ca003c05f000e073c59f8043069a263a021c1cf000e019402f8043129a00c44f840438086073c4c884710061010e003804300be004c00f8949139a12ec11681688087001c0e7804317960e6c2ca851701da17aa021c007039e017c02180cd12aa17ac25d822b16bd03360ae82b1055a04ec066863707fa18bc1d183ce8277018c02f89e118e22772066c3db0c65010e00381cf086204ec638834f08e212ec08081090456087402f805513f627bc4d9898105ba010c066413b800e0fd40e7899108e212ec09d8281051a08b4324833d093a0b042b785c48277024c02f830505d20e1c50982ab140903360398c36806312ec115821c800f295406683f50062001c00f813b055e0acc15e8ce7093a16f42e2859f0a7e165c1cd8397096a0dac0b3815d04ee079432e8cdd0cb1059e1fa81cf00c60184218816712c22c5455084bb0a1e079c10b4167814204dc031806100aa00d40b38b4d16b62a9c56c82cd022e01ac5ab8c9b09d9059e0b38ac515ae0b3416e83df15a213ec13782c50ae614aa0b3c143006a0284070850f00d607a427684ef03c6146c293816702e60e841df452380c22dcc5be8ab3163e0b3416e8b7b07e301dc29442bd839e18da13bc3cb192d04ee0e78bcb019a073c31b806500c62d4421b8b770146018456583f5012a024c24e85c30b8a15b42cb82bd073600dc07081170a1e03240f3813b04ee2e92066c031039e033429d83f10bfa2f2c29145fd8566286c5e343f18a76018c03283ed0832073c030831b18e20d3c23885ff055e0fc45a7896f086a2f045ae8b750bfa2c122ffc1cf069e11c4031806507da1064030897516aa2b3c21a8bc116ba2de458685fd8146038408b80c90bfe091c301453b839e0aec15a834d0a47024c0328959177103360188065019a148c15d82b90a7617f44b98b5d161117f60e7806518e225ac2e5cb5d160514ee15c81cf00ca01842e58c711586038429d45cb81420ae415d806500c22b2c5d780e105a2172c523453b8bfe0fec2fe4523839e2f2c03281cf069a2eea066c1cf055e0ad415980cd069a2eca066c2b3056a00c40e78c7112fa03345ae8b10819b0acc0e7803118e20ad41688a4901360b345e282d500ee018c5ac8bc700c20abc1f8809300aa03842fe829f07be03345e4853b17590fc656a8c71158d00c630e83f1055e0ad42ab8a8914ee0b341688a85143e01dc16a80310136286c0308a53097618cc2918b1314b1148e02a8679022e148a50ec53f03c9286e049895887e318740e7809300ca29fc54083f10c6625665e0838a87e30fec31b43ed87e2115c1f6461d839e25645e583f50c3918961678a1c8c3b18dc24e85c30b8a15b42cb82bd072e0a041b7836b0c3a33343124959855e155c27e45d5812605022abc021002611c4237829512b113f621885d500c6297c53c83df05ba13f42ab8a7489fb018c52f843714c6028c04a801f059e12ec50d822d031629840c88c3109fa14522eac2cd097608b404a801f031610422abc26f01e1001e0328063000e29a452e82af056a299c53782cd086229ac53882d504de0f7c0784007800e155c59f89670ba92cfe0e78bca8aaf073c1a7847116b9001e0e78061000e0cfc69c82af0aae0d3c1818ab90b53038457d4557957a038457f4007839e0194031806100aa001c2ff85e7067a2e5455e8b4315fe0abc15a811701422e2c24e8ba108620b342dd8ba3173a2f5c16e83df04de343406484e5098a0a82003c1cf00ca0d141818007083f107c15c82af1731107e5c382b5171d001e02f806508622e44049806300c201546708b87171a2cfc55c8afb05ba0f7c1c580a1022e12f420f85a90aae14b4003850899c301940308055055e00dc55d8afd0142045c03584ed09de326c61c8b93059e02145224577879615da62ac4f100d5308622684410629295e0328061152a037452b4c0b88ea13020f5c2cb081903360f580cc97970cf4192868e9783123c62a469984663082331c093003a03e2283c06300be278402a8a1704ba141a10bc22b042d1926324866302c61a625dfc5bd161714fc0f04acd9a32127252ac1cf0699286624484a48c27018402f8a188423123410884a48c0f02f417e45ef85c60bd22cdcd1103c10976032805f142e0f7c50541cf8bd62b4c52a82130126050456685ef04ba017c54881cf16be27120e7c06300c218a4309860716be0e6c54b85930b36037429f856103c609540e7822f041d2b66031806100be278455380e115dd17be04985ee95a711b45f14acd94aa09740308a9115a6350412e8a9100c22b4c30f8a0d0126050458780e10bd52a4630f85eb065218a2506c06500c2) (ReplayFast.packedGroup 6 0x44003834d061a073a018c5bd06da0b94018409d89822f6424d40858342062a02cc117014a0162033c471008711b41a240318af20bd2008c011000203742f540118002004400380df0085004600380a300220a6c2f940118146017c00080110bce27140038055006228541568a0305a2019c4c24031822e017c0538093086e27ac052805906262834218838b097a141a008c05f12a20274130805f000e00040518167130a01c401c813712a2018c4f080a7012a015400f803114262fb41a884bb01fa08b44db818b02360d744f2851d0a3e051c2898011052e032a018c0010072029c003831300621a2433d85111872142c04280bf013e0dbc12b839d02df165c2af416780be2544106411f88b2118410740a380be000406d89c500be25445ae409d800202e42f5861300c202744ad8b5c813b017c2f5800101ba252405c8b5d0c25019e01c8071022e00dc04e819e8063047c18980ca800f0004032806300c2001c019803100ce25945a08abb01ba059c20f843716d6028c61d84ef187212ec04281071489019e033816780422d7401840678062001c0b3806716b9059e003803100ca059c13085d482cf11c45f7834e8193068c009406780ca00844bb82b912d500c6003800100ca00c457e806715ea059c032895f0191059e03280331462026c61780651462026c05c8a5700663152033c0010062001c0328061152a029c05c8a5700c62bb461d84ed09de142c61c80a30066015405f816716060a0c042806714622bc40268ae709aa01dc1678b0682cf019416880851461033e23c83150b0e32e201ec03718c230ea018c0070002039c2f540138026175a003c05f00ca01844d38001000e00c44e18117014e036c06585111872017c0328061134e270c053806313be02e404a8055003e1a0401e898305a20b3c5008a09008209b4033818b13c5019e03a814709b100f601c8037813a0212018c06500be25345ae401d817e003e286851c800f001c000400988ba0c22003c06500be2a44505834d039e0dc41a38061134e253405c8b5d1386036c2fb83730bea0ba41b182cd06110006032806100be0154003800100ce00c401b801d001228044d3898d023e2d744e1800f097604244c1810100e2027401e8085136a13d4055851901e60dec61b400f80be01945ae89c317c6182c2f94009803a0194031806100be0b6c63b80cf13ba26945038b5d023e0c4c1ed89c1001227a421a83ed0d1900261ed80a509ca0a84004800f02dd033e63b82db003a017c02a82ad13262d744e484bb0212261c0808071007a30dc4dc40378062019c003806500c6018402f8055129226244f889db134227bc16d80cf023e0c4c1358431086e2e444f383df054215a401b8071013e142201bc5c91301007602f801d002611c406289448063069415c80310002019401b816718ee25dc5ae8b0c82cf00c4032896516ba2bf201bc1a5006e0ae401880670002001c032813702ce107c69c843119c22e6a0b3c11901420194030805502ce294454080e108622a0c16f806b09da0b5c27f8a7b00e218920b3c37100ca018463b8167159e03842fb8991060212ec2f983730bea04041b241ed832a020a0d2c06500ce00c40308ac312d617ac07085ca806300c415a82af00ce000403081ed034a09640708c77158d09660b38c7716ba2c120f6c06112c62ae45ae85a88063001c0008067055e0ad401883130be506962ab84fd14ed00c60308ab9158e1284030895d006105ce030805f0232047c4cb40ed8af20be2064c09504be06940e640678002001c1b880ed059a0d1c01082ff06c60b4425d86631626042a01ac03513e20adc5c3403585660aac4f7400d88f2126a000c1ed000e0034000825c8007126460f81e280030254049806500c60184548800114fa2ddc4b98acb16a2028c25d811f020a2c24070850f0192079c5d2825904850006139843115220254030801f055e0a7425d84fd020a0ac405180350002019c1168109031605cc0018a9682e70c4c070864314660644579403585b6018c030801f154e2d34577831304ee17a42948b148003028c157806100aa007c0008a97158a046413b82d11542289c01a817280030b6c02a811f062617a400042b1855e019400f8b7115ee09dc2914001814613fc02c84ed000201aa139ca9100c209cc15a830d15a909ce548806500c201545bb8acb0622028c08f82cd05a22ed452382d7190109760068065000e018412e8b95061a2af212ec065000e01841598abb061e187a006c27303da001c548806500c6018402f805513d6282c4d589e105b6047c189800d142a0ab41ed8a03059a0b4450889850b72027c272400d8bd2017c4a7806313c2254c03089ab00ca282c4a8805507ea12ec2188105142e09744e2868d014a300c006868e84e7017c548898e83db019402f81ed04e626344c782b1086e264a139c1ed04e60ad41598437150d09ce0328a7d057610dc54041ed800e09cc0f6430d8626187a139c30d00ca018c030801f04e6041421b843507da0e4c15a82b316b22b545e4831307be1a321c9c06500c20c4416683f105762cbc5848acb177a0e4c5da43f180ca01845e18b33159e2c345db839385be0fc2186c06500c2017c0828437086a0c3450589a713860c3c1c98688861b018c03283ed00c2017c18689ab13c20974189868c861b))) (q (q (ReplayFast.packedGroup 6 0x12922b7c56f122120261a381e89007084c50c439383a20e4a3ffc36f06d624222c8c59107311c2e1b7836b12091bee1b7836b11a51bc61b7836b10391bbe0b18d268dc30fe466f46cd86d6148a35ecc8905511a3e05e8d028237074408d468d879a014c0b4468989362f64261468582721af233dc0b501a9066623281988a5b164c296458d827233a22bdc58d0af6028a18bc2e706e60c5a08dc0bd1a06046a33cc371072d198e19d856c8cbb0dc4268465986e234ca220cbfb09350f6e1ed854703c2111c2208c9e8c931e1c1fd876e8c870cd419c88f28c6f24441a086f08a6324b4172890e82e305c440b883b066220920b8c63702e214c231bc811066e207a319c36f06da22f20d2c633034a187c003c6ef000e2402319c6370a4e18ca31bc8fd121e0cac46a463391e60c7c490462f817a29b2314c34d0609189631286cb065e20a2312c341064e1b2230fc341064e0cf436f461d811e050468046138c260cbc1a188de8c271b8419586f287b7171c65342e185c211341ed460b97e60fba019c379064e00ca1edc3db0611180e0a881688a4712b4291426184c210ec2238d168bff31342fecbdf0b7a112c585459b8882166a2fbc4170009143620b850c8beb058c3f444e586ee13922f9c1630e2917ae0d884388a1b058c28645e989260ebc23145e782c61c6a2f1c37d06ee2482130c46504c1175e2328c9e8bab0ff43ae45cb82c61c4a2e4c465194514265fc849a84c314242d9844104c117061d183ff079916e663d83ec872b08d42dc8395071e095452585988b7308d45e983e70b760e445eb85988b5302e46674039892600e22d0c2e90b13014c02783088a1b11ac28644e789ce126228dc1c30a35161e20b857089fb058c385449789fa125a2c0c4770a11148e17285228aef0df448f457386da0dbc417456f86da0dbc497456d817a067a2b4c46b1a4d0bf668182fc8acb0de4260455f874211dc623448583a2121426f429187a60f3c1488cba8aaf34440f2453b895611d42844531864e206a297c5970a5b0de41cb452b880614a624683470945149e190833711bd148e2348cf88a3b058c27fc4ff17a5146e09b82568a33122426645178666142228ac1630a2307440f0450d99aa12da21fc3f71a09067e21f819e888b0e8c1ff83ce85f715142a3857f096e111417d450b8922134216cc40105b114262358c9e8a0f0b94171891a8a0716841e044ff83a22efa27ec5bd0b162f3227dc3fb0f4d0b5616a849a89f3030401744f3983e1272278c5e3072d13be27688f106861bea276c33d06821b8a272c379123513661478cb089ab11d464e44b988ca119c41f441f846209b21f8c0010d090f9e11a826c82e711e40b9416f82de095a113c0ef044d0f6e05c81e2872702f40f1402b890208d4261401b8056006c0624361817203bc087435d846631346028c18869f312c60f8c4c84d709ac2f04311981e130a0cfc49b0b7a14fc2bc819e861f2efc24e425d89560972186c5bd09390bd666982fa85bb12844df42d989160fa216bc37706f223ea0d1c33503450b5650e85bc858b0b9469542c190021ffc401880710120a761728d2b08ea0a72158cbd709890a861be8b82853b162424c428388a212ea0abc22702ae312213bc5db093509ce20183ce84db32ac5e9426b8b7e3132130cc0103c5097e2328469104909762b885bd18990966119852e848f0cc419988f683db0bf42c081e4838f122426841a586620ccc18e88e483470cc418e86de8343315c261419f85ee11340f14199895611d464f4183842a259a0b9c327193d05c619983350d9903c616c80f082cf0d0469b414789023392094c4af0b8100161fb800482370db463240ab8156319a064c465048d02c60588128816f08d42cc409b86da32da04ac09b0a290156096805480230f9c0084093836e2f82042c07300ea089a041c163033101ae05e8d0680cb08e410f4061836205fa02fc029002e05b202ac0b7030501060a18170807b0ba41b2403988c6061401bc3af005d00ce23a8bdb0981008605b836101f1007e1248c8b0485004e1d882c90819004622b845308ba05540d8817c800f0c8c194832f121d001623b83a11a6a1262000c0010022001c00282af004212ea002c05f002201844a384bb0003004400380010126018c030805f00aa2c4c0198281055e0104156899b132e007c4d784370862267c4d880a505ba0f7c0098103059e26544d480a9022a00141a98d0d06a232444d6401380be018421b899f132e029400f805512fe0b4c61b8013132a05cc331835f135900ce589806100be0044003800100aa00cc4cb801f134a0b44166897f135200e416a826f006e13d42b182c506a2198c61b899480670ad401984b900c22d7404182d1007a2a6451084370aee026c54781c7151900f603082d1056a00cc03280630142039c01e8a29155200dc27c84f118d630ec55180c9156100f616884370aee10c401e80e7014200cc031806100d613b4277851b187200dc51282c1145500f6073803300c601845118a9b007a2a72041c06109722d7404a806315262a9456380e7086e10c45578ac918760f7c276851b186213ec555819d153d0086030802112b9004e02f806100aa10dc4cf8501187207b40418999031a004a00fc09500c2017c00f807500e22674042897e81470db417282f48023) (ReplayFast.packedGroup 6 0x14646228c06929f01441824221846e075c11041ed875607b24a6c4211929153e5e782310a9d252e3d485e70e6525264a480eb01c22aca4a4c94b133d19764a480eb0cb9252e07189ea92932754071899883fb05fc0be81fd02a9251e115810c82b305640c5494582b22ff22ebc5d708f611e442845fd88f2175a111c1d7044506de09880d682f701d40398a2c82a7054c0db817a80db01b406a41bf837e05fa1d6c5fd087a0eb22fec5fd093124fe1b98cd082d305dc0b444d5864e135249ac3ab07d524be2a38c48925b08a4634491d81520454079415b8316056c2064903874a103a446c88d0ab52356211840e8cbb03845504619845e1972000c0010c31227e23c813a873704e41cd40dd81ba078a2a5c47f0a96131244bca4b009922362a8868e90ef0864132468f83a6088a284c36f06661422271c0dd01b6272226fc4af03a6137a0f7c1d7046207ba0a1c1cb0871002600483d08083050c27180408197036c06544d781160b4a25cc46b0971045e03984d68197045c065458788ce161a035c06b03a61a3a0e0c489099a07040e348299a66109c2a683ff105121d66558498900f06d455a423d847a08ec04c45db8bb634ba3fec3770b311fae03c807f05a50e9e5e38bb9056a284a160c1d304660b02145c3a705160f322fcc5f9067a0d042f845f98bf20d0c34145d188be115c10443ef89260fba2bdc2e905da03e2018c86f0061048609080f887e30de42e842c58af60b12188c23306223122022c425081d00c6018831b008a184c1f887eb051a0b4c185830500fe030c22e8bd119820f340a68431081d1fae0d280308e0b271c4df8a4d131115be0e982508a63063c12944c1895e1ff2219c28d0b8107b6210840e835f31240cec18f183100c61d28031051a33041e68431081e3104061854081470dbc3c44031806224041d280a311aa0f3c1e682c30596057414080531882103c210819d108a24642b781ed017a1c120cec419033a06bc1198758835f10cc0d78530833b201c43b887512061302051c3a51202011423780a30fd610c425d840f123a31040ce804f012e21c23f5c3a5059a0f423efcb611a4a2c62366c36f0f150e760ca8b631482064c58f425786de1d320cac257031e065451e4257946e064458d42518466088a018c3a50062235416683cc806300c4051c431197d00c648083f5093a171c2b085c50b2e16f42bc853f07fe0e9402282cb1a1609442b7892d00620a041e8843102ba103c620804f021604dc1ce87351892227a018c0310d9a22346248c4b0172042c09b82570fbe028c3f5488d912e028c446425187fe24041fa8045125e10c416582c3093a171c2b085c50b2e0e9420782cd07a20574620804f021604dc128804d0ea61d341b7839c925f342c496c431123b0b2c1d2840f059a0f44484819d012e03e2321c0f70c850d9e1c58366835f06bc2ef858b0f120b143cd48d5874a0f3c46a80530799244632485278666149a346c0970399053e22f814f0d19243e09580f8921300a464c40cb814e032a022c045120308ac68548958416324c103404588de12ec02282d1021215061a6830a886706bc2ef853f0b161ccc3d18c491a562252198c5e3123a0de449642c18a82078212fc46b04bd0a7604b838a808b011404582d1074a0f44165890084a30a7416041078902331a022c08b05a2170423783a507a20f3448082c3008901361198254808b0fd40ae8045009a103c20c84330976040c084810704a208bc1984903981e3122198c331019206bc2ef853f0b161ccc0f08c49089a2254695889c86630cc4481849d0f61240e2de853f0e6a31243ad4251868a08740d2825092030e9465f8413029a23d247ecb8111f32e7c25f8ba284a329b457189f516da2bfc1288c7c91a7213c429833310ad228e4698a72904f124c3ed846283db21140f689188fff08cc423476d8e8e1d6c118876c8d9b209c05188348c3f228c63687388c27187c309456f8ffe15ba05ac20b016a118a12bc2570f161e943ce81970d9923d62098425031523561d2841318820f3a466c10309751f6e0ee88cc800f1f6c00348cd83be00ba451c235046e1d22344c1bf02f9131e23a868889831304263847d114608cc466409d88ea0272287cb4513ee2afc2878b0085af0b5c46a48d185ce0df460e48cf97a200bc060830691730fec392426b86e209aa198c3310c6f22e431b41af898e06bc49a8377127d230e0e9830e834308cc0d08224866323e448c8331128122e619b833311e900c646888cf115e22e446180311845234e4698ac084a32e045b6825115fd23ee119822091ab23f41be890291a703744fe48c186e61be243bc8c106ee2322439c0b5041d09260ef8206824b049412448718282042a437c46f17cd1b0e6848c4c853b0a7462485470b8e12646268477119d0a76439887110de0a7443b464385de0d92135c26b1815001e00386430d851bae19b83430dd51f6e3ed88bd866e0c843e847db8fb60cac3e746c38dce0c7c37b43238fba1f8c19186c2857b0af40f045ff82c617fa41fc0c715791e0611a82528ddf058c387417388ca05ca2cdc4670ddd0eb62cd83c0806f0eb401b45e188ce20fa13bc47504ed148e1b7878089ab131426a85e0861b0ccc1b7846707b615c429183bd061920fe0b183da905f109c6998829988a10e240ec48b0802)) (q (ReplayFast.packedGroup 6 0xf6a123c663030e2554090836d061a05c41918247082e2232123c24711e10c364cc830d082e1f643ea89970fa10c361b68121061a205c44687d8861b0db409085b30ba616fc2cb843f0cb20c344c446599022205432c8396933323dc47888e1132f0db4006837317f5061e000822d17ce072c68981a908a2108c650818718861332331c88310fa0db43fb86630da926560b186fb17e926460908bf4931f0c8442843f787ee1de230bc001084634f467e8617081a311422b8ca0931b0fd42f4442d875610b40f5498b8d8a058c37149898bc21f524c3c73108c526161d288d48e63000463c45dd8e621772090c4af0e950446090811093070a1c182413b817a04ea227c2e3089d14c611c820e888f26f454780e515ed0bee1188531179d0bd60f5845d197906ee3bd87a907f21eb20acc40d082606ec0ac41e385f6078c223844d05e917ce2f9872c917b11c40d2897c864722f41914981831e28d24bfc07100ee28ba4accbd106110ece25584af114906261d98189081d15de2bb893c8cf319e465e48e597a62f6401548b9986a083a446c16317e91cc630988f306521b9a30cc3330e79177630986f711ca0cfc490445b88b6117c1f5455d92b21174660452581de032a289c181044900ee01d8c2918650e66130888486eb22e439842558466157209ec5930ab604e409e8c1684470ddc35e413d8c320e62065c88d04a9016611881d717a609b467d85bd0b8e036c08c80a7019615442b08513179e088c129852500ea1774052805906ea04f24bac98b01ca293a2aec2550aba31320d3c17d19ea06c40d3495f845231744af45d58baa1d9a4afccb3034d24de118822291df29642718a9891bb257c65a482f843a0822403c15d04b11af61198276862b0b9c1be8314898b08dc262452f866224da18fc31f0a5d18b609c88068acb11fc2b245e98bd215320dec453037905ee038817a889f11a422743db88d60f6a186c4ad06190bee23482fa8107105c04145e9978220ba2acc1dd0bd113ee1fe84fa84fb09d413e435f91ba23bc1bc88e8842f0d7c316404f809e156204fc09f042d06f622b845f0d7900de06180c1006d05fe0de817e900f01342ae880689f30a3414583cd08ba0ea418484d909f125a621380648a97031c11b81d70a9514be1b7852e890f075c243496588fe08cc62c8a4b18210976232825c907f0cbc41f495f8aba0132279c16319bd024604889ec840f124410384f304152556233846911ad1bae27e832b0dd5006e181801a8a6701d429942098412082c0de815480a30144268495386e201e2438c46518a50f0620b81630b3e14fc4af83c08fff0e7c21e8d1b081d06160c2845d19890e461198199196a09dc2e383910ffd201e1a08cb48fff158402646979a1232d228bc36f0a2d1a2e193800c89ef08cc26240e381c2038c4c242bd83a60af2132c3f708ee13da028c26504c6201c267401b80a2006c14a4191810206443ef46838846019233fc231046e22ba221c5b308860efa2c8c3770b2119ce1988940802700b40c581bb0025198624784890809195e1658c848c8304cc2a6463f884a0262316c12d070d189e22c84610411052e344840e80c7018c0a54623814a14e20c2c2cb08250226044828f05a5052e0a5818482ab05540be461d99b60aa413f840c87a30e941e84617899a115c206427d84fa0c222d5cc8917e506160c285aa8aa7154c347461186760d04485460d8f1608cc3a64609916a08cc443460597a621aa2fcc0a50289072e23681cb043a258c033896689fb1dbc1998774821b022c086418388da060a1c6c46d042a25a21c4c421126903161c482a10131009606284a3004a0d1a093c1270281098611a87fe839f1c8c27e8766804b00941c58385025a2552062c025018905be2128438818b11645f8838b025a331203dc811189621fa03cc13902de0e62012ccfd0846254c28c8371039d008e1c6807900f6042c1308023002a031401284150cc1009601283fd0cad0d9e5e98c05179d0986130838d00f201ec2fc86050cfe0d9c085460586d61a0a2fcc261071a0094011801507fa17e40628367082a1a5c1b586908bf301e403d810a8b5f25943184261804a17e42d78415071a009403c807b021625fc05c82610ce6227c345426187fa190420b82608b5f0e3403c8023002a01ec062810a882b0a343f5438d811e348c0a043679812008c00a80c48543023c03f807b06cd01f603f807d0829092e22d845f07d1024657c80e1156d009631d8d2301220fd430884af091a023c01180150c1211ac0e9824b017203140f18c090c3a151c313862d028208b41b584a30c0a12dc01284170c61092e047807900f621c2048c0911a46084a048cd2307ea28642528975011e0e34048824b0c2e183431f86110c4e188c11882a0804b01e40118015004a01ec085897f0b5e031418183d292ff08b468049778122023c691824292eb01fc03d845906d125be03f807d08250026146800892cb01f403f8c3e802333d4008840e92c711b423881a492c311ec67b85108be717cc3cf495f889607824adc41712b501162298044866f0cdc19e890a92a7108c4a9843880c306fc030843892bb11c45f344f38482034a097c0b909e502d6103820b025e02d406944f398960c6c279495b82c60eb24acc28d060917fe23a84170bfd25561748cc492a7) (ReplayFast.packedGroup 6 0x52e67a814a82fb05f434485ea85af0b5c3c54179892610a40bc83ea864327d453680e715fd0126024804b07a50c4e35383fb0d6507f61e983cd08be115c1d481fd041d0a4601183f507a60a2414841fd8d1233cc21c41b1836207f2186c495006200da16accb50b8e15842de855104661a5c0ce8c5884ef0dac1b789068497189c0aa42038aee24a2100c6110d6100de01b815b89f60fdc27d87768287056c2084037806e0fd424981ed08420e240a18092822f172c39540c7859a253204ec4710f9e209a01cc1c3087100de01b845f08c2031c24a8023069a18a414383b8806f00dc21383bb083200e41b88613013900de1fa8037049631ec4a640ed870a0e2c0968368806f031c2498495069a11c401183f5006e16ac1f4403788ba00dc18340399a66031c238849500460d3408b80ed0c860ba466e83b70071045e24a821d069a184c5cf40ed8776045c1fe84e50f3d031e1af80ed0832109c1dd84c70baa08cc06340ed8baa125401183f5034a17a41dd820106e209dc35e80c7865e0c3419080ed018e2262100c3f5092a08740d2834b12ce0ef401185e90776124c47e820104062af42d58495043a0eec47c8b9f196a171c2b085d5172a0c4c16a8c170f190ef624983ed08b616aa1ddc77d07fa1eaa1dcc471104e0ede4a7830686bf13f41fe8336828f11d41b58146865f18241fe887886431b541fe86da809f013c184430d8fee0ff43fd42d58dbe0ff437a426184c21b1c197881a84c30c8419d86c881db149c076836f018e098437c86d70a760eec34b40ed8a4e0b54379892308ea03b216ac479061a0b5436c43418266026216ac4af05c60c84232800d068216f2076c0bd09360b5468b85bd077a113407643418a7e074c62483b70b690c3617180bd08f200342de857905f20ef416a4261801a16f42bc85ef07720ef41ed417782ee0fba063c36f0ad901ee03d8c27018d051e1bb8440818f13f40a380c704c232d42dd8bd70eea13143b8426180f6051c063847b110221fc130830d045e0d02186c92d0a39098643f8879026e14241bc887a828f01ec0b3812110b2215442788d310a632d41b785bd028e08bc2c387bb125a04dc23a8853109e14241bc8850828f059c1f98858818f059c3be407b82ce0984186843f018e051c2ee807a822f0d7c1bb837d11bd01ee0eb8bd311ba045c67d85bd01b618b429f807a818f059c130830d018e10fa1a0c4d510f5031e43686d506821b545e985bb0a9221ec06381070fed10fe0b388af110a1ba421f832f11cd10fe0eb847b19f6107c06d8d171031051e45484d5114d045e0eb8bd3028e239446e8cfb0b7a171c16f85510ac2094408b8c58873308b4086413b867604ea186c16710aa2164423839908e22f9c186439988ea1fcc427839902761b3a1f9c85309aa214208bc0a5022d054e0a985b88733263c427426184c2212c130867f10d909861cc823104c22162123c3f31929059e0b382470cad059e0b38489084632842ec8518848f2574123416782ce309c1234167887e059c373443f82ce091c21f895d0d7110fe36285f10dc6105c4c5895b0abe0fd42f486e482cf059c12384b712ba10fc479836b0cae23b221fc95d0bba0d3425c84ed0a2a156c2de8bd5087e1964471854d045e305c45345158a7e347c4ae8657101d13b63fb887f10f6058c1b5847905aa16a443e44b98f6a1f543e887bf06d6227c2d487d2896f091c0b388f110260dac475888109da23dc1a688e1199e02e444f4341865e21ea186c7f30f76211c32e81631a11059e123895d02ce0c3425b84ed082e1f641a087d4896f12e420b87c70fb21f5425b87be897322ac47b88f1110212de09c841e861b059c2ee824712ba12e4090830d096e15c42a385bd17a61f6428a8816861b048462888f682cf091c4ae85350bba0c3420b87c70f761f643da87d50f7e108c248813d043e14fc1178c490776059a186c8ab11ee215447888130fae22042488139027a14fc624830d032e254a29ac5dd048e12e429a895d024215c42de85fd0bae124433188ad102e2044479466397aa198a29ac1211156215447884910a69175e09085d710ad17f609088830bfa21ea32ec8570d9e2f5442844ed91ee13b447840e58cba235c57480e51519235e32e89ba919f08e44bb823c82230444087451b8172146a408c46702422fd429a81630d7114d62b8813c890f08c409c8535090d147642387bf0a3a1fda28dc6810a3606b2407c81106d6203a0d5c22d035500060008958809f00040274037800200da028c00100a113e600084f88c7f000431f48278002209a446c001195d031600080c490530004414423d800208f240ac001119d1f6e00087da901b0004656429180020a4201cc001007115d600085749017000462241c98002072204cc001013100be000802e8f9f00045e846fb925e1692123c2470cfb061c32b46638fa217844064659801a237a32bc4230596195c0f5815b08ae16ce0dc8ca087e731ec1f94323800208ac67e84bb08a208f4650430d884630ac266822f092209b442a426584a606040e181a8848f1dbc123846d02422f9c3a5877704ca1f4c474880f082e2652132c7250e1a058c20b836d1321091e123887911ae236c0c387cf101619f40e9816312b609941fa85e911b1091e0c3824711d623b440787d311d2105c0b186fb0666)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c26b8168871b112c21d87fe86bb058c6414207840e33021adc20307d90d0e30f876c86832c0c15a89c081bf228c4ba80e901be268a175c7cb18261fb205ac4590169032601180c882d30e941e882cb07ed03461ad838680a7124c2e083ff088a03440298168854b0ba423885a10c0506f60de82a507990b8e1408d2c8147028c3d142b185621e0c1b6879485630dac291429588fa11fc3c842838ebe0dbc3b24087896612d4141872d0f061e343d080870ea50a0e25a836f0f161dfc39384f308860ac42ce4267876a17cc1b78267048d09a6255844c810f074c043426782c61c9a125c48d08da092c102411182221a72131c94106de246205ac45d08c202d2126c2eb102a0a3c061830a845720ec1b78824843322dc1b788c881eb105c07a408785c6021a096c4ab07e103d60b183f2810f120c04340c583d6331465e842501ea0312088c1630d3d021e2338c2c80fb18cc10c4017810e005a00ac015004e0a543f5407b884632841a084cc80bf04b41168051092a0ed403d83fd00be0e3425d405f811608b42188437080a01f40d6895d06d2017c088412d876a1254028826300f60ff4133849500a20ed4131807b07fa09342dd8bd70b7a10c41ed81810456138c1ae812d0782116a133c051048a12541da8215170a187c27142638cae10ac2118661082a0f6a115c343067a121436585ff0d7d04461168c5b02210866458836b1165072623882e9059613646628cbd01ee1cc40f584c902b106d62b986f1103d04b638a87070e1208dc27d87fd0e2501466138050815f16dc1158bff17d2022c3408947015e06d40968266836b243c0f584cb197901460e4822b092a06d409f8d2104320a0c1e78050836b07244678508825b0a0c26884cf025a06d404c424d989a127424c847b0a0507265ff896f0456098c0e483eb049a04fc6318269086a0b3c206426397fe25bc0e483eb049a04fc095894683932ffc4b7849504c6142409f81c88a1308ac24a887689db13b44b9450390ce0c9c43044fd84520da227dc5ad0792176a274cba907be2d2a015c02b079202da1b4c2cb09761154229836306d207ac096863e88cb0ba4135c1eb197a1064135443d8756209a21dc18111f5016e232805b087a10ec27444f38f0e13cc38743eb812e06e41f542eb85d6260a27cc46d117913b6157896c836306c410743b9877220b2272c023189a16f4255858689c71c743d5895b0e69098e115821904c5137e0b1871889ab3024174882689730b8c0dd44b78846087a242c33d0909005e00b80c3022109261248c3504091216195892286bb1ce439b871f06ba1d1a22dc72306ce1c82226c4af0eb5110e306875e888310c41668cbe887f0fd465242478e2a0dbc38741f18756091a0ebc47b03ae07c2217caeb154603844ec442b9a7a1a346758d1c88530fd464344158b660fbe21183ef1941104e28c85d9180d0fde209840d085e33ba1f7cc7f09990fae31f840e87d3176426643d9926e0f5c5e741858302061213bc27712560db448643d7830203bc0c243c986e2106417a42a987d20f244c9402d99b60aa401683ee87630f641eb8b4680270ec400983ea87df0ec41f743f388ce140a1f7c8f508190fb662f893287d70b242094331866219cc2978373124d0fa647780e701c2294a071ca2701c628ca1e4c4e3135d054e210894d02a607b21dec5dd0c260f2201ac03507790f6e0f6890308090f4e207841100fe1cc21e7c23b01310f261e4833f064a1bda1e4c6fd065a24821decb8b13ea0abc5ca42dd93920b744e242938526030c6664207882a0a3410343bb869a333a1dcc479064e172202dc4990b7a16fc2cf805a86270c4c385836d12510e261738388876f0d342ae4321869a125410d883f06420364627850519190c8641f80d781ae313c0918320837711ac26f415b82b606ea18ac47f06290ea6039897e80b7119c221404180b601021d1c36b0b2106460e18190871311ac2424375895e2fd21a2c41509f1027e038809e8677245c1b7893c865f21741b7886486271c2c485430d86de1e7a178c83906de208a0fec61903f908d638186d3046a1b72101c4e504050a4623d847710d10a266248511109109d64498373111d072e0e584ba847323141b788b4840f1174197888c83fb1b4419d885a829f1b343d2407b892a01ea098c3fd00f502b65e985c70ac2239416f83e70f020464311406388f6074405e833b1a2d013e687810701b60f9a01bc097070d008e056895d02620c3401b80ad092a0fd4484814f092211bc0118901043a013c0318206826302b401b828d071103461d18c1504ea182a056c0ad00460c3401b8829047e124423780d10792014c14487db08c604c40bec241013104c611f849107ea134409882f1005205f4439413180460e0c04c40d1847e034412083b681a308fc0118829092213441fa81fd02620eda056c023061a00dc4148375092a0d1401b830d01a2008c41483f5122219241e78291047202b4189821d0c5d08e624a8023061a00dc41483f5075205f422f845d08de0ee2068c3f5004620a41e783a902fa117c11f8491047234c410788b901a202621dcc4910a6220ba1dbc023013108fe11f842b043d0e2e14683cc87130fd41e9435f8f420dbc3c3428b892a00c2027c3f5051611bc01183cd08ba115c027420b81a2082a197c0c10611) (ReplayFast.packedGroup 6 0x12a201ac023093100ae01a86b70092019401585ed0d5e0dac3568cd7039100d60328177006a019401586a908da0db43568be701921a7434f86b10d46074c25a81e10a8614f42d1853717ae30f456980810d4a0a04119838d0789019635a802b096a1a7c01a86b100d60ff41d680c912ba0126002802b8d3e00d4358802b0d4a012435a805f0046256c34e806504c61a8a032c3bd00931a7c01a86b119ae1a8c34e80c9082e0dd2015c69f006a1ac456986b500be008c015895b0d3900ae01a86b115a61ad4351805f00461a7c2f680490d6e00ac6264049815e019409f880c806b1aac35780a10d6e061401a806b06f2062c2458167080601240de8078831700d40b38cd8814300d40b380a0830b01ac35783250d5500d61de8035076e057435a80350d3e062c2de853f0309062e24d849d08f6008c350418583ca02e41468540806b00d435b86b50dd61aa4357806b196a171418f86aa806b240410e85ed069201ac0378829054e00d416684410c2d05de34f81310d6601ac66b812d0d3a032435186b1082e1bec37041478aae051a0b3c12d068d053e1a0814e82a711e41e04147882e0d7206ac273006102ce05980d4827b0ebc0bb412188e2135203cc025074d01ae39287710e961a9c03c876f000a01aa03cc14700f22b4c3ae40798e4a1a9c3ba874b0ee2051c0908139090e06c439d877d091a059c4ae870d00f21dcc14982a5040d01e6194846b06d60dcc09e858d00f214fc0cb8c48828f051c392877b02a6062c0ce8433051a1de423b84990b7a16ec29f82e1030a1d2a0cec775033a0c9c3b8419d82a606743ae418b8ef6054c3ae87750ede0ccc24e85bd0b8e14fc2a88561031606763bb895b0e1a098c3a5418b8ef61d7430d803110de20a438687790e9611dc624819d05f6108c117821f0e75054e1fa80230e76017c0a941478ef6051c011805082a7054c3bb8429087e0a340ae891109fd051e0a3877d1202059a0a3c4bd028e00c43bb41478ef61c944ad870d04521dd430d8c2506d21dbc3b98333028d061662481bb02ba330a0bec023189900ae361834f0b7a057405c802a829f2c3458282af139104c6210818a825b100c1a2410f9a5a0ba466680ff198903560fa80d4821b1f143f882330f9903de38f870702c61d02064c1110d61031618e8469025902fe11984fa81530ba407b846509b21cc2051c23f02fa087a01cc03918b1028620181e881171a5c65a815d0b7a00ae2a8822d011600ac0d5408784660322007c0bf001e2472029c073022a028200ec0a9003a31d2002c005031a014c32b82b080a70ac4029810d029e0b2c11b838508320bd420883710302166462b822080a70f2c02982b1010e14a40514087810e028e062814f01460434141823304e20f24064408787ea100420181a9026200140c680c5010d014e02983f500462024051405380a6043c29580a2821f043c0c284b5035204c466f85a50a8e312408641858e5a0dbc393410f821e0bc421681b4821f001425a813102c606b413b87ad08da043c62482bd0a860a0429b8081897634b40408103030a020a0d6c42d0561014e002818d035a072c1af86eb00a604340d488c2839711dc24c85bd0aa214fc00282b1035a256c06282830b5e0434624819d045e142c10f8383101906b6002818d0cae06d20d4c005031a099c2f9836f0f0904c61868784818b0ac45f28bff06460312087c88906de226a086c2570ea500161588005048e01f603e82a109f901f60578bf70b6e04fc229880d03d500ae0878181044d00161d580050262091a002c0050756091c10c808b005608b408681ad096a0eb403e86f0821b08b40d684b5075a098203ec49d17ba06a2002c3ab0f460eac1238219011612d4086807d059634b44a68281000a231a0d6c15d039606b2086c7530756091c0c3810c835312d417183c6821b00ac086863704c620f2086c22d189a095411985bd0b8e04dc2a88561021a06a4129421990de00ac11c82190456226418788368353070c077851303510c3e437820104c7074c24e8acd061e0d842e3422b86de061c1e74219922a0dbc49d402b805604c610c822d045604c41ad818704c504c6445836f113900ae011802b10de04c411c402b804600ac437805f062500ae011886f030e017c197833b072a00ac44c85df0aa20f62138c02304e10bbe2508b7681ef03dc1778cc4879f21bc11682390676221c1ad882087971cf41b7873e875711b41d584ba84cb08cc13243ab845a091a1c2c481046e130c2ef855104420f5c2d8436182ba158428d426586c202e4625853d0a7e30f42ad826518310d86045822d0d02043c09b852486b708cc045835b0ab614fc2a88c4b06c21a3a1adc04d18b204dc0e1810d035a03bc40341e388d2078a16cc46b19fd028605084dc85930de42788564840717bc2bc852c83e30d441c2419d833a139a0d8c89709ed066e01185fe83170eac4a68c7b05b10626109848d0439027622b845f03621742049c5f30272073a00bc05f075625bc210894d03da07ac16480170126062c23884d90879005e1d58189045a005c04e418b88b207c20b7c02300bd05a64f989f706a626ca0a6c35b0406249201bc16b02de066c0a680310796342c21181691952062c01b84d2833705ac201816f829a062c0cd816e86830d0415682b913850f06193849682d3)) (q (ReplayFast.packedGroup 6 0x12f4018805b0b7a14fc05188bf112620c462481d300b102a600a8be6811b08cc47d82250896076c0ec80f30a42147c2c780a9011a107402e83e48157057406a40a3802a2f8a04dc1570061025620b859a80cf0a1403540598b8e15842de8551009a31642fc88fa801310fc2ae812f0011010e3db805b106100560378963002a019c4a840158086005403382a312d90056021806b0572019c4be8431012a019c238846f002a114422a8c7b013603b2021c04300d6019c055404388da11c402c847108de005403582b50086025422a897d059a03b42188451013704fc0518182812b11bc228846d08e21154057806b019e019c04d80ab059a0b441b181a512e625e44ab82db056a09bc27c8431099a0534198805b012a13d42b182c6815713b415b82b312d5026e03380cf00d602bc237845108e21154151809b08622fcc266827b06c6258c4b6814d050a0b5a04dc0ab0135033e236847100ce06944bd40af88da11c44b1834912a102ae15d82b712e1026e4b682b912f901661a58972808b05b402c805f02ae33f400e8423025a0fd465083ef037207b414884990b8a165c2de853f099a01141b8800504022f9c1cb815280b3061c00e8ca10482108c2668657070d0076248848f08e60564099816d00be01643c1875f093616f42dd85c50a7e162c2a485830b2e026c0ab885d122623fc6878511007e059c4828373062e24fc1ab80af05ce033c00e83dd03dd026e09980590922017c0ab882080b31244099805f02da0564002848f08e6115c0b884ad05ca055c24d85bd0b8e15e42c5856105ee108c20682c306b20d5408e8371185608bc02c872d1272219434a891f118a160427f826d06f6094c0528197013501665e6882b10be22ec02c811b03a202ac67d417182ae12440b6816700d6123c22b8507125224c448d88bf10c60a7c46a80cf03020d9c13a416f814a03c20b3c45708b207ac2648cbc826704cc24487328267055c09984890f5104ce0b381d10912123c3d683a108a21e4c3c48759026614f40f08be70bcd059e24484910e89056624481a4806b1f7c01a8981147d055e437803682a717cc03c413f847a133a024c40302ce2b4c0244133890612e2096c439099e202c266407980f21cb2051c431014504861d884e8822f073421c40ad825a0a34056862908ba0ba41c5843107d2133a056c45909120a343144037806e0f442208ca4806f00dc4c24071804601c200fc01f0159043e00f84dc8083007c02040f1803e136a046c01f0119034600f85008153007c0ba409b803e14e2042c949088d020e3e486850fc901de2fa883280eb335c5698075022e01da03ac54d0802207403a81f7100501de3cc8cd70e26105c03580770e56337c2d2854718921d4203ec6411a6501de1fc879880eb12242138401126901ce5698cec80a30bbc5bc40399416128450740358fbe06440c98b1c803f007c03e85bd007200d423c8620807300e4307807d0b7a007c028807500e611ec2a7849903860fd469e863c80e701f42de801f00e601dc24c40738c9e01d4039815702ba10fc041403980fa16f400f860f189a0fd4039807500a2007c23a81a1083201f42ad803880fb01f42a880850c1d020e00f805f0cd901f62a8805100e601d43288ccb126e0894333864f045e12da03bc4790cd5014630a801f00a201dc00f817d0c7a007c01180770c2a25a43098d050c6901de30a85bd00ee007c02885510d06008c5f1845508a601f4042826b0ced01f600f826b0ccd01de2de8c270b161544039807700fa026c04280828137162c2a8866f010a01f2041c5670ce101f603980770cb6159c32f40718c261272010c4eb18b1007e31c807d0c2a18ac00f80210bbe183c27b8620804301cc03a85511996183a00fc63d003e008403885190816020a038c02119ae007c0388083859e05ea038c48908da102c603813301a22512010c01f0912335c23680210816146460380551289008600f8083042e1224236807100ea071c28c81c10256090c0108a3903e6101c231401f99ae11b400f88cd0136335c039807700ea2b6c0dc84230285026e2448ca0810711b4466401f891211b403b807100ea28ec1d4801f038e301c02a840902b1007e244807100ee01d451d83a908da25140dc812b00aa108c00f407d95a61804315807d15a61a4c3328083184e1a1a041c0bd066a026a03ecad312021a6c332807100ea19d404285550a6e020c03e864a80670c9c69785bb0b0600cc18a815311a20a5c078405b82e202a40c2841700be008c4ad872d00b60a0409f836b021e20d202dc05f0046256c334818d08e2105c2fb805b10860dac41a82e909b21564126831b093a16f42cf83bf073e004c09040a98152309c0b840a982e205bc02f8023033605cc396865506d602a4400417389ca017a0b7c16f08ea12642dd8bd7082e12ac43885ff02e21cb41b581730ca602a43fc417387220e3c34c4171830a001420b81710c6e17840c28171000a105c396882d098205ca0b8c005082e12540c48171033106262558005082e066c28681fd0331061602f8177892208fc67e807a82db1a0c028413f84ba04fc41a84ad077104fe1748cdd063612742e285970cf103d62c4816c815f12b41c4404b865a01aa023c04b008e0c2a050c2cd1991020605e81e280f331243a94065874203d2024c4a30312) (ReplayFast.packedGroup 6 0x272070cae513a2038454f40f580ce0022063c2cd01d901ae063806a81bb03d4164406b80d60a340ad406b80d603740188791001a1ebc3d0802b0a961d5a06ec049001a1e7c3c787ab0056152c3aa406b82da0fd4140800d009205642468211094600c418d878f0f561d9c01582950f3e1cbc07c83790736164c2ca853f0ad616140358319184203720b6c16d02b301240ac416d87ea08443c8800d0ed21ebc3d0802b027206c43ab4167827206c4450416180460c1a0acc74300621d0207dc0fb0079047608e80d106e6034a035c2bf00d5055e14c806a82ab0a5c0354151853601aa0a7c2af00d50536159806a80d301a40354149856a01aa0a3c2b700d504fe156806a82770ae40354133867201aa083c2ab00d503e614f806a81eb0c9403540c586a203e2001c365000502b6165800280a7039c029401f8092007a029c05700a5020e1b780c480b7026c00484170152016a03ec3df162901963c887110f1e0194394400d82ee0032030cafd09422c2201bc14f00d5003601b800d0cfa10c42094037801a122425280358146084a00ec08301e9003601a800d037e05fc03084cf003a02b4330400d815200d40978037084605ac096800d08ae103466d815b080a2ccc58b83df1671003601b8035080a003201ac0a90a9a00d402cc1b3026601da01ac4270872100403e8035020e026201ac4270872100411f854d0476085403e857507fe04ec054816b006a016209dc2cf129904ce12d81cc801300243d4407b801201ea086c009021904be00487ac825b00244a5412980120eca08ec0090bc5046e0048890823300243d1410f80121ec2083c0090c7503de00487dc81e700243f740db80121f3206bc0090fe1035600488a481a7002449340d18012250205cc009123102ae00487c481170024445407980121d62038c0090fc5018e004879280b700243dc405980121c6a022c0090e65010e004876a806700243c4403187f201aa011c2e9000500362118cfd02590026004805b00b200c43aa800d008a00143c287ab0666067c05c808b0e2e0b5400bc0a30ecd0036018805b00461eac31880170019008e004806b00c6008c02c805b00621d5402185bd0a7e312c05c84950f1e0eec019800280c7016c0188755008616ec5eb80090e8213143c7404380121254038868b00c500c6021803080b3125402c801f00b61cba02cc05b0e5e00c6022828a801300c403885bd0a7e016c396879f01561d943a9807903a60574004804500b21e92055c16d00b61e7c018872d00e216f429f83a50ea602ac62440bf999a000a000c7eb0001016e05480a300b5017e1b18002807b00f4001405b80b602fc02f8cfd0c99017e02f80bf002e016c38e40bf80b61c2402d805f0046034439687b30c4a088c05f800281a30ed402f807101a214fc0e98c4900b2073a068c5bd00e2017a00ac45d00290086010856e819f2e345c4835315bd02760b18146802b005404e40b5802a02d205bc01502a902be00a8986814f00541044091802a07fa046c0150b55021e00a820c810700540a8407b908a074c4524077802a12ea031c79300be1e3a027c5cf01a60bb41844031801a125402780450061013e0068043892a007e0568030801f31640c788fa801b017c051800d1176028c006884d00d6231419e86dd092a0c82006c01500d6003c5f3885f0fea0cac00685bd0a7e03dc144400f8146003c00f804309de107c4ae82ea8087007c007895d0f85007e015847b01461254277849b0b8e15842de855104360d3400f883f105613fc17d888e803f01b406b400f808a028c0358337001e2104051806b066e003c34f80a300d60cdc00787f5014601ac19b800f003e0f9c09c872c803f028c0358337100a003e022800f0b7615242de853f008611d403b818d003e018c42e804f0ebd007e00785bb17ae1b4c2fd86dd003e02da03bc045008611d4255800f0b7a14fc2e385610b762f5c03b86d30bf608d437686c10dba02dc2888253098e09b408c8197038a0b7c28b810e80ef11d4022800f0b8e15842dd85490b7a14fc031875f10ba041c69480db1a1d018e022800f0b7a14fc09d83931091010e022886b0e06018c48b400f996a1812005c02b06860242001c00b0ec62b4c001400b8e56010c015800b0f2a04e4007816305821d42021c04319ae000a03ac33f00d5010e007824f0fca020c3f081b10f81003e001879d00ea002e00180490f2d000e3cd800300161e7402280ad001e218c248823f0d2201ea007c00b0f361e74022895d015a010c007800b00d61e6c1fd80030f3a01144ae895b0c8e1ef400bc23f092201ea007c00b0f3a1e6c022895d00d6003c1fe80170fd2256c419400f8006002c3ce879b008a257405680a3106222fc43187e7126201c42a685bd0b8e08bc29f85510ac2094c0d7889280071e6c005879d008a02b467e800f00ee000c4c6893080ef003c005879d0f3601144ae806b07fa005c03b89611065003e3cd81e700d60fec02f800380161e743cd8045014611ec4ae82f3015a20c445f87e71126074c4b0823103ae000c0b0812910ea036c053800e801712f400580310f2d002e3cd805f0f3601c42e385610b762f5c2e185a70b7a154401181e708ea028c05480af0f9219143e0825518b2021c34c8119014a0b7c04680d10a661384005814901e60942057c79b00e2))) (q (q (ReplayFast.packedGroup 6 0x2c05c8011019631bc00c8101054e03f40378437014a00240478123049a257403b808703ba007c0b58105041e01d406f8cf5073a03ba008c04900520c6c0808c6f021a04dc14a8011074610644ae80388023018401e400783e204544ff8bab029a2e9a001c003002a00bc0148062800700ac1ea80a9000600b4004816b009601cc00380e901d6053452d808115cd001e00a80a900060024025807307aa00b40b5806f005200940198035139e039425f80d713ad000e054801500520f54001800900de03240b589d5000e00b4597400780520f5420c83df01f2053c58a8b2b19ea00441688b1f032a1aea001c003015200240b5801500520f54384802d0e421d540b18b2f01f21d3a001c0a9001205ac00a802908360f5425e802d000608cc06d8053165d000e1ea802d00de00a41fa8007000627f41ef803313c1001e1ea802d001205ac037802907ea015c034805b0066007402c800700fa2cba003c419008a06e406880070286044c04282cf013e038a022c05f07be01140a28b6680bf2cf40a28b3a80b700a41ea8ba5165210dc1ef8b6f1692051467a8b64804b272c1ef89d2802b002c1ea8419087200940198cf5006a00542074025804a10641ea861d0872002c05c80cb16a612fc090805912ba0d1a029c0f9010501460f3800a800f06e40784003800e000a022c0510005010e059800280770244001403583f6000a019c1f7000500be05d8002805331dc001401d83f2000a00dc1f30005006607d8160801700d4001c00d0086002c05c805b068e006400182ff0036023c04b80b7050e0a3c01787db0415006e01d800300b601bc1da802b00360294382805b014a006c05880cc8007002c037805b054e000c1a380e1006e00a401d83b50172007401580450152024a001c00b00060a7460d80f2800700a402d8347006602fc03d8002806700a400c800b00b60a9c0378347007602e40f38033016e045c01b850f022a043c0104033801602e405381df076a016c04b810d018a00dc6128033003a0b3c0228053034e257c1024053876a024c08840298032002c22e814b0169006600580f5086202e400c802903ba225467a83d280770024024805b068e002c05c803b03e20a7401180b71836092201dc03b00a61e3c1bc879e80a70a9c5cb80f90f1d00ee3c88939013a250c0b387008017002c03680e101b206dc33d800d189e09e400180f700922e0c4f68add14ca2be41bb837f00a5002e02180a9001a02ac004816b00de002c21b80f7054e27b45c2814916fd002e05580f716d22c8401d8a43010e002a02dc06f0026033c02d82a7020e026c22b80a080b7004c04d845901aa01bc02482a700b60b340768b9f0116017a083c10713e2051c5c34107820e05344f7411781e2081200fc00902d6003401080c9003d04561b9837d0f49043e3c681390105028e04980c88017028c00540938146024a01cc0a3022d001e01c800680a30144003410d8146323a080c131000d03f60518c0c81ef028c1a140f599c6001a079c24b000d03c60518124804b009400340ef814631ca070c0a30a09036e05181ce81af028c09340d597d6001a069c0a30d1903460518cb2819f12a400340cb8946001a05dc49f000d02e62468006815b028c3af40ab81460912052c0a30281027605188ca8137129c003409581461d22045c37d06ee1e32041c0a30ec10206082807680f7040403b407981461c8a039c7290f1e058c3884071801a0122030c0fd00ed00de003831b006e0fd4250806105ba053c57d4049800e012439a87ab005601c43c5800700ce02a438e809d02621eba038c0070f4a335c3ad82690e3a074c04a836b00810196003801f164e128459b406380e6001a02ec00700921e12026c0650f1e00c43c84045964a2c8c0a789cc80872074003403f885e038409d813f13a500ce01980ce8043008446086fe80430df4010403382d2053c0ac402186ee1bca00fcb31166a053403789d68027300c00340098092001e003801f001a001c020802100262fcc004800d069a0ef408e4009801200861168c25000d002603c800d021e0114004802102c6312429e8bd7000e00fc0198042807f08cc12c80ef00c611fc608837106fa00f2010c033008a00340048007021a036c055807101ae00ac010847f00ba05440aa803f18220dc41be8381007a03bc12c80cb0aa6057c0b280a501e100864b2802106e20df4077803c807f177c2f2853f0aa215846248c4b0d1e01340af803f017604540b7405b93ea2e2c0a78b948083008c05680ed015a008c02f4033984e001e0518006801f07540204007808a010c040807b0066097c02d8005095e173461e82d90ab6074c0068375000e02e400780f6800f001402d837504be12bc2e9857f0b9a30f416c855b03a6003404185ef063a001c00780d08107034c00780708103003402d808b0ea6020c06a407b80b600cc002807b010200aa03dc0430136022a019c07b0065026e0068265017101ee022807b10de03d203dc05b02320034094836f0502026c2b4837500f6020e041811a813705741e8812c80b702a40ad800d0136002420b84b5096203dc06b800701e6019c0b6894d025e0e8423e805b089e01c20b6c2c3058a02b20adc09b0012105c05480aa80b7074c02d411d823a07c45dc40f1817603c20accb9715c20d4c5c9409d817a) (ReplayFast.packedGroup 4 0x5244eb40138012054a003c029000e00541838081073200a400a83050546004c0204015801602e4230808d005201044ae801383e200240b580410002007c00885f30096045459a400780520fd4020800b00de000405c80b1002a118402a857b011a025c09587530f4a0044003811f04660454004801312ba33c406d8064802b00a403d830680231e34000c01500520044005806f00020b3463d803700320b3c08583010182030c63d82cd00fe02e41a2839902d6028c057804300350066166801900f60c2200cc0b100de31ec1668037005200645f4816b0146006e01f802a80030054037802900220004058801b003a01ac154802a803b01dc08182d280370c0c00e4001802a01dc011800b0022010400a8077045a0084004802901a610e420c808900360dac256810b05a2000409e804901ba0132010c0110082005403781f100ee08b400d8029004a042c1688037009e0c2422e83cd02d6028c01f8021166e275c09d8b2c804b005403b802386060424169401b8016005402081f10052004405c82a705462fcc013827f04fa0074046803b02f2006c09a8098803b03fc169401980520d1200ac011008e005400c802302c20c14063807b007900660f8802b00920dac1bb839714262c3c2c980e7027214fc04a8c4b00f1005603a802a8023)) (q (ReplayFast.packedGroup 3 0x4cc05e80a90016074c62582fd0a86151425a85a30afe0be422484df0789002e0018756800b000c3d3400180021e1a001c071000a001c23e80030016002401580bd001a130c2ef853f18961d52006c009002e08cc3aa400b80020174002c0010016000c23e8005015a001c3a682650dde0c42005c005000200343c5400580020014003802b001a012402880bd000611f41d0803100ce04cc303857d0b46169c1e183e107c605940ab800f05f9001e39480010e4e1cb40d18005001a0124004872f00ce080a000c00d0016000400380a9002614f42c180b901960c6c02081f10f4a01bc0088115062a00240b585f3166e) (ReplayFast.packedGroup 0 0x12040400180010056001403380070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16583 : (runProg 6 (evenMask 217) (s16583,get4 s16583 0) p16583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16583 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5344 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1378,Z6856,Z1378,Z1378⟩,(R u120 Z2697 120),(R Z4043 u76 76)⟩,⟨⟨Z247,(R (R Z5526 u93 93) u100 100),Z247,Z247⟩,⟨Z1712,Z7156,Z1712,Z1712⟩,(R u57 Z3031 57),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u78 Z684 78),(R Z5759 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z2166,(R Z7450 u28 28),Z2166,Z2166⟩,Z3384,(R Z4889 u76 76)⟩,⟨⟨Z1023,(R Z6721 u28 28),Z1023,Z1023⟩,⟨Z2420,(R Z7737 u28 28),Z2420,Z2420⟩,Z3715,(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5376 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1469 u30 30),Z6902,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u120 (R u117 Z2852 117) 120),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z339 7),(R Z5572 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1791,Z7211,Z1791,Z1791⟩,Z3117,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z733 71),(R (R Z5800 u107 107) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2245,(R Z7522 u28 28),Z2245,Z2245⟩,Z3447,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩,⟨⟨Z1110,(R Z6754 u28 28),Z1110,Z1110⟩,⟨(R u57 Z2509 57),(R Z7764 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778,(R (R (R Z5173 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5407 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1598,Z6988,Z1598,Z1598⟩,(R u57 Z2941 57),(R Z4208 u100 100)⟩,⟨⟨(R u78 Z473 78),Z5630,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1844 u40 40),Z7261,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R Z3232 u64 64),(R Z4778 u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5852 u112 112),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z2261,(R Z7590 u28 28),Z2261,Z2261⟩,Z3566,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),Z6785,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2582,Z7831,Z2582,Z2582⟩,Z3861,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5480 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1644,Z7110,Z1644,Z1644⟩,(R u121 Z2963 121),(R Z4292 u90 90)⟩,⟨⟨Z551,(R (R Z5674 u100 100) u107 107),Z551,Z551⟩,⟨Z2083,(R Z7355 u28 28),Z2083,Z2083⟩,Z3324,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨Z881,Z6386,Z881,Z881⟩,⟨Z2339,(R Z7633 u28 28),Z2339,Z2339⟩,Z3619,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z6814,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2634,Z3883,(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5351 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1390,Z6863,Z1390,Z1390⟩,(R u117 Z2758 117),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5546 u93 93),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u102 Z1744 102),Z7170,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z3045 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u78 Z695 78),Z5767,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z2187 u110 110),Z7470,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩,⟨⟨(R u117 Z1056 117),(R Z6738 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7742 u28 28),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3733,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u126 Z1541 126),Z6915,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 Z2858 120),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R Z5591 u100 100) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7225,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R Z3123 u128 128),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5817 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2249,Z7535,Z2249,Z2249⟩,Z3498,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩,⟨⟨(R Z1126 u118 118),Z6758,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2542 121),Z7780,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3821,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5425 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1603 u93 93),Z7032,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u57 Z2945 57),Z4246⟩,⟨⟨Z514,(R Z5636 u112 112),Z514,Z514⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7271,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z3254,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u1 Z828 1),(R Z5990 u28 28),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7601,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3572,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩,⟨⟨(R u120 Z1217 120),Z6791,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2596,Z7851,Z2596,Z2596⟩,Z3866,Z5239⟩⟩,⟨⟨⟨Z159,Z5494,Z159,Z159⟩,⟨(R Z1658 u128 128),(R Z7130 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4312 u90 90)⟩,⟨⟨Z561,(R (R Z5680 u100 100) u112 112),Z561,Z561⟩,⟨(R u121 Z2115 121),Z7407,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3339,(R (R Z4848 u76 76) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6562 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7688 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z1355,Z6831,Z1355,Z1355⟩,Z2660,(R Z3939 u107 107),Z5287⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1427,Z6870,Z1427,Z1427⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z325 71),(R (R Z5557 u93 93) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u102 Z1757 102),(R Z7192 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z3057 121),Z4628⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5773 u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z2198,Z7484,Z2198,Z2198⟩,Z3424,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨Z1079,Z6745,Z1079,Z1079⟩,⟨Z2458,(R Z7747 u28 28),Z2458,Z2458⟩,Z3758,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5391 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1554,Z6939,Z1554,Z1554⟩,(R u120 (R u104 Z2910 104) 120),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),Z5609,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1826,Z7241,Z1826,Z1826⟩,(R u62 Z3181 62),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z749 71),Z5823,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2253,Z7549,Z2253,Z2253⟩,Z3505,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1161 71),Z6763,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7801,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3830,(R (R Z5192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5445 u100 100) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1614,Z7046,Z1614,Z1614⟩,(R u121 Z2949 121),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z531,Z5652,Z531,Z531⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7279,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u65 Z847 65),Z6014,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2295,Z7614,Z2295,Z2295⟩,Z3591,(R (R (R Z5107 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1239 57),Z6798,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2611 u118 118),Z3875,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5513 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1674 1),(R Z7136 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4391 u93 93)⟩,⟨⟨(R Z620 u14 14),(R (R Z5687 u100 100) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z2131 u107 107),Z7427,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353,(R Z4867 u76 76)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6622,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2401,Z7705,Z2401,Z2401⟩,Z3661,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107)⟩,⟨⟨(R Z1364 u28 28),(R Z6841 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2664,(R (R Z4004 u76 76) u100 100),Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5362 u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6881,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2825,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5566 u93 93) u112 112),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1768,Z7200,Z1768,Z1768⟩,(R (R Z3093 u28 28) u64 64),Z4686⟩,⟨⟨(R u7 Z714 7),Z5788,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2214,(R Z7502 u28 28),Z2214,Z2214⟩,Z3441,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),Z6750,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2477 u64 64),(R Z7752 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3763,(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5398 u90 90) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1586,(R Z6972 u28 28),Z1586,Z1586⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z440,Z5616,Z440,Z440⟩,⟨Z1834,(R Z7249 u28 28),Z1834,Z1834⟩,(R u126 Z3206 126),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z777,(R Z5838 u112 112),Z777,Z777⟩,⟨Z2257,Z7566,Z2257,Z2257⟩,Z3545,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6777,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2572,Z7827,Z2572,Z2572⟩,Z3854,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5453 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1633,Z7080,Z1633,Z1633⟩,(R u121 Z2956 121),(R Z4274 u90 90)⟩,⟨⟨(R Z545 u107 107),(R Z5667 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u7 Z1993 7),Z7290,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,(R (R (R Z4819 u76 76) u93 93) u112 112)⟩,⟨⟨(R u65 Z854 65),Z6138,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2320,Z7628,Z2320,Z2320⟩,Z3614,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1253 57),Z6804,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2620,Z3879,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5522 u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1695 65),Z7151,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3021 57),(R Z4422 u100 100)⟩,⟨⟨(R Z651 u93 93),(R Z5707 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2160,(R Z7444 u28 28),Z2160,Z2160⟩,Z3375,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z961,Z6658,Z961,Z961⟩,⟨Z2407,Z7716,Z2407,Z2407⟩,Z3708,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨Z1373,(R Z6846 u28 28),Z1373,Z1373⟩,Z2669,(R (R Z4024 u76 76) u112 112),(R (R Z5332 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5345 u90 90) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1384,Z6859,Z1384,Z1384⟩,(R u120 Z2703 120),(R Z4046 u76 76)⟩,⟨⟨(R Z268 u14 14),(R (R Z5530 u93 93) u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1714,Z7157,Z1714,Z1714⟩,(R u57 Z3032 57),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u78 Z686 78),(R Z5761 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z2177,Z7461,Z2177,Z2177⟩,Z3385,(R Z4893 u76 76)⟩,⟨⟨(R Z1044 u23 23),Z6724,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2443,(R Z7738 u28 28),Z2443,Z2443⟩,Z3716,(R (R (R Z5150 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5377 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1470 u30 30),Z6903,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u120 (R u117 Z2853 117) 120),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z340 7),(R Z5579 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7213,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R Z3118 u128 128),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R Z5801 u107 107) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2246,(R Z7523 u28 28),Z2246,Z2246⟩,Z3469,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨Z1113,Z6755,Z1113,Z1113⟩,⟨(R u121 Z2535 121),(R Z7765 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780,(R (R (R Z5176 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5411 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1600 u93 93),(R Z6992 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2942 57),(R Z4218 u107 107)⟩,⟨⟨(R u78 Z484 78),Z5631,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1871,Z7265,Z1871,Z1871⟩,(R Z3233 u64 64),(R Z4782 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5856,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2262,(R Z7593 u28 28),Z2262,Z2262⟩,Z3568,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1182,Z6786,Z1182,Z1182⟩,⟨Z2584,Z7832,Z2584,Z2584⟩,Z3862,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5482,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1654 u128 128),Z7120,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R u121 Z2964 121) u125 125),(R Z4306 u90 90)⟩,⟨⟨Z553,(R (R Z5675 u100 100) u107 107),Z553,Z553⟩,⟨(R u57 Z2086 57),(R Z7358 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3325,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z882,(R Z6538 u28 28),Z882,Z882⟩,⟨(R (R Z2342 u110 110) u125 125),Z7639,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3620,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z6822,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2635,Z3885,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5353 u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1391,Z6865,Z1391,Z1391⟩,(R u117 Z2761 117),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5549 u93 93),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1746,Z7184,Z1746,Z1746⟩,(R u121 Z3046 121),(R Z4600 u107 107)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5768 u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z2188 u110 110),Z7471,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3413,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z1070 u93 93),Z6739,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z7744 u28 28),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3735,(R (R Z5156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5384 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6916,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u120 Z2860 120),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5592 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1820,Z7230,Z1820,Z1820⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z5818 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2250,Z7542,Z2250,Z2250⟩,Z3500,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1127 u118 118),Z6760,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7791,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3823,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5431 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1604,Z7040,Z1604,Z1604⟩,(R u57 Z2946 57),Z4247⟩,⟨⟨Z515,Z5638,Z515,Z515⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7274,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z3257,(R (R (R Z4792 u76 76) u90 90) u112 112)⟩,⟨⟨(R u65 Z840 65),Z5998,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7603,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3575,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100)⟩,⟨⟨(R u120 Z1223 120),Z6793,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2602,Z7852,Z2602,Z2602⟩,Z3868,Z5241⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5498,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z1663 1),(R Z7131 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4335 u107 107)⟩,⟨⟨Z564,(R Z5681 u100 100),Z564,Z564⟩,⟨(R u121 Z2117 121),Z7409,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6602,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z7690 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3654,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1358,Z6835,Z1358,Z1358⟩,Z2661,(R (R (R Z3978 u20 20) u76 76) u84 84),Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5357 u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6878,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z5560 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1758,Z7194,Z1758,Z1758⟩,(R u121 Z3059 121),Z4643⟩,⟨⟨Z705,Z5774,Z705,Z705⟩,⟨Z2207,Z7486,Z2207,Z2207⟩,Z3425,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z1082,Z6746,Z1082,Z1082⟩,⟨Z2461,(R Z7748 u28 28),Z2461,Z2461⟩,Z3759,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5392 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1557,Z6942,Z1557,Z1557⟩,(R u120 Z2911 120),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5610 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1827,Z7244,Z1827,Z1827⟩,(R u62 Z3182 62),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z751 71),Z5827,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2254,Z7550,Z2254,Z2254⟩,Z3519,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z6769 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7813,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3833,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5447 u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7051,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2951 121),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5664 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7287,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R Z3261 u125 125) u128 128),(R Z4807 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2310,Z7615,Z2310,Z2310⟩,Z3593,(R (R (R (R Z5108 u20 20) u84 84) u93 93) u112 112)⟩,⟨⟨(R u57 Z1242 57),Z6799,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2612 u118 118),Z3876,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5514 u93 93) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1675 1),Z7141,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3018,(R Z4400 u93 93)⟩,⟨⟨(R Z621 u14 14),(R (R Z5691 u100 100) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z2136,Z7430,Z2136,Z2136⟩,Z3357,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6638,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2402,Z7708,Z2402,Z2402⟩,Z3663,(R (R (R Z5130 u20 20) u84 84) u100 100)⟩,⟨⟨Z1368,(R Z6842 u28 28),Z1368,Z1368⟩,Z2665,(R (R Z4014 u76 76) u107 107),(R (R Z5315 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5373 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6893,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2842,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z335 7),(R (R Z5567 u93 93) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1770,Z7202,Z1770,Z1770⟩,(R (R Z3094 u28 28) u64 64),Z4687⟩,⟨⟨(R u7 Z716 7),(R Z5790 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2242,Z7508,Z2242,Z2242⟩,Z3443,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z1103,Z6751,Z1103,Z1103⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7753 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3764,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5401 u90 90) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1588,Z6976,Z1588,Z1588⟩,(R u57 Z2938 57),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z443,(R Z5619 u107 107),Z443,Z443⟩,⟨Z1838,(R Z7250 u28 28),Z1838,Z1838⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R Z779 u14 14),(R Z5841 u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z2258,Z7574,Z2258,Z2258⟩,Z3546,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨(R u71 Z1171 71),Z6779,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2573,Z7828,Z2573,Z2573⟩,Z3858,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5466 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1634,Z7088,Z1634,Z1634⟩,(R u121 Z2957 121),(R Z4275 u90 90)⟩,⟨⟨Z547,(R Z5670 u100 100),Z547,Z547⟩,⟨(R u7 Z1995 7),Z7337,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3320,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z6194 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2332,Z7629,Z2332,Z2332⟩,Z3615,(R (R (R Z5114 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1254 57),(R Z6808 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2623,Z3880,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1698 65),Z7152,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3022 57),(R Z4434 u107 107)⟩,⟨⟨(R u78 Z679 78),(R Z5753 u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z2161,(R Z7445 u28 28),Z2161,Z2161⟩,Z3376,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R Z964 u84 84),Z6690,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2412,Z7719,Z2412,Z2412⟩,Z3710,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩,⟨⟨Z1375,(R Z6847 u28 28),Z1375,Z1375⟩,Z2674,(R Z4025 u76 76),(R (R Z5334 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5346 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1388,Z6860,Z1388,Z1388⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5531 u93 93) u100 100),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1726,Z7161,Z1726,Z1726⟩,(R u57 Z3033 57),(R Z4506 u100 100)⟩,⟨⟨(R u78 Z690 78),Z5762,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z2183 u110 110),Z7466,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386,(R Z4903 u76 76)⟩,⟨⟨(R (R Z1046 u23 23) u53 53),Z6727,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7739 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3719,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5380 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1471 u30 30),Z6904,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z5586 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7219,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z3119 u128 128),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5806 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2247,(R Z7524 u28 28),Z2247,Z2247⟩,Z3471,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩,⟨⟨Z1116,Z6756,Z1116,Z1116⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7778,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3783,(R (R (R Z5177 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5417 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1601 u93 93),(R Z6994 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u57 Z2943 57),Z4221⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5632 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1893 u38 38),Z7268,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3234 u64 64),(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨(R u1 Z817 1),Z5958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7594 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3569,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1196,Z6789,Z1196,Z1196⟩,⟨Z2585,Z7838,Z2585,Z2585⟩,Z3863,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5488 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1655 u128 128),(R Z7128 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4307 u90 90)⟩,⟨⟨Z555,(R (R Z5678 u100 100) u107 107),Z555,Z555⟩,⟨(R u57 Z2089 57),Z7403,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z884,(R Z6542 u28 28),Z884,Z884⟩,⟨(R (R Z2344 u110 110) u125 125),Z7656,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3645,(R (R (R Z5120 u20 20) u84 84) u112 112)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z6825,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2637,Z3886,(R Z5285 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1392,Z6866,Z1392,Z1392⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5550 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u102 Z1755 102),Z7188,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z3048 121),(R Z4602 u107 107)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5769 u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z2194,Z7472,Z2194,Z2194⟩,Z3415,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨Z1076,Z6741,Z1076,Z1076⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z7745 u28 28),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3737,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5389 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6920,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u117 Z2862 117),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R u65 Z415 65),(R Z5596 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1821,Z7234,Z1821,Z1821⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5821 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2251,Z7543,Z2251,Z2251⟩,Z3501,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112)⟩,⟨⟨(R Z1128 u118 118),Z6761,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2547 121),Z7792,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1605 u93 93),(R Z7043 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u57 Z2947 57),Z4252⟩,⟨⟨Z518,Z5645,Z518,Z518⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7275,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6002,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z7608,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3579,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z6796 u28 28),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R Z2607 u118 118),Z3873,Z5245⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5509 u93 93) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u1 Z1666 1),(R Z7133 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2992 121) 126),Z4347⟩,⟨⟨(R Z572 u28 28),(R Z5685 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z2119 121),Z7416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351,(R Z4862 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6614,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z7693 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3656,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨Z1361,(R Z6839 u28 28),Z1361,Z1361⟩,Z2662,(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z5292 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5358 u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6879,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u71 Z328 71),(R Z5564 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1762 u100 100),Z7195,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3071,(R Z4649 u112 112)⟩,⟨⟨(R u7 Z707 7),Z5777,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2210,Z7497,Z2210,Z2210⟩,Z3428,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨⟨Z1088,Z6748,Z1088,Z1088⟩,⟨Z2467,(R Z7750 u28 28),Z2467,Z2467⟩,Z3760,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5396 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1560,(R Z6949 u28 28),Z1560,Z1560⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),Z5611,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1828,Z7246,Z1828,Z1828⟩,(R u62 Z3191 62),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z754,Z5830,Z754,Z754⟩,⟨Z2255,Z7561,Z2255,Z2255⟩,Z3524,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1165 71),Z6772,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2560,Z7819,Z2560,Z2560⟩,Z3835,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5448 u100 100),Z88,Z88⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7072 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2952 121),(R Z4264 u90 90)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5665 u100 100) u112 112),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u7 Z1990 7),Z7288,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨(R u65 Z851 65),Z6022,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2316,Z7616,Z2316,Z2316⟩,Z3594,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1245 57),Z6802,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2613,Z3877,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5519 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1689 65),Z7146,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3019 57),(R Z4415 u93 93)⟩,⟨⟨(R u78 Z629 78),(R (R Z5692 u100 100) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z2157,Z7437,Z2157,Z2157⟩,Z3372,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R Z943 u23 23),Z6645,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2403,Z7710,Z2403,Z2403⟩,Z3666,(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112)⟩,⟨⟨Z1370,(R Z6844 u28 28),Z1370,Z1370⟩,Z2666,(R Z4018 u76 76),(R Z5321 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5374 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6894,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R (R Z2848 u23 23) u53 53) u56 56),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u7 Z336 7),(R (R Z5570 u93 93) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1771,Z7204,Z1771,Z1771⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5794 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2243,(R Z7512 u28 28),Z2243,Z2243⟩,Z3445,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1107,Z6752,Z1107,Z1107⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7755 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3775,(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5402 u90 90) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1589,Z6978,Z1589,Z1589⟩,(R u57 Z2939 57),(R (R Z4187 u20 20) u84 84)⟩,⟨⟨Z456,(R Z5625 u112 112),Z456,Z456⟩,⟨(R Z1839 u40 40),(R Z7253 u28 28),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3211,(R Z4776 u76 76)⟩,⟨⟨(R Z780 u14 14),(R Z5842 u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2259,Z7584,Z2259,Z2259⟩,Z3563,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z6782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2576,Z7829,Z2576,Z2576⟩,Z3859,Z5214⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1637,(R Z7097 u28 28),Z1637,Z1637⟩,(R u121 Z2961 121),(R Z4282 u90 90)⟩,⟨⟨Z548,(R (R Z5672 u100 100) u107 107),Z548,Z548⟩,⟨(R u7 Z1996 7),(R Z7353 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322,(R Z4832 u76 76)⟩,⟨⟨Z864,Z6202,Z864,Z864⟩,⟨Z2334,Z7630,Z2334,Z2334⟩,Z3616,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩,⟨⟨(R u121 Z1276 121),Z6810,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2629,Z3881,Z5275⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5524 u93 93) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1700 65),Z7154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3029 57),(R Z4476 u100 100)⟩,⟨⟨(R u78 Z681 78),(R (R Z5754 u107 107) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z2162,(R Z7446 u28 28),Z2162,Z2162⟩,Z3378,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R Z966 u84 84),Z6694,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2413,Z7729,Z2413,Z2413⟩,Z3712,(R (R (R Z5137 u20 20) u84 84) u100 100)⟩,⟨⟨Z1376,Z6852,Z1376,Z1376⟩,Z2680,(R Z4030 u76 76),(R (R Z5339 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5350 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1389,Z6861,Z1389,Z1389⟩,(R u117 Z2757 117),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u78 Z290 78),(R Z5545 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u102 Z1743 102),Z7168,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z3034 57),Z4583⟩,⟨⟨(R u78 Z692 78),Z5763,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z2185 u110 110),Z7468,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u117 Z1053 117),Z6729,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7741 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3722,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5381 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1472 u30 30),Z6913,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u120 Z2856 120),(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),(R (R Z5589 u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7223,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R Z3120 u128 128),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5816 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2248,(R Z7528 u28 28),Z2248,Z2248⟩,Z3489,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1125 u118 118),Z6757,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2541 121),Z7779,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5419 u93 93) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1602 u93 93),Z7018,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u57 Z2944 57),Z4224⟩,⟨⟨Z503,(R Z5633 u112 112),Z503,Z503⟩,⟨(R (R Z1894 u38 38) u53 53),Z7270,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R Z3235 u64 64),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R u1 Z823 1),Z5962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z7598,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3570,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z6790,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨Z2586,Z7849,Z2586,Z2586⟩,Z3864,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z156,(R Z5493 u112 112),Z156,Z156⟩,⟨(R Z1656 u128 128),(R Z7129 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4311 u90 90)⟩,⟨⟨Z557,(R (R Z5679 u100 100) u107 107),Z557,Z557⟩,⟨(R u57 Z2095 57),Z7404,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R Z888 u20 20),(R Z6554 u28 28),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7669,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z1341,(R Z6829 u28 28),Z1341,Z1341⟩,Z2643,(R Z3895 u76 76),Z5286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5355 u90 90) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1393,Z6867,Z1393,Z1393⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z324 71),(R (R Z5553 u93 93) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u102 Z1756 102),Z7191,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z3055 121),(R Z4614 u107 107)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5772 u112 112),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z2196,Z7483,Z2196,Z2196⟩,Z3422,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z1077,Z6744,Z1077,Z1077⟩,⟨Z2455,(R Z7746 u28 28),Z2455,Z2455⟩,Z3756,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5390 u90 90) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1553,Z6926,Z1553,Z1553⟩,(R u117 Z2866 117),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z5597 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1822,Z7240,Z1822,Z1822⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨(R u71 Z748 71),(R Z5822 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2252,Z7548,Z2252,Z2252⟩,Z3503,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1158 71),Z6762,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2548 121),Z7799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3825,(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5444 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1606,Z7044,Z1606,Z1606⟩,(R u57 Z2948 57),(R Z4255 u90 90)⟩,⟨⟨Z519,Z5646,Z519,Z519⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7276,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R u65 Z845 65),Z6013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7610,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3589,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107)⟩,⟨⟨Z1235,Z6797,Z1235,Z1235⟩,(R Z2608 u118 118),Z3874,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5511 u93 93),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u1 Z1672 1),(R Z7135 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4383 u93 93)⟩,⟨⟨Z599,(R Z5686 u100 100),Z599,Z599⟩,⟨(R u121 Z2128 121),Z7419,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R Z4866 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6621,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z7701,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3658,(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z1363 u28 28),(R Z6840 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2663,(R (R Z4002 u76 76) u100 100),(R Z5296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5361 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6880,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u62 Z2790 62),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u71 Z330 71),(R Z5565 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1767,Z7198,Z1767,Z1767⟩,(R Z3092 u64 64),(R Z4652 u112 112)⟩,⟨⟨(R u7 Z710 7),Z5778,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2212,Z7499,Z2212,Z2212⟩,Z3434,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1089,Z6749,Z1089,Z1089⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7751 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3762,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5397 u90 90) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1566,Z6955,Z1566,Z1566⟩,(R u120 (R u104 Z2923 104) 120),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),Z5615,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1833,(R Z7248 u28 28),Z1833,Z1833⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4767 u20 20) u76 76) u84 84)⟩,⟨⟨Z758,Z5837,Z758,Z758⟩,⟨Z2256,Z7564,Z2256,Z2256⟩,Z3531,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1167 71),Z6775,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2564,Z7821,Z2564,Z2564⟩,Z3840,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5452 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7075,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2955 121),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5666 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u7 Z1992 7),Z7289,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨(R u65 Z853 65),Z6086,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2318,Z7619,Z2318,Z2318⟩,Z3613,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1248 57),Z6803,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2619,Z3878,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5520 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1694 65),Z7150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3020 57),(R Z4419 u93 93)⟩,⟨⟨(R u78 Z632 78),(R Z5696 u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z2159,Z7440,Z2159,Z2159⟩,Z3373,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z958,Z6646,Z958,Z958⟩,⟨Z2404,Z7714,Z2404,Z2404⟩,Z3668,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨Z1372,(R Z6845 u28 28),Z1372,Z1372⟩,Z2668,(R (R Z4022 u76 76) u112 112),(R (R (R Z5328 u90 90) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5375 u90 90) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1461,Z6899,Z1461,Z1461⟩,(R (R Z2850 u23 23) u56 56),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z337 7),(R (R Z5571 u93 93) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1773,Z7207,Z1773,Z1773⟩,Z3106,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5796 u107 107) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2244,Z7518,Z2244,Z2244⟩,Z3446,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨Z1108,Z6753,Z1108,Z1108⟩,⟨Z2507,(R Z7763 u28 28),Z2507,Z2507⟩,Z3776,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5406 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1597,(R Z6982 u28 28),Z1597,Z1597⟩,(R u57 Z2940 57),(R (R Z4188 u20 20) u84 84)⟩,⟨⟨(R Z462 u14 14),Z5626,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1840 u40 40),(R Z7254 u28 28),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z3231,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u78 Z787 78),(R Z5845 u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z2260,(R Z7589 u28 28),Z2260,Z2260⟩,Z3564,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩,⟨⟨(R u71 Z1174 71),(R Z6783 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2581,Z7830,Z2581,Z2581⟩,Z3860,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5475 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1643,Z7099,Z1643,Z1643⟩,(R u121 Z2962 121),(R Z4283 u90 90)⟩,⟨⟨Z550,(R (R (R Z5673 u100 100) u107 107) u112 112),Z550,Z550⟩,⟨(R u7 Z1997 7),(R Z7354 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨Z873,Z6322,Z873,Z873⟩,⟨Z2336,Z7631,Z2336,Z2336⟩,Z3618,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),Z6811,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2632,Z3882,Z5276⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1701 65),Z7155,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3030 57),(R Z4484 u100 100)⟩,⟨⟨(R u78 Z683 78),(R Z5755 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z2164,(R Z7449 u28 28),Z2164,Z2164⟩,Z3382,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R Z968 u84 84),Z6714,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2415,(R Z7734 u28 28),Z2415,Z2415⟩,Z3713,(R (R (R Z5148 u20 20) u84 84) u107 107)⟩,⟨⟨Z1377,Z6853,Z1377,Z1377⟩,(R u120 Z2693 120),(R Z4042 u76 76),(R Z5342 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16583 ok16583)
